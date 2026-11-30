"""Generate arithmetic proof modules from the recorded finite search partition."""
from math import gcd
from functools import lru_cache
from pathlib import Path
import json,sys,time
import make_kernel_shards as formatting
import make_full_hints as check

def name(i):return f'NightTree{i:05d}'

def need_factor(s,row,o):
    q,mask,v=row
    if o is None or q<=o[0]:
        return v<s[2] or check.seed(q)
    if not mask and not v:return q<=o[2]
    credit=v*o[3]+sum(w for j,w in enumerate(o[4]) if mask&(1<<j))
    if 2*check.U<=(q-1)*credit:return False
    j=next((j for j in range(1,8) if not 1<gcd(2*j*q-1,check.screen)<2*j*q-1),8)
    a=j*q-1
    return check.U*(a+q+1)>(q+1)*a*credit

def factor_table(rows):
    # Any divisor guess is legal: the checker verifies it before using it.
    xs=sorted(rows.items())
    def expr(xs):
        if not xs:return '1'
        vals={v for _,v in xs}
        if len(vals)==1:return str(next(iter(vals)))
        m=len(xs)//2
        return f'(if q<{xs[m][0]} then {expr(xs[:m])} else {expr(xs[m:])})'
    return '(fun q => '+expr(xs)+')'

def emit(i,parts,hard,out):
    part=parts[i];anchors={tuple(parts[j]['path']):j for j in part['requires']}
    lines=['import NightTreeExec',*[f'import {name(j)}' for j in part['requires']],
           f'namespace OMA.NightTree.{name(i)}','open OMA.ReservedSeven.Search',
           'set_option Elab.async false','set_option maxHeartbeats 12000000','set_option maxRecDepth 20000',
           'set_option linter.unusedSimpArgs false']
    seq=0
    def visit(s,path):
        nonlocal seq
        if path in anchors:return 'OMA.NightTree.'+name(anchors[path])+'.result'
        kids,o,rows=check.descend(s)
        names=[visit(t,path+(t[0],)) for t in kids]
        ix=seq;seq+=1
        fs={}
        for row in rows:
            q=row[0]
            if q in check.case.core or check.case.prime(q) or not need_factor(s,row,o):continue
            d=gcd(q,check.screen)
            if not 1<d<q:d=hard[q]
            assert 1<d<q and q%d==0
            fs[q]=d
        factor=factor_table(fs)
        st=fmt(s);children=ls(fmt(t) for t in kids)
        if o:
            k,h,m,t,ps=o;tk=ls(f'({p},{v})' for p,v in zip(s[1],ps))
            opt=f'(some ⟨{k},{h},{m},{t},{tk}⟩)'
        else:opt='none'
        lines.extend([f'private theorem part{ix} : Closed {st} := by',
              f'  apply node {factor} _ {opt} {children} (by decide +kernel)','  intro t ht',
              '  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht'])
        if len(names)==1:lines.extend(['  subst t',f'  exact {names[0]}'])
        elif names:
            lines.append('  rcases ht with '+'|'.join(['rfl']*len(names)))
            lines.extend('  · exact '+c for c in names)
        return f'part{ix}'
    x,f,b,n,d=part['state'];s=(x,tuple(f),b,n,d)
    last=visit(s,tuple(part['path']))
    lines.extend([f'theorem result : Closed {fmt(s)} := {last}',f'end OMA.NightTree.{name(i)}',f'#print axioms OMA.NightTree.{name(i)}.result'])
    p=out/(name(i)+'.lean');tmp=p.with_suffix('.partial')
    tmp.write_text('\n'.join(lines)+'\n');tmp.replace(p)
fmt=formatting.state_literal
ls=formatting.lean_list
if __name__=='__main__':
    out=Path(sys.argv[1]);parts=json.loads(Path(sys.argv[2]).read_text());hard={}
    with Path(sys.argv[3]).open() as src:
        for line in src:
            if line.startswith('f '):
                _,q,d=line.split();hard[int(q)]=int(d)
    start=int(sys.argv[4]) if len(sys.argv)>4 else 0
    stop=int(sys.argv[5]) if len(sys.argv)>5 else len(parts)
    clock=time.monotonic()
    for i in range(start,stop):
        emit(i,parts,hard,out)
        if i%200==0:print(i,round(time.monotonic()-clock,1),flush=True)
