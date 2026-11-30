"""Generate independent literal Lean proofs for a fixed binary exponent."""
from functools import lru_cache
from bisect import bisect_left
from math import gcd, prod
from pathlib import Path
import argparse
import json
import time
from sympy import factorint, isprime

SMALL = (3,5,7,11,13,17,19,23,29,31,37,41,43)
KNOWN = (6,60,90,87360,146361946186458562560000)

@lru_cache(maxsize=180000)
def requirements(b):
    return tuple((int(p),int(e)) for p,e in factorint(b,limit=10000).items() if isprime(p))

@lru_cache(maxsize=250000)
def split(q):
    for p in SMALL:
        if q%p==0:
            v=q
            while v%p==0:v//=p
            return -1 if v>1 else 0
    for p,e in factorint(q,limit=10000).items():
        d=int(p)**int(e)
        if 1<d<q and q%d==0 and gcd(d,q//d)==1:return d
    return 0

def feasible(a,b,r,x,rs):
    if len(rs)>r:return False
    bounds=[]
    for p,e in rs:
        z=p**e
        while z<x:z*=p
        bounds.append(z)
    return a*x*prod(bounds)<=b*(x+r-len(rs))*prod(z+1 for z in bounds)

def offer(a,b,r,low,hi):
    if low>hi:return hi,None
    rs=requirements(b)
    if not feasible(a,b,r,low,rs):top=low-1
    elif feasible(a,b,r,hi,rs):top=hi
    else:
        l,h=low,hi
        while l+1<h:
            mid=(l+h)//2
            if feasible(a,b,r,mid,rs):l=mid
            else:h=mid
        top=l
    if top<hi:
        assert not feasible(a,b,r,top+1,rs)
        return top,rs
    return hi,rs if len(rs)>=r else None

def candidates(low,hi,r,rs):
    if rs is None or len(rs)<r:
        return range(low|1,hi+1,2)
    vals=set()
    for p,e in rs:
        # Lower powers not dividing the required component are still included:
        # the Lean list permits every power of the base in this interval.
        v=1
        while v<low:v*=p
        while v<=hi:
            vals.add(v);v*=p
    return sorted(vals)

def literal(state):
    return '⟨'+','.join(map(str,state))+'⟩'

def lookup(entries):
    def rec(xs):
        if not xs:return '1'
        if len(xs)==1:return str(xs[0][1])
        mid=len(xs)//2
        return f'(if q<{xs[mid][0]} then {rec(xs[:mid])} else {rec(xs[mid:])})'
    return ('(fun q => '+rec(entries)+')') if entries else '(fun _ => 1)'

def key_tree(items):
    if not items:return 'Keys.empty','True.intro'
    if len(items)==1:return f'(Keys.single {items[0][0]})',items[0][1]
    mid=len(items)//2
    left,lp=key_tree(items[:mid])
    right,rp=key_tree(items[mid:])
    return f'(Keys.branch {items[mid][0]} {left} {right})',f'⟨{lp},{rp}⟩'

def generate(m,out,limit_seconds=None,segment_large=False):
    out.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();scale=2**m;prefix=f'BinaryExponent{m}'
    pieces=[]; lines=[]; dep=set(); proofs=work=rows=states=peak=0
    segment_imports=[]; before={}
    def module(i):return f'{prefix}Part{i:05d}'
    def flush():
        nonlocal lines,dep,proofs,work
        if not lines:return
        mod=module(len(pieces))
        support='NightDemandChunks' if any('interval_leaf ' in line for line in lines) else 'NightDemandNodes'
        head=[f'import {support}',*(f'import {module(i)}' for i in sorted(dep)),
              *(f'import {name}' for name in segment_imports),
              f'namespace OMA.BinaryDemand.{mod}','set_option maxRecDepth 40000',
              'set_option maxHeartbeats 32000000','set_option Elab.async false']
        last=f't{states-1}'
        text='\n'.join([*head,*lines,f'end OMA.BinaryDemand.{mod}',f'#print axioms OMA.BinaryDemand.{mod}.{last}'])
        (out/(mod+'.lean')).write_text(text+'\n')
        before[mod]=segment_imports.copy()
        segment_imports.clear()
        pieces.append(mod);lines=[];dep=set();proofs=work=0
    def segmented(s,idx,lo,stop,kids,factors):
        firsts=[child[0] for child,_,_ in kids]
        mixed_keys=[q for q,_ in factors]
        modules=[]
        for l in range(lo,stop,2048):
            h=min(l+2048,stop)
            label=f'{prefix}Segment{idx}At{l}'
            modules.append(label)
            relevant=kids[bisect_left(firsts,l):bisect_left(firsts,h)]
            imports=sorted({group for _,group,_ in relevant})
            keys,proof=key_tree([(c[0],module(g)+'.'+th) for c,g,th in relevant])
            fac=lookup(factors[bisect_left(mixed_keys,l):bisect_left(mixed_keys,h)])
            content=['import NightDemandSegments',*(f'import {module(g)}' for g in imports),
                     f'namespace OMA.BinaryDemand.{label}','set_option maxRecDepth 40000',
                     'set_option maxHeartbeats 32000000','set_option Elab.async false',
                     f'private def keys : Keys := {keys}',f'private def fac : ℕ → ℕ := {fac}',
                     f'private def row := rowPass {literal(s)} fac keys']
            def checked(a,b):
                if b-a<=256:
                    name=f'checked{a}'
                    content.append(f'private theorem {name} : OnInterval row {a} {b} := interval_leaf _ _ _ (by decide +kernel)')
                    return name
                mid=(a+b)//2
                return '(interval_join '+checked(a,mid)+' '+checked(mid,b)+')'
            cover=checked(l,h)
            content.extend([f'noncomputable def part : Segment {scale} {literal(s)} {l} {h} :=',
                            f'  ⟨fac,keys,{cover},{proof}⟩',f'end OMA.BinaryDemand.{label}',
                            f'#print axioms OMA.BinaryDemand.{label}.part'])
            (out/(label+'.lean')).write_text('\n'.join(content)+'\n')
        segment_imports.extend(modules)
        def join(names):
            if len(names)==1:return names[0]+'.part'
            mid=len(names)//2
            return '(Segment.join '+join(names[:mid])+' '+join(names[mid:])+')'
        return join(modules)
    def visit(s):
        nonlocal rows,states,proofs,work,peak
        last,u,r,a,b=s
        if limit_seconds and time.monotonic()-start>limit_seconds:raise TimeoutError
        rs=None;hi=0;kids=[];fs=[];nc=0
        if gcd(b,2*u)==1 and a==b:
            if scale*u not in KNOWN:raise ValueError(f'Unrecognised candidate {scale*u}')
        elif gcd(b,2*u)==1 and a>b:
            lo=max(last+1,b//(a-b))
            hi,rs=offer(a,b,r,lo,b*r//(a-b))
            for q in candidates(lo,hi,r,rs):
                nc+=1
                fee=min(4,((q+1)&-(q+1)).bit_length()-1)
                if q%2!=1 or fee>r or gcd(q,u)!=1:continue
                d=split(q)
                if d:
                    if d>0:fs.append((q,d))
                    continue
                A=a*q;B=b*(q+1);g=gcd(A,B)
                child=(q,u*q,r-fee,A//g,B//g)
                gid,th=visit(child)
                kids.append((child,gid,th))
        if lines and (proofs>=90 or work+nc>2500):flush()
        group=len(pieces); idx=states;states+=1;rows+=nc;peak=max(peak,len(kids))
        hint='none' if rs is None else f'(some ({hi},['+','.join(f'({p},{e})' for p,e in rs)+']))'
        if segment_large and nc>8000 and (rs is None or len(rs)<r):
            assert not lines and all(gid<group for _,gid,_ in kids)
            lo=max(last+1,b//(a-b))
            seg=segmented(s,idx,lo,hi+1,kids,fs)
            lines.extend([f'theorem t{idx} : Covered {scale} {literal(s)} :=',
                          f'  Segment.finish {seg} {hint} (by decide +kernel) rfl (by decide +kernel)'])
            work+=nc;proofs+=1
            return group,f't{idx}'
        names=[]
        for child,gid,th in kids:
            if gid!=group:dep.add(gid);th=module(gid)+'.'+th
            names.append((child[0],th))
        tree,proof=key_tree(sorted(names))
        lines.append(f'private def keys{idx} : Keys := {tree}')
        if nc>1000 and (rs is None or len(rs)<r):
            low=max(last+1,b//(a-b))
            stop=hi+1
            lines.extend([f'private def fac{idx} : ℕ → ℕ := {lookup(fs)}',
                          f'private def row{idx} := rowPass {literal(s)} fac{idx} keys{idx}'])
            def interval(l,h):
                if h-l<=256:
                    name=f'i{idx}_{l}'
                    lines.append(f'private theorem {name} : OnInterval row{idx} {l} {h} := interval_leaf _ _ _ (by decide +kernel)')
                    return name
                mid=(h+l)//2
                return '(interval_join '+interval(l,mid)+' '+interval(mid,h)+')'
            combined=interval(low,stop)
            lines.extend([f'theorem t{idx} : Covered {scale} {literal(s)} :=',
                f'  node _ {hint} fac{idx} keys{idx} (checked_interval (by decide +kernel) rfl (by decide +kernel) {combined}) {proof}'])
        else:
            lines.extend([f'theorem t{idx} : Covered {scale} {literal(s)} :=',
                 f'  node _ {hint} {lookup(fs)} keys{idx} (by decide +kernel) {proof}'])
        work+=nc;proofs+=1
        return group,f't{idx}'
    initial=(1,1,m+1,2**(m+1),2**m+1)
    gid,th=visit(initial);flush()
    top=prefix+'Root'
    (out/(top+'.lean')).write_text(f"""import {module(gid)}
namespace OMA.BinaryDemand
theorem root{m} : Covered {scale} {literal(initial)} := {module(gid)}.{th}
end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.root{m}
""")
    final=prefix+'Result'
    word=f'no_exponent_{m}' if m not in (1,2,6,18) else f'classify_exponent_{m}'
    if m not in (1,2,6,18):
        statement=f'n.factorization 2 ≠ {m}'
        begin='  intro e'
        conclusion='  rcases known with rfl | rfl | rfl | rfl | rfl <;> revert e <;> decide +kernel'
    else:
        statement=f'n.factorization 2={m} → OMA.BinarySearch.recognised n=true'
        begin='  intro e'
        conclusion='  exact hit'
    (out/(final+'.lean')).write_text(f"""import {top}
import NightDemandRootActual
namespace OMA.BinaryDemand
theorem {word} {{n : ℕ}} (h : Erdos1052.IsUnitaryPerfect n) : {statement} := by
{begin}
  have cert : Covered (2^(n.factorization 2)) ⟨1,1,n.factorization 2+1,2^(n.factorization 2+1),2^(n.factorization 2)+1⟩ := by
    rw [e]
    exact root{m}
  have hit := actual_certificate h cert
  have known := of_decide_eq_true hit
{conclusion}
end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.{word}
""")
    ordered=[x for mod in pieces for x in [*before[mod],mod]]
    data=dict(m=m,states=states,rows=rows,peakChildren=peak,modules=ordered,root=top,result=final,theorem='OMA.BinaryDemand.'+word)
    (out/'manifest.json').write_text(json.dumps(data,indent=2))
    print('Generated',m,states,rows,len(pieces),'modules, most children',peak,flush=True)
    return data

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('exponent',type=int)
    ap.add_argument('directory',type=Path)
    ap.add_argument('--seconds',type=int)
    ap.add_argument('--segment-large',action='store_true')
    args=ap.parse_args()
    generate(args.exponent,args.directory,args.seconds,args.segment_large)
