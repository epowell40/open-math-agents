"""Generate ordinary Lean proof files for the reserved seven-factor arithmetic.

Examples:
  python3 make_kernel_shards.py survey /tmp/seven-shards
  python3 make_kernel_shards.py emit /tmp/seven-shards --hints hints.txt --first 0 --count 1

Each proof uses decide +kernel on a finite subtree. Certificates for all
listed descendants are imported and checked at their exact starting state.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import make_full_hints as search

def partition(state,path,parts,limit):
    children,offer,rows=search.descend(state)
    nodes=1
    work=len(rows)+10+25*bool(offer)
    refs=[]
    for child in children:
        n,w,ds=partition(child,path+(child[0],),parts,limit)
        nodes+=n
        work+=w
        refs.extend(ds)
    if work<limit and path:
        return nodes,work,refs
    index=len(parts)
    parts.append(dict(id=index,path=path,state=state,nodes=nodes,work=work,requires=refs))
    return 0,0,[index]

def lean_list(values):
    return '['+','.join(map(str,values))+']'

def state_literal(s):
    x,free,b,n,d=s
    return f'⟨{x},{lean_list(free)},{b},{n},{d}⟩'

def balanced(entries,key,missing):
    if not entries:return missing
    if len(entries)==1:
        k,v=entries[0]
        return f'(if {key}={k} then {v} else {missing})'
    mid=len(entries)//2
    l=balanced(entries[:mid],key,missing)
    r=balanced(entries[mid:],key,missing)
    return f'(if {key}<{entries[mid][0]} then {l} else {r})'

def modulus(keys):
    for m in [2**i-1 for i in range(10,80)]+[2**i+1 for i in range(40,90)]:
        if len({x%m for x in keys})==len(keys):return m
    raise ValueError('Could not separate the bound hints')

def shard_name(i):return f'ReservedShard{i:05d}'

def write_shard(parts,i,divisors,out):
    part=parts[i]
    anchors={tuple(parts[k]['path']) for k in part['requires']}
    seen=set()
    offers={}
    hard={}
    depth=0
    def visit(state,path,d):
        nonlocal depth
        depth=max(depth,d)
        if path in anchors:return
        den=state[-1];seen.add(den)
        children,offer,rows=search.descend(state)
        if offer:offers[den]=(offer,state[1])
        for q,_,_ in rows:
            if q in divisors:hard[q]=divisors[q]
        for child in children:visit(child,path+(child[0],),d+1)
    x,free,b,n,d=part['state']
    visit((x,tuple(free),b,n,d),tuple(part['path']),0)
    name=shard_name(i)
    ns=f'OMA.ReservedKernel.{name}'
    lines=['import DayReservedExec',*[f'import {shard_name(j)}' for j in part['requires']],
           '',f'namespace {ns}','open OMA.ReservedSeven.Search','set_option Elab.async false',
           'set_option maxRecDepth 96000','set_option maxHeartbeats 120000000',
           f'def start : State := {state_literal(part["state"])}',
           'private def stops : List State := '+lean_list(state_literal(parts[j]['state']) for j in part['requires']),
           'private def factor (q : ℕ) : ℕ :=',
           '  let d : ℕ := '+balanced(sorted(hard.items()),'q','0'),
           '  if d=0 then Nat.gcd q 6541380665835015 else d']
    if offers:
        m=modulus(seen);opts=[]
        for den,(o,f) in offers.items():
            k,h,mf,c,credit=o
            tickets=lean_list(f'({p},{v})' for p,v in zip(f,credit,strict=True))
            opts.append((den%m,f'(some ⟨{k},{h},{mf},{c},{tickets}⟩)'))
        lines+=['private def pick (s : State) : Option Offer :=',
                f'  let i := s.den%{m}','  '+balanced(sorted(opts),'i','none')]
    else:lines+=['private def pick (_ : State) : Option Offer := none']
    lines+=['theorem complete : Certified start := by',
            '  apply certified_walk factor pick (fun t => decide (t∈stops)) _ '
            +f'{depth+1} start (by decide +kernel)','  intro t h',
            '  have ht := of_decide_eq_true h','  simp only [stops,List.mem_cons,List.not_mem_nil,or_false] at ht']
    refs=part['requires']
    if len(refs)==1:
        lines+=['  subst t',f'  exact OMA.ReservedKernel.{shard_name(refs[0])}.complete']
    elif refs:
        lines+=['  rcases ht with '+'|'.join(['rfl']*len(refs))]
        lines += [f'  · exact OMA.ReservedKernel.{shard_name(j)}.complete' for j in refs]
    lines += [f'end {ns}',f'#print axioms {ns}.complete']
    (out/(name+'.lean')).write_text('\n'.join(lines)+'\n')

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('action',choices=['survey','emit'])
    cli.add_argument('output',type=Path)
    cli.add_argument('--hints',type=Path)
    cli.add_argument('--first',type=int,default=0)
    cli.add_argument('--count',type=int)
    cli.add_argument('--work',type=int,default=12000)
    args=cli.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    manifest=args.output/'parts.json'
    if args.action=='survey':
        if args.work<50:cli.error('--work must be at least 50')
        parts=[];partition(search.root,(),parts,args.work)
        manifest.write_text(json.dumps(parts,separators=(',',':')))
        print(len(parts),'subtrees;',sum(p['nodes'] for p in parts),'states.',flush=True)
        return
    if not args.hints:cli.error('emit requires --hints')
    parts=json.loads(manifest.read_text())
    if not 0<=args.first<len(parts) or (args.count is not None and args.count<1):cli.error('Invalid shard range')
    table={}
    with args.hints.open() as handle:
        for line in handle:
            if line.startswith('f '):
                _,q,d=line.split()
                table[int(q)]=int(d)
    for i in range(args.first,min(len(parts),args.first+(args.count or len(parts)))):
        write_shard(parts,i,table,args.output)
    name=shard_name(len(parts)-1)
    (args.output/'ReservedFullKernel.lean').write_text(f'import {name}\n\nnamespace OMA.ReservedSeven.Search\ntheorem full_root_certified : Certified initial := OMA.ReservedKernel.{name}.complete\nend OMA.ReservedSeven.Search\n#print axioms OMA.ReservedSeven.Search.full_root_certified\n')

if __name__=='__main__':main()
