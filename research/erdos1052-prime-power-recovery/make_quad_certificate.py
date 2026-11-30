"""Generate Lean proof pieces covering every compressed repeated-prime profile through the supplied quotient bound."""
import argparse
from functools import lru_cache
import json
from math import gcd, isqrt, prod
from pathlib import Path
from sympy import factorint
from quad_large_primes import optimize

EXAMPLES = {1, 4, 9, 64, 163840000}

@lru_cache(maxsize=160000)
def factors(n):
    return sorted((int(p), int(e)) for p, e in factorint(n).items())

@lru_cache(maxsize=160000)
def witness(k):
    if k in EXAMPLES:
        return "([],[])"
    c = k if k % 2 == 0 else 2*k
    powers = factors(c)
    a, b = 2*c, prod(1+p**e for p,e in powers)
    trail = []
    while a != b:
        g = gcd(a,b)
        a, b = a//g, b//g
        divisors = factors(b)
        if not divisors:
            raise ValueError(f"Missing contradiction for {k}")
        p = next((p for p,_ in divisors if p == 2 or c%p == 0), None)
        if p is not None:
            trail.append(p)
            break
        p = next((p for p,e in divisors if e>1),divisors[0][0])
        trail.append(p)
        a,b,c = a*p,b*(p+1),c*p
    else:
        raise ValueError(f"Unrecognised surviving profile {k}")
    blocks = ",".join(f"({p},{e})" for p,e in powers)
    return f"([{blocks}],[{','.join(map(str,trail))}])"

def combine(lemma, terms):
    while len(terms)>1:
        terms = [f"({lemma} {terms[i]} {terms[i+1]})" if i+1<len(terms) else terms[i]
                 for i in range(0,len(terms),2)]
    return terms[0]

def generate(limit,out,chunk_size=24,per_file=4):
    out.mkdir(parents=True,exist_ok=True)
    prefix = f"QuadProfiles{65536*limit}"
    chunks, rows = [], []
    b = 1
    while b**3<=limit:
        count=isqrt(limit//b**3)
        terms=[]
        for first in range(1,count+1,chunk_size):
            hi=min(first+chunk_size,count+1)
            i=len(chunks)
            mod=f"{prefix}Part{i//per_file:04d}"
            label=f"window{i}"
            data="["+",".join(witness(65536*a*a*b**3) for a in range(first,hi))+"]"
            proof=(f"private def ws{i} : List Witness := {data}\n"
                   f"theorem {label} : window {b} {first} {hi} :=\n"
                   f"  chunk_window (ws:=ws{i}) (by decide +kernel) (by rfl)\n")
            chunks.append((mod,proof,label))
            terms.append(f"{mod}.{label}")
        joined=combine('join_windows',terms)
        rows.append(f"private theorem row{b} : rows {limit} {b} {b+1} :=\n"
                    f"  entire_row {joined} (by decide +kernel)\n")
        b+=1
    modules=[]
    for j in range(0,len(chunks),per_file):
        group=chunks[j:j+per_file]
        mod=group[0][0]
        lines=["import NightQuadWindows",f"namespace OMA.QuadProfiles.{mod}\nopen OMA.ProfileCheck (Witness)",
               "set_option Elab.async false","set_option maxRecDepth 40000",
               "set_option maxHeartbeats 32000000",*(r[1] for r in group),f"end OMA.QuadProfiles.{mod}",
               *(f"#print axioms OMA.QuadProfiles.{mod}.{r[2]}" for r in group)]
        (out/(mod+'.lean')).write_text(optimize('\n'.join(lines)+'\n'))
        modules.append(mod)
    top=prefix+"Rows"
    lines=[*(f"import {m}" for m in modules),f"namespace OMA.QuadProfiles.{prefix}",
           "set_option maxRecDepth 40000",*rows,f"theorem complete : rows {limit} 1 {b} :=",
           '  '+combine('join_rows',[f"row{j}" for j in range(1,b)]),
           f"end OMA.QuadProfiles.{prefix}",f"#print axioms OMA.QuadProfiles.{prefix}.complete"]
    (out/(top+'.lean')).write_text('\n'.join(lines)+'\n')
    final=prefix+"Result"
    code=f"""import {top}
import NightQuadFinalBridge

namespace OMA.PerfectRecovery
theorem classify{(65536*limit)//10**6*10**6} {{n : ℕ}} (perfect : Erdos1052.IsUnitaryPerfect n)
    (small : powerfulPart n ≤ {(65536*limit)//10**6*10**6}) : oneOfFive n :=
  classify_quad_from_rows OMA.QuadProfiles.{prefix}.complete (by decide +kernel) perfect (by omega)
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.classify{(65536*limit)//10**6*10**6}
"""
    (out/(final+'.lean')).write_text(code)
    manifest=dict(limit=(65536*limit)//10**6*10**6,quotient=limit,columns=b-1,pairs=sum(isqrt(limit//j**3) for j in range(1,b)),
                  windows=len(chunks),modules=modules,rows=top,result=final)
    (out/'manifest.json').write_text(json.dumps(manifest,indent=2))
    print('Generated',manifest['pairs'],'square-times-cube pairs in',len(modules),'proof modules')
    return manifest

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('limit',type=int)
    ap.add_argument('out',type=Path)
    args=ap.parse_args()
    if args.limit<1:ap.error('Supply a positive limit')
    generate(args.limit,args.out)
