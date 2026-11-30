"""Write optional hints for DayReservedReplay's immutable full-root arithmetic test.

Usage: python3 make_full_hints.py /path/to/hints.txt
Dependencies: Python 3.10+, sympy, and GNU coreutils factor.
Only the Lean replay program decides whether these hints work.
"""
from bisect import bisect_right
from functools import lru_cache
from math import gcd,prod
from pathlib import Path
from sympy import isprime
import os
import subprocess
import sys
import time

U=2**128
screen=6541380665835015
MERSENNES=[2**e-1 for e in (2,3,5,7,13,17,19,31,61,89,107,127)]

def mersenne_floor(x):
    i=bisect_right(MERSENNES,x)
    return MERSENNES[i]-1 if i<len(MERSENNES) else x

@lru_cache(maxsize=250000)
def scaled_weight(q):
    for j in range(1,8):
        child=2*j*q-1
        d=gcd(screen,child)
        if not 1<d<child:break
    else:j=8
    return (U+q)//(q+1)+(U+j*q-2)//(j*q-1)


class Case:
    def __init__(self):
        self.core={5,7,23,137,547}
        self.ln=4374*2**69
        self.ld=2188*(2**69+1)
        self.prime=lru_cache(maxsize=1500000)(isprime)

    def good(self,p):
        return p not in self.core and self.prime(p)


    def rows(self,free,b,x,h):
        out=[]
        def go(start,t,mask):
            for v in range(b+1):
                y=2*3**v*t
                if y<=x+1:y<<=((x+1)//y).bit_length()
                while y<=h+1:
                    out.append((y-1,mask,v));y*=2
            for j in range(start,len(free)):
                z=t*free[j]
                if 2*z>h+1:continue
                go(j+1,z,mask|(1<<j))
        go(0,1,0)
        return sorted(out)

    def propose(self,s,coarse,mult):
        LN,LD=self.ln,self.ld
        x,free,b,n,d=s
        gap=LN*d-LD*n
        lo=max(x,2188*n//(4374*d-2188*n))
        h=mult*coarse+1
        rows=self.rows(free,b,lo,h)
        price=(2*U+h-1)//h
        ps=[price]*len(free);t=price;m=mersenne_floor(h)
        def can(ps,t,m):return ((b*t+sum(ps))*m+3*U)*LN*d < gap*m*U
        if not can(ps,t,m): return None
        k=lo
        for q,mask,v in reversed(rows):
            if not self.good(q):continue
            old=(ps[:],t,m)
            if not v and not mask:m=q-1
            else:
                inds=[i for i in range(len(free)) if mask&(1<<i)]
                weight=scaled_weight(q)
                paid=v*t+sum(ps[i] for i in inds)
                if weight>paid:
                    extra=(weight-paid+v+len(inds)-1)//(v+len(inds))
                    if v:t+=extra
                    for i in inds:ps[i]+=extra
            if not can(ps,t,m):
                ps,t,m=old;k=q;break
        if k>=coarse:return None
        assert can(ps,t,m)
        return [k,h,m,t,ps],sum(1 for q,_,_ in rows if q>k)

case=Case()

def child(s,row):
    q,mask,v=row
    _,free,b,n,d=s
    return q,tuple(p for i,p in enumerate(free) if not mask&(1<<i))+(q,),b-v,n*(q+1),d*q

def seed(q):return q%2097152==1 and q%3==2

def permitted(s,row):
    q,mask,c=row
    if not case.good(q):return False
    if seed(q):
        raise ValueError(f'A candidate seed was reached: {q} in {s}')
    return c<s[2]

def descend(s):
    x,free,b,n,d=s
    if 2188*n>=4374*d:return [],None,[]
    gap=case.ln*d-case.ld*n
    if gap<=0:raise ValueError(f'Unseeded prefix enters target interval: {s}')
    k=max(x,(2*(len(free)+b)+4)*case.ln*d//gap+1)
    lo=max(x,2188*n//(4374*d-2188*n))
    rows=case.rows(free,b,lo,k)
    good=[row for row in rows if permitted(s,row)]
    offer=None
    if good and len(good)>=2:
        proposed=case.propose(s,k,3)
        if proposed and proposed[0][0]<good[-1][0]:
            offer=proposed[0]
            below=[r for r in rows if r[0]<=offer[0]]
            extra=case.rows(free,b,offer[0],offer[1])
            good=[r for r in good if r[0]<=offer[0]]
            rows=below+extra
    return [child(s,r) for r in good],offer,rows

unit=U
x,free,b=3,(5,7),4
n,d=prod(p+1 for p in case.core),prod(case.core)
root=(x,free,b,n,d)
if __name__ == '__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)

    skip = set()
    depth = rows_seen = offered = visited = 0
    start = time.monotonic()
    output = Path(sys.argv[1]).resolve()
    partial = output.with_name(output.name+'.partial')
    if output.exists() or partial.exists():raise SystemExit('Choose a new output filename')

    def needed(s, row, o):
        q,mask,v = row
        if not o or q<=o[0]:
            return v<s[2] or seed(q)
        if not mask and not v:
            return q<=o[2]
        credit = v*o[3]+sum(w for j,w in enumerate(o[4]) if mask&(1<<j))
        if 2*unit<=(q-1)*credit:
            return False
        j=next((j for j in range(1,8) if not 1<gcd(2*j*q-1,screen)<2*j*q-1),8)
        a=j*q-1
        return unit*(a+q+1)>(q+1)*a*credit

    def visit(s,level,file):
        global rows_seen,offered,visited,depth
        visited+=1
        depth=max(depth,level)
        kids,o,rows=descend(s)
        rows_seen+=len(rows)
        if o:
            offered+=1
            weights=[v for pair in zip(s[1],o[4],strict=True) for v in pair]
            print('o',s[-1],*o[:4],*weights,file=file)
        for row in rows:
            q=row[0]
            if q in case.core or q in skip or 1<gcd(q,screen)<q:continue
            if needed(s,row,o) and not case.prime(q):skip.add(q)
        for child in kids:visit(child,level+1,file)
        if visited%100000==0 and not kids:
            print(visited,'nodes,',len(skip),'additional factors,',round(time.monotonic()-start),'seconds',flush=True)

    with partial.open('w') as f:
        visit(root,0,f)
        qs=sorted(skip)
        for i in range(0,len(qs),1000):
            batch=qs[i:i+1000]
            result=subprocess.run(['factor'],input=''.join(f'{q}\n' for q in batch),text=True,capture_output=True,check=True)
            for q,line in zip(batch,result.stdout.splitlines(),strict=True):
                k,factors=line.split(':')
                v=int(factors.split()[0])
                assert int(k)==q and 1<v<q and q%v==0
                print('f',q,v,file=f)
        print('s',depth+1,x,b,n,d,*free,file=f)
    os.replace(partial,output)
    print('Completed',visited,'nodes,',rows_seen,'rows,',offered,'offers,',len(skip),'extra factors, depth',depth,'in',round(time.monotonic()-start),'seconds',flush=True)
