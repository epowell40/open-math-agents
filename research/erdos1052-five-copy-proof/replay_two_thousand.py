"""Rebuild the prime, divisor-chain, and interval proofs for counts up to 2000."""
import argparse
import os
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path


def prepare(package, previous, work, targets=None):
    emit = runpy.run_path(str(previous/'replay_curve_counts.py'))['emit']
    rows = runpy.run_path(str(package/'double_curve_rows.py'))['ROWS']
    chunks = []
    for count, chain in rows.items():
        if targets and count not in targets:
            continue
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            tmp = Path(tmp)
            modules = emit(count, chain, tmp)
            batches = []
            while modules:
                # Keep the largest, longest arithmetic witnesses in smaller batches.
                size = 6 if len(modules)>24 else 3
                batches.append(modules[:size]); modules=modules[size:]
            parent = 'DoubleCurveLeaves'
            for i, group in enumerate(batches):
                name = f'DoubleCurve{count}Part{i:02d}'
                text = [f'import {parent}']
                for mod in group:
                    body = (tmp/(mod+'.lean')).read_text(encoding='utf-8').split('\n',1)[1]
                    text.append(body)
                (work/(name+'.lean')).write_text('\n'.join(text),encoding='utf-8')
                chunks.append(name);parent=name
    return chunks


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--previous',type=Path,required=True,help='Directory containing the eight-count sources')
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--emit-only',action='store_true')
    parser.add_argument('--count',type=int,action='append',choices=[1546,1579,1741])
    args=parser.parse_args();work=args.work.resolve();work.mkdir(parents=True,exist_ok=True)
    package=Path(__file__).resolve().parent
    chunks=prepare(package,args.previous.resolve(),work,args.count)
    fixed=['DoubleCurveLeaves','NightDoublePrimes','NightDoubleKills','NightDoubleGrid','NightDoubleRange']
    for n in fixed:
        p=package/(n+'.lean')
        if p.exists() and p.parent!=work:shutil.copyfile(p,work/p.name)
    if args.emit_only:return
    env=dict(os.environ,LEAN_PATH=str(work)+os.pathsep+os.environ.get('LEAN_PATH',''))
    modules=[fixed[0]]+chunks+fixed[1:]
    if args.count:modules=[fixed[0]]+chunks
    for n in modules:
        subprocess.run(['lean','-j','1','-M','25500','-o',n+'.olean',n+'.lean'],cwd=work,env=env,check=True)


if __name__=='__main__':main()
