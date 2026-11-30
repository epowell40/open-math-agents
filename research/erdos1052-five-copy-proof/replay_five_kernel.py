"""Regenerate and check the five-copy proof in the pinned project Lean environment."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from five_search_inputs import root as initial
from five_kernel_parts import partition
from five_tree_emit import emit, name

ROOT = Path(__file__).resolve().parent
HINT_HASH = '362f1fb06a0cd0f649818609ef81c8cf406cd230a23141c3fa25598ab3aea1cd'
PART_HASH = 'fee1141f35bb11c09b8891877c34479fb1a1c69fe840066370689fb0090cbcae'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def digest(path):
    h=sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''): h.update(block)
    return h.hexdigest()

def atomic(path,data):
    tmp=path.with_suffix(path.suffix+'.partial')
    tmp.write_text(data,encoding='utf8')
    tmp.replace(path)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True,help='Dedicated replay directory')
    parser.add_argument('--hints',type=Path,help='Optional original, checksum-verified hints')
    parser.add_argument('--parts',type=Path,help='Optional original, checksum-verified partition')
    parser.add_argument('--jobs',type=int,default=1,help='Number of simultaneous arithmetic proof processes')
    parser.add_argument('--sample',action='store_true',help='Replay the first four pieces only')
    args=parser.parse_args()
    if args.jobs<1:parser.error('--jobs must be positive')
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    if work==ROOT:parser.error('Use a dedicated replay directory')
    receipts=work/'checked';receipts.mkdir(exist_ok=True)
    logs=work/'logs';logs.mkdir(exist_ok=True)
    env=os.environ.copy()
    search=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    env['LEAN_PATH']=os.pathsep.join([str(work),*search])
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if '4.33.1' not in version:parser.error('Use the pinned Lean 4.33.1 environment')
    hint=args.hints.resolve() if args.hints else work/'hints.txt'
    if not hint.exists():
        if args.hints:parser.error('The indicated hints file is missing')
        subprocess.run([sys.executable,str(ROOT/'five_search_inputs.py'),str(hint)],check=True)
    if digest(hint)!=HINT_HASH:raise ValueError('Wrong hints file')
    part_file=args.parts.resolve() if args.parts else work/'parts.json'
    if not part_file.exists():
        if args.parts:parser.error('The indicated partition file is missing')
        parts=[]
        partition(initial,(),parts,12000)
        atomic(part_file,json.dumps(parts,separators=(',',':')))
    if digest(part_file)!=PART_HASH:raise ValueError('Wrong partition')
    parts=json.loads(part_file.read_text())
    hard={}
    with hint.open() as f:
        for line in f:
            if line.startswith('f '):
                _,q,d=line.split()
                hard[int(q)]=int(d)

    def compile_one(module,source,dependency_keys):
        source=source.resolve()
        text=source.read_text(encoding='utf8')
        fingerprint=sha256(json.dumps([version,digest(source),dependency_keys],separators=(',',':')).encode()).hexdigest()
        artifact=work/(module+'.olean')
        receipt=receipts/(module+'.json')
        if receipt.is_file() and artifact.is_file():
            old=json.loads(receipt.read_text())
            if old.get('input')==fingerprint and old.get('output')==digest(artifact):return fingerprint
        local=work/(module+'.lean')
        if source!=local:shutil.copyfile(source,local)
        tmp=work/(module+'.pending.olean')
        with (logs/(module+'.log')).open('w') as log:
            proc=subprocess.run(['lean','-j','1','-o',tmp.name,local.name],stdout=log,stderr=subprocess.STDOUT,cwd=work,env=env)
        output=' '.join((logs/(module+'.log')).read_text(errors='replace').split())
        if proc.returncode or 'sorryAx' in output or 'declaration uses ' + "'sorry'" in output:
            raise RuntimeError(f'{module} failed, see {logs/(module+".log")}')
        for th in re.findall(r'^#print axioms ([\w.]+)',text,re.M):
            match=re.search(re.escape("'"+th+"' depends on axioms: [")+r'([^\]]*)\]',output)
            if match:
                if set(map(str.strip,match[1].split(',')))-ALLOWED:raise ValueError('Unapproved axiom in '+th)
            elif "'"+th+"' does not depend on any axioms" not in output:
                raise ValueError('Missing axiom audit for '+th)
        tmp.replace(artifact)
        atomic(receipt,json.dumps({'input':fingerprint,'output':digest(artifact)}))
        return fingerprint

    official = {}
    def project_input(dep):
        if dep in official:return official[dep]
        for directory in search:
            target=Path(directory).joinpath(*dep.split('.')).with_suffix('.olean')
            if target.is_file():
                official[dep]=digest(target)
                return official[dep]
        raise FileNotFoundError(dep+' on LEAN_PATH')
    checked={}
    def foundation(module):
        if module in checked:return checked[module]
        src=ROOT/(module+'.lean')
        if not src.is_file():raise FileNotFoundError(src)
        deps=[]
        for dep in re.findall(r'^import (OMAReductions\.[\w.]+)$',src.read_text(),re.M):
            deps.append(project_input(dep))
        for dep in re.findall(r'^import (\w+)$',src.read_text(),re.M):
            if dep in ('Mathlib','Std','Lean','Init','Aesop','Batteries','Qq'):continue
            deps.append(foundation(dep))
        checked[module]=compile_one(module,src,deps)
        return checked[module]
    foundation('FiveTreeExec')
    if not args.sample:
        foundation('FiveConclusion')
        foundation('FiveTreeMeaning')
    total=4 if args.sample else len(parts)
    done={};pending=set(range(total))
    def one(i,keys):
        emit(i,parts,hard,work)
        return compile_one(name(i),work/(name(i)+'.lean'),keys)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs={}
        while pending or jobs:
            for i in sorted(pending):
                deps=parts[i]['requires']
                if len(jobs) < args.jobs and all(j in done for j in deps):
                    jobs[pool.submit(one,i,[checked['FiveTreeExec'],*(done[j] for j in deps)])]=i
                    pending.remove(i)
                    if len(jobs)>=args.jobs:break
            if not jobs:raise ValueError('Cyclic or incomplete partition')
            complete,_=wait(jobs,return_when=FIRST_COMPLETED)
            for task in complete:
                i=jobs.pop(task);done[i]=task.result()
            if len(done)%100==0 or len(done)==total:print('Checked',len(done),'of',total,flush=True)
    if args.sample:
        print('Sample verified. Full root not checked in sample mode.')
        return
    k=compile_one('FiveTreeRoot',ROOT/'FiveTreeRoot.lean',[done[total-1]])
    compile_one('FiveComplete',ROOT/'FiveComplete.lean',[k,checked['FiveConclusion'],checked['FiveTreeMeaning']])
    print('Verified the five-copy exclusion for every possible size.')
if __name__=='__main__':main()
