"""Replay the one outstanding Boolean computation in the pinned Lean environment."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--hints',type=Path,help='Reuse an existing complete hint file')
args = parser.parse_args()
with tempfile.TemporaryDirectory(prefix='reserved-seven-') as directory:
    work = Path(directory)
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join([directory,*paths])
    for name in ('DayReservedExec.lean','DayReservedReplay.lean'):
        shutil.copyfile(root/name,work/name)
    subprocess.run(['lean','-j','1','-o','DayReservedExec.olean','DayReservedExec.lean'],
                   cwd=work,env=env,check=True)
    hints = args.hints.resolve() if args.hints else work/'hints.txt'
    if not args.hints:
        subprocess.run([sys.executable,str(root/'make_full_hints.py'),str(hints)],check=True)
    digest = hashlib.sha256()
    with hints.open('rb') as file:
        for block in iter(lambda:file.read(1024*1024),b''):
            digest.update(block)
    print('Hint SHA-256',digest.hexdigest(),flush=True)
    run = subprocess.run(['lean','--run','DayReservedReplay.lean',str(hints)],
                         cwd=work,env=env,check=True,text=True,stdout=subprocess.PIPE)
    print(run.stdout,end='')
    if 'Mode original root, accepted true.' not in run.stdout:
        raise SystemExit('The original root did not pass.')
