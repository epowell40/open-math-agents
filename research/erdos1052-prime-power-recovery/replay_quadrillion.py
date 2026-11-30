"""Replay the repeated-prime search through one quadrillion.

Use the pinned project environment and the externally checked exponent-14
and exponent-through-13 builds documented in the accompanying note.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from make_quad_certificate import generate
from replay_profile_range import SUPPORT, check_module
from project_import_union import combine_project_imports


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",required=True,type=Path)
    parser.add_argument("--fourteen",required=True,type=Path,help="Completed exponent-14 replay directory")
    parser.add_argument("--thirteen",required=True,type=Path,help="Output of prepare_thirteen.py")
    args=parser.parse_args()
    source=Path(__file__).resolve().parent
    work=args.work.resolve()
    if work.exists() and any(work.iterdir()):parser.error("Use an empty work directory")
    if "4.33.1" not in subprocess.check_output(["lean","--version"],text=True):parser.error("Use pinned Lean 4.33.1")
    dependencies=[args.fourteen.resolve(),args.thirteen.resolve()]
    for directory,name in zip(dependencies,["BinaryExponent14Result","OfficialThirteen"]):
        if not (directory/(name+".olean")).is_file():parser.error(f"Missing checked dependency {name}")
    packages=[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    env={**os.environ,"LEAN_PATH":os.pathsep.join([str(work),*map(str,dependencies),*packages])}
    (work/"logs").mkdir(parents=True)
    combine_project_imports(work, args.thirteen, [args.fourteen, *packages])
    modules=[*SUPPORT,"NightBinaryExec","NightBinaryBounds","NightBinaryMeaning","NightBinaryActual",
             "NightBinarySmall","NightBinaryResult","NightQuadWindows","FivePrimes","NightQuadFast","NightQuadShape","NightQuadConditional","NightQuadFinalBridge"]
    for name in modules:
        shutil.copyfile(source/(name+".lean"),work/(name+".lean"))
        check_module(work,name,env)
    graph=generate(15258789063,work)
    pieces=[*graph["modules"],graph["rows"],graph["result"]]
    for i,name in enumerate(pieces,1):
        check_module(work,name,env)
        if i%100==0:print(f"Checked {i} of {len(pieces)} pieces",flush=True)
    print("Verified the one-quadrillion repeated-prime classification.")

if __name__=="__main__":
    main()
