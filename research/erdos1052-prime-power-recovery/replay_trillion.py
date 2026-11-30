"""Check the one-trillion bound with the pinned project Lean environment."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from make_scaled_certificate import generate
from replay_profile_range import SUPPORT, check_module


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",required=True,type=Path,help="Empty replay directory")
    args=parser.parse_args()
    work=args.work.resolve()
    if work.exists() and any(work.iterdir()):parser.error("Choose an empty work directory")
    if "4.33.1" not in subprocess.check_output(["lean","--version"],text=True):
        parser.error("Use pinned Lean 4.33.1")
    source=Path(__file__).resolve().parent
    paths=[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    env={**os.environ,"LEAN_PATH":os.pathsep.join([str(work),*paths])}
    (work/"logs").mkdir(parents=True)
    names=[*SUPPORT,"NightBinaryExec","NightBinaryBounds","NightBinaryMeaning","NightBinaryActual",
           "NightBinarySmall","NightBinaryResult","NightScaledShape","NightScaledWindows","NightScaledConclusion"]
    for name in names:
        shutil.copyfile(source/(name+".lean"),work/(name+".lean"))
        check_module(work,name,env)
    graph=generate(244140625,work)
    modules=[*graph["modules"],graph["rows"],graph["result"]]
    for i,name in enumerate(modules,1):
        check_module(work,name,env)
        if i%50==0:print(f"Checked {i} of {len(modules)} pieces",flush=True)
    print("Verified the one-trillion repeated-prime bound.")

if __name__=="__main__":
    main()
