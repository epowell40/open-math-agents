"""Replay the ten-quadrillion search using the checked earlier binary ranges."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from make_family_certificate import generate
from project_import_union import combine_project_imports
from replay_profile_range import check_module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    for flag in ["thirteen", "fourteen", "twenty-one", "quadrillion"]:
        parser.add_argument("--"+flag, type=Path, required=True)
    args = parser.parse_args()
    if "4.33.1" not in subprocess.check_output(["lean","--version"], text=True):
        parser.error("Use the project's pinned Lean 4.33.1")
    source = Path(__file__).resolve().parent
    work = args.work.resolve()
    if work.exists() and any(work.iterdir()):
        parser.error("Use a fresh build directory")
    (work/"logs").mkdir(parents=True)
    dependencies = [args.quadrillion.resolve(), args.fourteen.resolve(), args.twenty_one.resolve(), args.thirteen.resolve()]
    expected = ["NightQuadFinalBridge","BinaryExponent14Result","BinaryExponent21Result","OfficialThirteen"]
    for directory, name in zip(dependencies, expected):
        if not (directory/(name+".olean")).is_file():
            parser.error(f"Missing checked dependency {name}")
    paths = [Path(v).resolve() for v in os.environ.get("LEAN_PATH","").split(os.pathsep) if v]
    combine_project_imports(work, args.thirteen, [*dependencies,*paths])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,*dependencies,*paths])))
    support = ["NightFermatContraction","NightSeedForcing","NightScaledFamilies","NightFamiliesOfRange",
               "NightDemandSound","NightDemandActual","NightLevel19","NightNineteenResult",
               "FamilyPrimeList","NightFamilyWindows","FamilyPrimeProofs","NightFamilyMeaning","NightFamilyUpperRange","NightFamilyCoverage"]
    for name in support:
        shutil.copyfile(source/(name+".lean"),work/(name+".lean"))
        check_module(work,name,env)
    graph = generate(work)
    pieces = [*graph["modules"],graph["rows"],graph["result"]]
    for i,name in enumerate(pieces,1):
        check_module(work,name,env)
        if i%100==0:
            print(f"Checked {i} of {len(pieces)}",flush=True)
    print("Verified the ten-quadrillion repeated-part classification.")


if __name__=="__main__":
    main()
