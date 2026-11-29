"""Replay exact trial ranges in a temporary directory using the local C++ compiler."""
import argparse
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("mode", choices=("test", "upper", "lower", "extended"))
parser.add_argument("range", nargs="*", help="Upper: LEVEL START END. Lower or extended: LEVEL BITS START END.")
args = parser.parse_args()
if args.mode == "test" and args.range:
    parser.error("test takes no interval")
if args.mode != "test" and len(args.range) != (3 if args.mode == "upper" else 4):
    parser.error("incorrect number of interval arguments")
root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="fermat-trial-") as tmp:
    modes = ("upper", "lower", "extended") if args.mode == "test" else (args.mode,)
    for mode in modes:
        binary = Path(tmp) / mode
        subprocess.run(["g++", "-O3", "-std=c++17", str(root / ("day_" + mode + "_trial.cpp")), "-o", str(binary)], check=True)
        subprocess.run([str(binary), "--test"], check=True)
        if args.mode != "test":
            subprocess.run([str(binary), *args.range], check=True)
