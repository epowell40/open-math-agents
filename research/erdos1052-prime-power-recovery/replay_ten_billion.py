"""Check the ten-billion bound with the project's pinned Lean and Mathlib."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from replay_profile_range import SUPPORT, check_module, generate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="An empty replay directory")
    args = parser.parse_args()
    work = args.work.resolve()
    source = Path(__file__).resolve().parent
    if work.exists() and any(work.iterdir()):
        parser.error("Choose an empty directory")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "4.33.1" not in version:
        parser.error("Use the project's pinned Lean 4.33.1 environment")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    (work / "logs").mkdir(parents=True)
    for name in SUPPORT:
        shutil.copyfile(source / (name + ".lean"), work / (name + ".lean"))
        check_module(work, name, env)
    manifest = generate(10_000_000_000, work)
    modules = [*manifest["modules"], manifest["rows"], manifest["result"]]
    for index, name in enumerate(modules, 1):
        check_module(work, name, env)
        if index % 100 == 0:
            print(f"Checked {index} of {len(modules)} modules", flush=True)
    print(f"Verified the ten-billion classification. Logs are in {work / 'logs'}.")


if __name__ == "__main__":
    main()
