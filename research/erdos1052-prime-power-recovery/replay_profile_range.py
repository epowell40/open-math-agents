"""Regenerate the arithmetic checks and verify the classification using the pinned project Lean."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from make_profile_certificate import generate


SUPPORT = [
    "NightSquarefreeRecovery", "NightDecodeStep", "NightDecode", "NightPerfectRecovery",
    "NightPowerfulPart", "NightPowerfulRange", "NightPowerfulSweep", "NightProfileExec",
    "NightProfileWindows", "NightPowerfulTrace", "NightProfileMeaning", "NightProfileConclusion",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_module(work, name, env):
    source = work / (name + ".lean")
    log = work / "logs" / (name + ".log")
    with log.open("w") as output:
        result = subprocess.run(["lean", "-j", "1", "-o", name + ".olean", source.name],
                                cwd=work, env=env, stdout=output, stderr=subprocess.STDOUT)
    message = log.read_text()
    if result.returncode or "sorryAx" in message or "declaration uses 'sorry'" in message:
        raise RuntimeError(f"{name} failed, see {log}")
    required = set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
    audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", message)
    independent = set(re.findall(r"'([^']+)' does not depend on any axioms", message))
    if ({theorem for theorem, _ in audits} | independent) != required:
        raise ValueError(f"Missing axiom report in {log}")
    for theorem, assumptions in audits:
        if set(map(str.strip, assumptions.split(","))) - ALLOWED:
            raise ValueError(f"Unexpected axiom for {theorem}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="Empty directory for this replay")
    parser.add_argument("--limit", type=int, choices=[1000000, 200000000], required=True)
    parser.add_argument("--recovery", type=Path, help="Earlier one-input recovery source directory")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    work = args.work.resolve()
    if work.exists() and any(work.iterdir()):
        parser.error("Choose an empty work directory for an independent replay")
    work.mkdir(parents=True, exist_ok=True)
    (work / "logs").mkdir()
    environment = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in environment.get("LEAN_PATH", "").split(os.pathsep) if p]
    environment["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.33.1" not in version:
        parser.error("Use the project's pinned Lean 4.33.1 environment")
    for module in SUPPORT:
        source = root / (module + ".lean")
        if not source.is_file() and args.recovery:
            source = args.recovery / (module + ".lean")
        if not source.is_file():
            parser.error(f"Supply the earlier recovery sources for {module}")
        shutil.copyfile(source, work / source.name)
        check_module(work, module, environment)
    manifest = generate(args.limit, work)
    for index, name in enumerate(manifest["modules"], start=1):
        check_module(work, name, environment)
        if index % 10 == 0:
            print(f"Checked {index} of {len(manifest['modules'])} arithmetic modules", flush=True)
    for name in (manifest["rows"], manifest["result"]):
        check_module(work, name, environment)
    if args.limit == 1000000:
        shutil.copyfile(root / "ProfilesMillionFour.lean", work / "ProfilesMillionFour.lean")
        check_module(work, "ProfilesMillionFour", environment)
    print(f"Verified the classification through {args.limit:,}; see {work/'logs'}.")


if __name__ == "__main__":
    main()
