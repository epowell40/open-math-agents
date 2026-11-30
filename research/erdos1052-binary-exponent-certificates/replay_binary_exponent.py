"""Rebuild a binary-exponent proof using the project's Lean 4.33.1 environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from make_binary_graph import generate


SUPPORT = (
    "NightProfileExec", "NightBinaryExec", "NightDemandExec", "NightDemandWalk",
    "NightRequiredPowers", "NightDemandNodes", "NightDemandChunks", "NightDemandSegments",
    "NightSquarefreeRecovery", "NightDecodeStep", "NightBinaryBounds", "NightBinaryMeaning",
    "NightDemandBounds", "NightDemandChoice", "NightDemandFull", "NightDemandNodeMeaning",
    "NightBinaryActual", "NightDemandRootActual",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(work, name, env):
    source = work / (name + ".lean")
    log = work / "logs" / (name + ".log")
    with log.open("w") as output:
        proc = subprocess.run(["lean", "-j", "1", "-o", name + ".olean", source.name],
                              cwd=work, env=env, stdout=output, stderr=subprocess.STDOUT)
    output = log.read_text()
    if proc.returncode or "declaration uses 'sorry'" in output or "sorryAx" in output:
        raise RuntimeError(f"Lean rejected {name}. See {log}")
    required = set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
    audit = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    no_axioms = set(re.findall(r"'([^']+)' does not depend on any axioms", output))
    if required != ({theorem for theorem, _ in audit} | no_axioms):
        raise RuntimeError(f"Missing theorem report in {log}")
    for theorem, names in audit:
        if set(map(str.strip, names.split(","))) - ALLOWED:
            raise RuntimeError(f"Unexpected assumption in {theorem}. See {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path, help="An empty replay directory")
    parser.add_argument("--exponent", required=True, type=int, choices=(14, 21))
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    work = args.work.resolve()
    if work.is_dir() and any(work.iterdir()):
        parser.error("Choose an empty directory")
    if "4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        parser.error("Use the project's pinned Lean 4.33.1 environment")
    env = os.environ.copy()
    prior = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *prior])
    (work / "logs").mkdir(parents=True)
    for name in SUPPORT:
        shutil.copyfile(source / (name + ".lean"), work / (name + ".lean"))
        verify(work, name, env)
    graph = generate(args.exponent, work, segment_large=(args.exponent == 14))
    modules = [*graph["modules"], graph["root"], graph["result"]]
    for index, name in enumerate(modules, 1):
        verify(work, name, env)
        if index % 25 == 0:
            print(f"Checked {index} of {len(modules)} modules", flush=True)
    print(f"Verified {graph['theorem']}. Logs are in {work / 'logs'}.")


if __name__ == "__main__":
    main()
