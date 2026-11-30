"""Recheck the largest-component reduction in the pinned Lake environment."""
import argparse
from hashlib import sha1
import os
from pathlib import Path
import re
import subprocess


IMPORTS = {
    "R1": "10c01c7ff558c9e08596993653aaa0a764ad4189",
    "R1.H2.R1": "9a775dfe13dc1cb9b6a25ce9198272af8b55f882",
    "R1.H2.R1.H1.R1": "dd8a4a6af2d243cac340f70e7afbbe40cb9192bb",
    "R2": "c5f40fc45e3bbb0fe864d5dab587d9088818cec6",
}
PROOFS = [
    "NightFermatContraction", "NightLargestComponent", "NightLargestExamples", "NightLargestFermat",
    "NightSquarefreeRecovery", "NightDecodeStep", "NightBinaryExec", "NightBinaryBounds",
    "NightBinaryMeaning", "NightBinaryActual", "NightBinarySmall", "NightBinaryResult",
    "NightLargestNewFermat",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    if work.exists() and any(work.iterdir()):
        parser.error("Use an empty output directory")
    if "4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        parser.error("Use the project's pinned Lean 4.33.1")
    (work / "OMAReductions").mkdir(parents=True)
    (work / "logs").mkdir()
    package = Path(__file__).resolve().parent
    sources = {}
    for suffix, expected in IMPORTS.items():
        name = "Erdos1052.erdos_1052." + suffix
        data = (args.project / "reductions" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != expected:
            parser.error(f"Different project source for {name}")
        sources[Path("OMAReductions") / ("R_" + name.replace(".", "_") + ".lean")] = data
    for name in PROOFS:
        filename = Path(name + ".lean")
        sources[filename] = (package / filename).read_bytes()
    paths = [str(Path(value).resolve()) for value in os.environ.get("LEAN_PATH", "").split(os.pathsep) if value]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]))
    for relative, data in sources.items():
        (work / relative).write_bytes(data)
        log = work / "logs" / (relative.stem + ".log")
        with log.open("w") as output:
            subprocess.run(["lean", "-j", "1", "-o", str(relative.with_suffix(".olean")), str(relative)],
                           cwd=work, env=env, check=True, stdout=output, stderr=subprocess.STDOUT)
        printed = log.read_text()
        if "declaration uses 'sorry'" in printed:
            raise ValueError(f"Incomplete proof in {log}")
        if relative.stem in PROOFS and relative.stem != "NightBinaryExec":
            required = set(re.findall(rb"^#print axioms (\S+)", data, re.M))
            audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", printed)
            independent = set(re.findall(rb"'([^']+)' does not depend on any axioms", printed.encode()))
            if ({name.encode() for name, _ in audited} | independent) != required or not required:
                raise ValueError(f"Incomplete theorem audit in {log}")
            if any({key.strip() for key in keys.split(",")} - ALLOWED for _, keys in audited):
                raise ValueError(f"Unexpected axiom in {log}")
        print("Checked", relative, flush=True)


if __name__ == "__main__":
    main()
