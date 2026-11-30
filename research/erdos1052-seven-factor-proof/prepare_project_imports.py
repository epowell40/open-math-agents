"""Build the fourteen official project imports for the seven-copy proof.

Run inside the pinned formal-conjectures Lake environment, with its Erdős 1052
problem module already built. The project checkout stays untouched.
"""
import argparse
from hashlib import sha1
import os
from pathlib import Path
import re
import subprocess


PROJECT_COMMIT = "87114239b2c3612d15a2d62a0e82ecb70e725756"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SOURCES = {
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.lean": "2688c9c2b292eb42975320a8f9400352aad62cd3",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean": "e56b0ba6004c3c6dec266d5a954fe210baf7f0d8",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean": "7a4896ef3c025d7b3bd1f7eda2a3cc29c9b87506",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean": "30c88a3e5e86215be40691ffd9d494b5332ac618",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.lean": "4773c03daf4e3ee4f9685d4beee7aaaa88a02629",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean": "dd8a4a6af2d243cac340f70e7afbbe40cb9192bb",
    "Erdos1052.erdos_1052.R1.H2.R1.lean": "9a775dfe13dc1cb9b6a25ce9198272af8b55f882",
    "Erdos1052.erdos_1052.R1.lean": "10c01c7ff558c9e08596993653aaa0a764ad4189",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.lean": "12afd6f1bd5e2eaf5d1ba8ef46ae48c88a486434",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1.lean": "7a53f97929ddc3afc2857ee7b0e33b488e26109e",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.lean": "f70416353b3b8e3116b0c44a574f378b441d3a4d",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.lean": "a173ae4cfa6be4cdbc014fba73374bbb857c24fe",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.lean": "80647ca2263165589970fcf3918e5a21330d2911",
    "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.lean": "51e7663fee0ca4946f3a1d8b936647ddf1354c64",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True, help="Left to Solve checkout")
    parser.add_argument("--work", type=Path, required=True, help="Empty import build directory")
    args = parser.parse_args()
    work = args.work.resolve()
    if work.exists() and any(work.iterdir()):
        parser.error("Choose an empty build directory")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if commit != FORMAL_COMMIT:
        parser.error("Run this from the pinned formal-conjectures checkout")
    if "4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        parser.error("Use the project's pinned Lean 4.33.1")
    modules = {}
    for filename, expected in SOURCES.items():
        data = (args.project / "reductions" / filename).read_bytes()
        blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if expected != blob:
            parser.error(f"Different source for {filename}. Use project revision {PROJECT_COMMIT}")
        name = "OMAReductions.R_" + filename[:-5].replace(".", "_")
        modules[name] = data
    directory = work / "OMAReductions"
    directory.mkdir(parents=True)
    logs = work / "logs"
    logs.mkdir()
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    finished = set()

    def build(name):
        if name in finished:
            return
        data = modules[name]
        for dependency in re.findall(r"^\s*(?:public\s+)?import\s+(OMAReductions\.\w+)", data.decode(), re.M):
            build(dependency)
        source = Path(*name.split(".")).with_suffix(".lean")
        (work / source).write_bytes(data)
        log = logs / (name + ".log")
        with log.open("w") as output:
            check = subprocess.run(["lean", "-j", "1", "-o", str(source.with_suffix(".olean")), str(source)],
                                   cwd=work, env=env, stdout=output, stderr=subprocess.STDOUT)
        if check.returncode or "declaration uses 'sorry'" in log.read_text():
            raise RuntimeError(f"Failed to prepare {name}. See {log}")
        finished.add(name)
        print(f"Checked project import {len(finished)} of {len(modules)}", flush=True)

    for name in modules:
        build(name)
    print(f"Add {work} to the front of LEAN_PATH for the seven-copy replay.")


if __name__ == "__main__":
    main()
