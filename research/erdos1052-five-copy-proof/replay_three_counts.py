"""Combine six original Left to Solve proofs and reductions with the verified five- and seven-copy proof."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

BASE = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1"
PROJECT = {
    "": "8d241c6f65f6432b049a3e2b57bfcb38b54cb69b",
    ".H2.R1": "96136d58d20d43588a13023f0a5e5113d361d9fe",
    ".H1.R1": "4b538b5a9cf3d8c1303aef8acc019030f4dafb41",
    ".H1.R1.H2.R1": "961df3b6f852b45430876d7754cee074ae7228f9",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("project", "imports", "work"):
        ap.add_argument("--" + arg, type=Path, required=True)
    ap.add_argument("--reuse-project", action="store_true",
                    help="Reuse the four earlier verified builds after checking all saved file hashes.")
    args = ap.parse_args()
    work = args.work.resolve()
    if not args.reuse_project and work.exists() and any(work.iterdir()):
        ap.error("Use an empty work directory")
    if "version 4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        ap.error("The pinned Lean 4.33.1 is required")
    folder = work / "OMAReductions"
    folder.mkdir(parents=True, exist_ok=True)
    logs = work / "logs"
    logs.mkdir(exist_ok=True)
    bases = (args.imports.resolve() / "OMAReductions")
    prerequisite = "R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.olean"
    if not (bases / prerequisite).is_file():
        ap.error("Supply the official import build from the two verified certificates")
    for item in bases.iterdir():
        if item.is_file() and item.suffix in (".olean", ".ir"):
            dest = folder / item.name
            if not dest.exists():
                dest.symlink_to(item)
    dirs = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *dirs]))

    def compile_file(path):
        rel = path.relative_to(work)
        out = rel.with_suffix(".olean")
        log = logs / (path.stem + ".log")
        with log.open("w") as stream:
            subprocess.run(["lean", "-j", "1", "-o", str(out), str(rel)], cwd=work,
                           stdout=stream, stderr=subprocess.STDOUT, env=env, check=True)
        text = log.read_text()
        if "declaration uses 'sorry'" in text:
            raise ValueError(f"Incomplete proof in {log}")
        if path.parent == work:
            expected = set(re.findall(r"^#print axioms (\S+)", path.read_text(), re.M))
            found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
            if not expected or {n for n, _ in found} != expected:
                raise ValueError(f"Missing assumption report in {log}")
            if any(set(map(str.strip, ax.split(","))) - ALLOWED for _, ax in found):
                raise ValueError(f"Unexpected assumption in {log}")
        print("Checked", rel, flush=True)

    hashes = {}
    receipt = work / "project-hashes.json"
    cached = json.loads(receipt.read_text()) if args.reuse_project else {}
    for suffix, digest in PROJECT.items():
        name = BASE + suffix
        data = (args.project / "reductions" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != digest:
            ap.error(f"Different project source for {name}")
        path = folder / ("R_" + name.replace(".", "_") + ".lean")
        if not args.reuse_project:
            path.write_bytes(data)
            compile_file(path)
        elif path.read_bytes() != data:
            ap.error(f"Local source changed for {name}")
        hashes[name] = sha256(path.with_suffix(".olean").read_bytes()).hexdigest()
        if args.reuse_project and hashes[name] != cached.get(name):
            ap.error(f"Compiled project proof changed for {name}")
    if not args.reuse_project:
        receipt.write_text(json.dumps(hashes, indent=2))
    # Each original public submission has the same entry-point name, OMA.solution.
    # Give only those entry points distinct names so both proofs can be imported.
    submissions = (
        ("H1", "458", "f6e58d0b947c864ec3e1fe0b528bcc5c23be63ff", "OMA.Helpers.kill458"),
        ("H2", "499", "8fbdb0099f08e8f6be964bc7722700504ea7ddb0", "OMA.Erdos1052E499.kill3_e499"),
    )
    for side, count, expected, theorem in submissions:
        source = args.project / "proofs" / (BASE + ".H2.R1." + side + ".lean")
        raw = source.read_bytes().replace(b"\r\n", b"\n")
        if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != expected:
            ap.error(f"Different official {count}-copy proof")
        original = b"theorem OMA.solution :"
        if raw.count(original) != 1:
            ap.error(f"Unexpected entry point in {source}")
        changed = raw.replace(original, f"theorem OMA.ThreeCounts.entry{count} :".encode())
        path = work / ("UpstreamExclude" + count + ".lean")
        path.write_bytes(changed + f"\n#print axioms {theorem}\n".encode())
        compile_file(path)

    for name in ("NightProjectRange800", "NightThreeCounts800"):
        file = name + ".lean"
        shutil.copyfile(Path(__file__).with_name(file), work / file)
        compile_file(work / file)


if __name__ == "__main__":
    main()
