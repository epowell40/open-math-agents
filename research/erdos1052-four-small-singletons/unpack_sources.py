"""Inspect or unpack the original checked Lean sources without running them."""
import argparse
import base64
import hashlib
import io
import lzma
from pathlib import Path
import re
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
group = parser.add_mutually_exclusive_group(required=True)
group.add_argument("--list", action="store_true")
group.add_argument("--show", metavar="FILENAME")
group.add_argument("--out", type=Path, metavar="DIRECTORY")
args = parser.parse_args()
root = Path(__file__).resolve().parent
parts = ['SourcePart001.py', 'SourcePart002.py', 'SourcePart003.py', 'SourcePart004.py', 'SourcePart005.py', 'SourcePart006.py', 'SourcePart007.py', 'SourcePart008.py', 'SourcePart009.py', 'SourcePart010.py', 'SourcePart011.py', 'SourcePart012.py', 'SourcePart013.py']
compressed = bytearray()
for name in parts:
    lines = (root / name).read_text(encoding="ascii").splitlines()[1:]
    if not all(line.startswith("# ") for line in lines):
        raise ValueError("Invalid source archive part " + name)
    compressed.extend(base64.b85decode("".join(line[2:] for line in lines)))
if hashlib.sha256(compressed).hexdigest() != "5b0a97180e7198da0d3840911e36bf525d0079412c0ee87205fee1f1847ee05f":
    raise ValueError("Source archive hash mismatch")
with tarfile.open(fileobj=io.BytesIO(lzma.decompress(compressed)), mode="r:") as archive:
    entries = archive.getmembers()
    if len(entries) != 1272 or len({e.name for e in entries}) != 1272:
        raise ValueError("Source archive directory mismatch")
    if not all(e.isfile() and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.(lean|py)", e.name) for e in entries):
        raise ValueError("Invalid source entry")
    if args.list:
        for e in entries:
            print(e.name, e.size)
    elif args.show:
        import sys
        sys.stdout.buffer.write(archive.extractfile(args.show).read())
    else:
        args.out.mkdir(exist_ok=True, parents=True)
        for e in entries:
            dest = args.out / e.name
            data = archive.extractfile(e).read()
            if dest.exists():
                if dest.read_bytes() != data:
                    raise ValueError("A different file already exists at " + str(dest))
            else:
                with dest.open("xb") as target:
                    target.write(data)
        print("Verified and unpacked", len(entries), "files to", args.out)
