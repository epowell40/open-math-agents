"""Give Lean one directory containing both project reduction namespaces."""
from pathlib import Path


def combine_project_imports(work, thirteen, search_paths):
    output = Path(work) / "OMAReductions"
    output.mkdir(parents=True, exist_ok=True)
    required = {"R_Erdos1052_erdos_1052_R1.olean", "R_Erdos1052_erdos_1052_R2.olean"}
    for root in [thirteen, *search_paths]:
        directory = Path(root).resolve() / "OMAReductions"
        if directory == output.resolve() or not directory.is_dir():
            continue
        for proof in directory.glob("R_Erdos1052_erdos_1052_R*.olean"):
            target = output / proof.name
            if not target.exists():
                target.symlink_to(proof.resolve())
            elif target.resolve() != proof.resolve() and target.read_bytes() != proof.read_bytes():
                raise ValueError(f"Conflicting builds of {proof.name}")
    if any(not (output / name).is_file() for name in required):
        raise ValueError("Missing one of the two pinned project reductions")
