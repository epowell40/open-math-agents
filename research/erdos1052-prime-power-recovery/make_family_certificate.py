"""Build exact arithmetic witnesses for the seven possible repeated-part scales."""
import argparse
import json
from pathlib import Path
from family_inputs import intervals, LIMIT, SCALES
from make_profile_certificate import combine, witness


def generate(out, chunk_size=32, per_file=8):
    out.mkdir(parents=True, exist_ok=True)
    modules, row_terms, checks = [], [], []
    pending = []
    theorem_id = 0
    pairs = 0

    def flush():
        if not pending:
            return
        name = f"FamilyPart{len(modules):04d}"
        lines = ["import NightFamilyWindows", f"namespace OMA.FamilyProfiles.{name}",
                 "open OMA.ProfileCheck (Witness)", "set_option Elab.async false",
                 "set_option maxRecDepth 40000", "set_option maxHeartbeats 32000000"]
        lines.extend(code for _, code in pending)
        lines.append(f"end OMA.FamilyProfiles.{name}")
        lines.extend(f"#print axioms OMA.FamilyProfiles.{name}.{label}" for label, _ in pending)
        (out / (name + ".lean")).write_text("\n".join(lines) + "\n")
        modules.append(name)
        pending.clear()

    for i, scale in enumerate(SCALES):
        limit = LIMIT // scale
        lane = []
        end = 1
        for b, count in intervals(scale):
            terms = []
            pairs += count
            for first in range(1, count+1, chunk_size):
                hi = min(first+chunk_size, count+1)
                label = f"w{theorem_id}"
                data = ",".join(witness(scale*a*a*b**3) for a in range(first, hi))
                code = (f"private def data{theorem_id} : List Witness := [{data}]\n"
                        f"theorem {label} : window {scale} {b} {first} {hi} :=\n"
                        f"  chunk_window (ws:=data{theorem_id}) (by decide +kernel) (by rfl)")
                terms.append(f"FamilyPart{len(modules):04d}.{label}")
                pending.append((label, code))
                theorem_id += 1
                if len(pending) == per_file:
                    flush()
            row = f"lane{i}row{b}"
            joined = combine("join_windows", terms)
            row_terms.append(f"private theorem {row} : rows {scale} {limit} {b} {b+1} :=\n"
                             f"  entire_row {joined} (by decide +kernel)")
            lane.append(row)
            end = b+1
        whole = combine("join_rows", lane) if lane else f"empty_rows {scale} {limit} 1"
        row_terms.append(f"theorem lane{i} : rows {scale} {limit} 1 {end} :=\n  {whole}")
        checks.append(f"#print axioms OMA.FamilyProfiles.Complete.lane{i}")
        print("Generated scale", scale, "with", len(lane), "rows", flush=True)
    flush()
    rows = "FamilyAllRows"
    lines = [*(f"import {name}" for name in modules), "namespace OMA.FamilyProfiles.Complete",
             "set_option maxRecDepth 50000", *row_terms, "end OMA.FamilyProfiles.Complete", *checks]
    (out / (rows + ".lean")).write_text("\n".join(lines) + "\n")
    final = "FamilyConclusion"
    lines = [f"import {rows}", "import NightFamilyMeaning", "import NightFamilyCoverage",
             "namespace OMA.PerfectRecovery", f"theorem classify{LIMIT} {{n : ℕ}} (h : Erdos1052.IsUnitaryPerfect n)",
             f"    (small : powerfulPart n≤{LIMIT}) : oneOfFive n := by", "  by_contra bad",
             "  have shape := all_families h bad", "  rcases shape with "+"|".join(["lane"]*len(SCALES))]
    for i in range(len(SCALES)):
        lines.append(f"  · exact bad (family_from_rows OMA.FamilyProfiles.Complete.lane{i} (by decide) (by decide) h lane small (by decide))")
    lines.extend(["end OMA.PerfectRecovery", f"#print axioms OMA.PerfectRecovery.classify{LIMIT}"])
    (out / (final + ".lean")).write_text("\n".join(lines) + "\n")
    record = dict(limit=LIMIT, columns=len(row_terms)-len(checks), pairs=pairs, windows=theorem_id,
                  modules=modules, rows=rows, result=final)
    (out / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")
    print("Wrote", len(modules), "arithmetic modules covering", pairs, "pairs", flush=True)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    generate(parser.parse_args().out)
