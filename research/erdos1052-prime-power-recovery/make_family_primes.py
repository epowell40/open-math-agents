"""Generate a light lookup table and separate Lucas proofs for its entries."""
import argparse
import json
from pathlib import Path
import re
from sympy import factorint, isprime, primitive_root


def generate(values, source, out):
    values = sorted(set(values))
    assert all(p>10**7 and isprime(p) for p in values)
    listed = "[" + ",".join(map(str, values)) + "]"
    table = ["import Mathlib.Data.Nat.Basic", "namespace OMA.FamilyProfiles",
             f"def primeList : List ℕ := {listed}",
             "def listedPrime (p : ℕ) := decide (10000000<p) && decide (p∈primeList)",
             "end OMA.FamilyProfiles"]
    (out/"FamilyPrimeList.lean").write_text("\n".join(table)+"\n")
    previous = {int(x) for x in re.findall(r"^theorem prime(\d+) :", source.read_text(), re.M)}
    def theorem(p):
        return ("OMA.FiveCopies." if p in previous else "") + f"prime{p}"
    needed = set(values)-previous
    todo = list(needed)
    while todo:
        p = todo.pop()
        if p>2000:
            for q in map(int, factorint(p-1)):
                if q not in needed and q not in previous:
                    needed.add(q)
                    todo.append(q)
    lines = ["import FamilyPrimeList", "import FivePrimes", "namespace OMA.FamilyProfiles",
             "open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)",
             "set_option maxHeartbeats 8000000", "set_option maxRecDepth 20000"]
    for p in sorted(needed):
        start = f"private theorem prime{p} : Nat.Prime {p} := by"
        if p<=2000:
            lines.append(start+" norm_num")
            continue
        g = int(primitive_root(p))
        factors = sorted(factorint(p-1).items())
        terms = ", ".join(f"{q}^{e}" for q,e in factors)
        lines.extend([start, f"  refine lucas_primality {p} ({g} : ZMod {p}) ?_ (fun q hq hd => ?_)",
                      f"  · rw [show {p}-1={p-1} by norm_num]", "    reduce_mod_char",
                      f"  · have e : {p}-1 = [{terms}].prod := by norm_num", "    rw [e] at hd",
                      "    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd",
                      "    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx",
                      "    rcases hx with " + " | ".join(["rfl"]*len(factors))])
        for q,_ in factors:
            power = (p-1)//q
            indent = "      " if len(factors)>1 else "    "
            step = "    · " if len(factors)>1 else indent
            lines.extend([step+f"have h1 := (Nat.prime_dvd_prime_iff_eq hq {theorem(q)}).mp (hq.dvd_of_dvd_pow hqx)",
                          indent+"subst h1", indent+f"rw [show ({p}-1)/{q}={power} by norm_num]",
                          indent+f"have residue : ({g}:ZMod {p})^{power} = (({pow(g,power,p)}:ℕ):ZMod {p}) := by",
                          indent+"  push_cast", indent+"  reduce_mod_char", indent+"rw [residue]",
                          indent+"exact zmod_ne_one (by norm_num)"])
    lines.extend(["theorem listed_prime_sound {p : ℕ} (h : listedPrime p=true) : p.Prime := by",
                  "  have mem : p∈primeList := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2",
                  "  simp only [primeList,List.mem_cons,List.mem_nil_iff,or_false] at mem"])
    if values:
        lines.append("  rcases mem with "+"|".join(["rfl"]*len(values)))
        lines.extend("  · exact "+theorem(p) for p in values)
    else:
        lines.append("  exact mem.elim")
    lines.extend(["end OMA.FamilyProfiles", "#print axioms OMA.FamilyProfiles.listed_prime_sound"])
    (out/"FamilyPrimeProofs.lean").write_text("\n".join(lines)+"\n")
    print("Generated",len(values),"table entries and",len(needed),"new prime certificates")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    generate(map(int,json.loads(args.record.read_text())["large_primes"]),
             Path(__file__).with_name("FivePrimes.lean"),args.output)
