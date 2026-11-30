import UpstreamExclude458
import UpstreamExclude499
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-! Assemble the unconditional portions of @adammcarter's four project reductions
for the exponents between 201 and 800. -/
namespace OMA.ThreeCounts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (three_exponent_residues_200)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1 (core3_residues_new exponent_sieve_new)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1 (core3_residues_800 exponent_sieve_800)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1 (kill3_e359 kill3_e362 kill3_e446 kill3_e487)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1 (kill3_e577)

theorem project_range {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (low : 200<n.factorization 3) (high : n.factorization 3≤800) :
    n.factorization 3=764 := by
  have simple : ∀r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have positive := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have upper : ¬2≤n.factorization r := fun e =>
      three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩)
    omega
  have dv : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dv,h.2.ne'⟩
  obtain ⟨pr,bal⟩ := kernel_balance_one h mem (by decide) simple
  have first := three_exponent_residues_200 h dv simple
  have next := core3_residues_new pr bal
  by_cases lower : n.factorization 3≤500
  · rcases exponent_sieve_new _ low lower first next with e|e|e|e|e|e
    · exact (kill3_e359 pr bal (by rw [e])).elim
    · exact (kill3_e362 pr bal (by rw [e])).elim
    · exact (kill3_e446 pr bal (by rw [e])).elim
    · rw [e] at bal; exact (OMA.Helpers.kill458 pr bal).elim
    · exact (kill3_e487 pr bal (by rw [e])).elim
    · exact (OMA.Erdos1052E499.kill3_e499 pr bal (by rw [e])).elim
  · rcases exponent_sieve_800 _ (by omega) high first next (core3_residues_800 pr bal) with e|e
    · exact (kill3_e577 pr bal (by rw [e])).elim
    · exact e

end OMA.ThreeCounts
#print axioms OMA.ThreeCounts.project_range
