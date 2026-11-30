import NightKiloArithmetic
import NightThreeCounts800

/-! The project sieves, the overnight five- and seven-copy exclusions, and 47
further divisibility obstructions give ten necessary counts through 1000. -/
namespace OMA.KiloCounts
set_option maxRecDepth 30000
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (three_exponent_residues_200 odd_mul_three_200)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1
  (core3_residues_new odd_mul_three_new)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
  (core3_residues_800 odd_mul_three_800)

private theorem upper {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (lo : 800<n.factorization 3) (hi : n.factorization 3≤1000) :
    n.factorization 3∈remaining := by
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization r := fun k =>
      three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr k⟩)
    omega
  have div : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div,h.2.ne'⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one h mem (by decide) simple
  rcases range_split lo hi with ⟨d,member,res⟩ | allowed
  · simp only [sieve,List.mem_append] at member
    rcases member with ((a|b)|c)|dnew
    · exact ((odd_mul_three_200 (three_exponent_residues_200 h div simple)) d (early_member a) res).elim
    · exact ((odd_mul_three_new (three_exponent_residues_200 h div simple) (core3_residues_new pr eq)) d (middle_member b) res).elim
    · exact ((odd_mul_three_800 (core3_residues_800 pr eq)) d (late_member c) res).elim
    · exact (table_sound dnew pr eq (power_divides res)).elim
  · exact allowed

theorem through_thousand {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (other : n≠90) (bound : n.factorization 3≤1000) :
    n.factorization 3 ∈ ([11,13,19,764,811,827,877,914,953,983] : List ℕ) := by
  change n.factorization 3∈([11,13,19,764] : List ℕ) ++ remaining
  apply List.mem_append.mpr
  by_cases small : n.factorization 3≤800
  · exact Or.inl (OMA.ThreeCounts.survivors_through_eight_hundred h only other small)
  · exact Or.inr (upper h only (by omega) bound)

end OMA.KiloCounts
#print axioms OMA.KiloCounts.through_thousand
