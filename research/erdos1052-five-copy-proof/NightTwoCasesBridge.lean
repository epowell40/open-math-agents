import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

/-! Combine the two complete exclusions with the project's sieve through 200. -/
namespace OMA.TwoCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (three_exponent_cases_200)

def Excluded (k : ℕ) := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3 ≠ k

theorem remaining (five : Excluded 5) (seven : Excluded 7) {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (only : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (other : n ≠ 90) :
    n.factorization 3=11 ∨ n.factorization 3=13 ∨ n.factorization 3=19 ∨ 200 < n.factorization 3 := by
  by_cases hi : 200 < n.factorization 3
  · exact Or.inr (Or.inr (Or.inr hi))
  have hn := h.2.ne'
  have lower := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (((only 3).mpr rfl).2.2)
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr two three
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2 ≤ n.factorization r := fun he =>
      three ((only r).mp ⟨pp,two,(pp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    omega
  have cases := three_exponent_cases_200 h lower (Nat.le_of_not_gt hi) simple
  have f := five n h only
  have s := seven n h only
  rcases cases with p|p|p|p|p|p <;> omega

theorem project_parent (five : Excluded 5) (seven : Excluded 7) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0,fun n h only either => ?_⟩
  rcases either with f|s
  · exact False.elim (five n h only f)
  · exact False.elim (seven n h only s)

end OMA.TwoCases
#print axioms OMA.TwoCases.remaining
#print axioms OMA.TwoCases.project_parent
