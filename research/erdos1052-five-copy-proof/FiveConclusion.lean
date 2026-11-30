import FiveActualBridge
import FiveSmall

/-! Both sides of the exponent split apply to an arbitrary candidate. -/
namespace OMA.FiveCopies
open OMA.SquarefreeRecovery Search

theorem exclude_from_root (result : impossible initial) {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    n.factorization 3≠5 := by
  intro five
  obtain ⟨P,pr,E⟩ := actual h onlyThree five
  by_cases big : 64 ≤ n.factorization 2
  · exact high_impossible result pr E big
  · obtain ⟨w,ps,pass⟩ := small_conflict _ (Nat.lt_of_not_ge big)
    apply trail_sound (s:=P) (by positivity) (fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩) _ E.symm ps pass
    intro p hp dv
    rcases (pr p hp).1.dvd_mul.mp (show p∣2*3 from dv) with d | d
    · have := Nat.le_of_dvd (by decide : 0<2) d
      have := (pr p hp).2
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) d
      have := (pr p hp).2
      omega

end OMA.FiveCopies
#print axioms OMA.FiveCopies.exclude_from_root

namespace OMA.FiveCopies
theorem project_from_exclusion
    (exclude : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3≠5) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact ⟨0,fun n h only five => False.elim (exclude n h only five)⟩
end OMA.FiveCopies
#print axioms OMA.FiveCopies.project_from_exclusion
