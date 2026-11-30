import NightTreeRoot
import NightFinalBridge

/-! Unconditional conclusions of the full finite certificate. -/
namespace OMA.NightTree
theorem project_seven_gap :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 :=
  project_result original_root

theorem seven_excluded {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : n.factorization 3≠7 :=
  no_seven original_root h onlyThree

end OMA.NightTree
#print axioms OMA.NightTree.project_seven_gap
#print axioms OMA.NightTree.seven_excluded
