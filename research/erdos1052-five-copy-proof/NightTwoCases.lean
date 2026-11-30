import NightCompleteSeven
import FiveComplete
import NightTwoCasesBridge

/-! Apply both arithmetic certificates to the project's earlier joint branch. -/
namespace OMA.TwoCases
theorem survivors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (other : n ≠ 90) :
    n.factorization 3=11 ∨ n.factorization 3=13 ∨ n.factorization 3=19 ∨ 200 < n.factorization 3 :=
  remaining (fun _ => OMA.FiveCopies.five_excluded) (fun _ => OMA.NightTree.seven_excluded) h only other

theorem joint_project_statement : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H1 :=
  project_parent (fun _ => OMA.FiveCopies.five_excluded) (fun _ => OMA.NightTree.seven_excluded)
end OMA.TwoCases
#print axioms OMA.TwoCases.survivors
#print axioms OMA.TwoCases.joint_project_statement
