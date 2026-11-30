import FiveTreeRoot
import FiveTreeMeaning
import FiveConclusion

/-! Exclusion of exactly five factors of three, for every size of candidate. -/
namespace OMA.FiveCopies
theorem five_excluded {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : n.factorization 3≠5 :=
  exclude_from_root (OMA.FiveTree.sound OMA.FiveTree.root_closed) h onlyThree

theorem project_five :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  project_from_exclusion fun _ => five_excluded
end OMA.FiveCopies
#print axioms OMA.FiveCopies.five_excluded
#print axioms OMA.FiveCopies.project_five
