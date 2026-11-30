import FiveTreeExec
import FiveSearchCore

/-! Interpret a finite five-copy certificate in the original prime-set model. -/
namespace OMA.FiveTree
open OMA.FiveCopies.Search

theorem sound {s : State} (cert : Closed s) : impossible s := by
  apply cert impossible
  intro fac t hint kids pass ready
  rcases Bool.or_eq_true_iff.mp pass with high|rest
  · intro a P C ha Q fit
    exact impossible_above C.rules ha fit high
  · cases hint with
    | none =>
      obtain ⟨valid,children⟩ := Bool.and_eq_true_iff.mp rest
      exact branch_sound fac valid (fun u hu => ready u (of_decide_eq_true (test_branch children hu)))
    | some o =>
      obtain ⟨valid,children⟩ := Bool.and_eq_true_iff.mp rest
      exact offered_branch o fac (test_offer valid)
        (fun u hu => ready u (of_decide_eq_true (test_branch children hu)))

end OMA.FiveTree
#print axioms OMA.FiveTree.sound
