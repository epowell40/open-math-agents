import DayReservedCore

/-! Verify each arithmetic step once, at its explicit starting state. -/
namespace OMA.NightSeven.Node
open OMA.ReservedSeven.Search

def valid (fac : ℕ → ℕ) (s : State) (o : Option Offer) (kids : List State) : Bool :=
  above s || match o with
    | none => adequate s (threshold s) && testBranches fac s (threshold s) (fun t => decide (t∈kids))
    | some opt => testOffer fac s opt && testBranches fac s opt.k (fun t => decide (t∈kids))

theorem closed (fac : ℕ → ℕ) (s : State) (o : Option Offer) (kids : List State)
    (pass : valid fac s o kids=true) (saved : ∀t∈kids,impossible t) : impossible s := by
  intro a P C ha Q fit clear
  rcases Bool.or_eq_true_iff.mp pass with overshoot|h
  · exact impossible_above C.rules ha fit overshoot
  · have good : ∀t,decide (t∈kids)=true → impossible t := fun t ok => saved t (of_decide_eq_true ok)
    cases o with
    | none =>
      obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp h
      exact reserve_step next good ha fit clear (least_below C.rules ha fit ok)
    | some opt =>
      obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp h
      exact reserve_step next good ha fit clear (from_offer C.rules fit ha opt fac (test_offer ok))

end OMA.NightSeven.Node
#print axioms OMA.NightSeven.Node.closed
