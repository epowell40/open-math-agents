import DayReservedExec

/-! Independent, single-step arithmetic certificates for the reserved-prime search. -/
namespace OMA.NightTree
open OMA.ReservedSeven.Search

def valid (fac : ℕ → ℕ) (s : State) (o : Option Offer) (kids : List State) : Bool :=
  above s || match o with
    | none => adequate s (threshold s) && testBranches fac s (threshold s) (fun t => decide (t∈kids))
    | some opt => testOffer fac s opt && testBranches fac s opt.k (fun t => decide (t∈kids))

def Closed (s : State) : Prop := ∀ good : State → Prop,
  (∀ fac t o kids, valid fac t o kids=true → (∀u∈kids,good u) → good t) → good s

theorem node (fac : ℕ → ℕ) (s : State) (o : Option Offer) (kids : List State)
    (pass : valid fac s o kids=true) (saved : ∀t∈kids,Closed t) : Closed s :=
  fun good step => step fac s o kids pass (fun t mem => saved t mem good step)

end OMA.NightTree
#print axioms OMA.NightTree.node
