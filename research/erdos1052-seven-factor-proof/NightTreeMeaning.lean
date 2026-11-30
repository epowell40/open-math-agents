import NightTreeExec
import NightNode

/-! Connect the arithmetic certificates to the previously proved mathematical search. -/
namespace OMA.NightTree
open OMA.ReservedSeven.Search

theorem sound {s : State} (c : Closed s) : impossible s :=
  c impossible (fun fac t o kids pass saved => OMA.NightSeven.Node.closed fac t o kids pass saved)

end OMA.NightTree
#print axioms OMA.NightTree.sound
