import DayFastSound
import DayFastP336

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
private theorem exhausted : impossible initial := by
  intro a P C ha Q fit
  exact @quickSound qstate1008 qchecked1008 a P C ha Q fit
theorem sharp_upper {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^5*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^51+1)*2188*(∏p∈P,(p+1))<2^51*4374*∏p∈P,p :=
  finish (@exhausted) pr base ledger strict
end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.sharp_upper
