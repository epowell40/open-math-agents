import DayLow257Assemble00
import DayLow257Core

namespace OMA.Low257
open Search
theorem bound {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P) (no19 : 19∉P)
    (closed : ∀p∈P,¬257∣p+1)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*∏p∈P,p := by
  apply finish _ pr base no19 closed ledger strict
  exact sound_certificate (show Certified initial from done0007)
end OMA.Low257
#print axioms OMA.Low257.bound
