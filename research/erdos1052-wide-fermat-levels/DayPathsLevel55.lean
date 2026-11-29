import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level55

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^55)=2^55) (keep : Preserves n {4179340454199820289}) :
    3^2∣n := by
  have e2_4179340454199820289 := seed (r:=4179340454199820289) level (by decide +kernel)
  have m4179340454199820289 := member h (two_member h) OMA.WidePathPrimes.p4179340454199820289 (by decide) e2_4179340454199820289
  have s4179340454199820289 := preserved_shift (keep 4179340454199820289 (by decide) m4179340454199820289 (by decide))
  exact square h m4179340454199820289 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣4179340454199820289+1).trans s4179340454199820289)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^55)=2^55) (only : Only n z) :
    z∈({3,4179340454199820289} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have all : z∈(insert 3 ({4179340454199820289} : Finset ℕ)) := g0
  exact (show (insert 3 ({4179340454199820289} : Finset ℕ))=({3,4179340454199820289} : Finset ℕ) by decide) ▸ all



end OMA.FermatPaths.Level55
#print axioms OMA.FermatPaths.Level55.restriction
