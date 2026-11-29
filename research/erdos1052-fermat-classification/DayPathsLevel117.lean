import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level117

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^117)=2^117) (keep : Preserves n {9304595970494411110326649421962412033}) :
    3^2∣n := by
  have e2_9304595970494411110326649421962412033 := seed (r:=9304595970494411110326649421962412033) level (by decide +kernel)
  have m9304595970494411110326649421962412033 := member h (two_member h) OMA.WidePathPrimes.p9304595970494411110326649421962412033 (by decide) e2_9304595970494411110326649421962412033
  have s9304595970494411110326649421962412033 := preserved_shift (keep 9304595970494411110326649421962412033 (by decide) m9304595970494411110326649421962412033 (by decide))
  exact square h m9304595970494411110326649421962412033 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣9304595970494411110326649421962412033+1).trans s9304595970494411110326649421962412033)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^117)=2^117) (only : Only n z) :
    z∈({3,9304595970494411110326649421962412033} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have all : z∈(insert 3 ({9304595970494411110326649421962412033} : Finset ℕ)) := g0
  exact (show (insert 3 ({9304595970494411110326649421962412033} : Finset ℕ))=({3,9304595970494411110326649421962412033} : Finset ℕ) by decide) ▸ all



end OMA.FermatPaths.Level117
#print axioms OMA.FermatPaths.Level117.restriction
