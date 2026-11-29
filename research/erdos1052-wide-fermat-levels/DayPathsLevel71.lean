import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level71

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^71)=2^71) (keep : Preserves n {6450752615599935361908737}) :
    3^2∣n := by
  have e2_6450752615599935361908737 := seed (r:=6450752615599935361908737) level (by decide +kernel)
  have m6450752615599935361908737 := member h (two_member h) OMA.WidePathPrimes.p6450752615599935361908737 (by decide) e2_6450752615599935361908737
  have s6450752615599935361908737 := preserved_shift (keep 6450752615599935361908737 (by decide) m6450752615599935361908737 (by decide))
  exact square h m6450752615599935361908737 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣6450752615599935361908737+1).trans s6450752615599935361908737)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^71)=2^71) (only : Only n z) :
    z∈({3,6450752615599935361908737} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have all : z∈(insert 3 ({6450752615599935361908737} : Finset ℕ)) := g0
  exact (show (insert 3 ({6450752615599935361908737} : Finset ℕ))=({3,6450752615599935361908737} : Finset ℕ) by decide) ▸ all



end OMA.FermatPaths.Level71
#print axioms OMA.FermatPaths.Level71.restriction
