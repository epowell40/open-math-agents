import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level62

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^62)=2^62) (keep : Preserves n {11,12857380619375557476353}) :
    3^2∣n := by
  have e2_12857380619375557476353 := seed (r:=12857380619375557476353) level (by decide +kernel)
  have m12857380619375557476353 := member h (two_member h) OMA.WidePathPrimes.p12857380619375557476353 (by decide) e2_12857380619375557476353
  have s12857380619375557476353 := preserved_shift (keep 12857380619375557476353 (by decide) m12857380619375557476353 (by decide))
  have e12857380619375557476353_11 := (by decide : 11∣12857380619375557476353+1).trans s12857380619375557476353
  have m11 := member h m12857380619375557476353 OMA.FermatPathPrimes.p11 (by decide) e12857380619375557476353_11
  have s11 := preserved_shift (keep 11 (by decide) m11 (by decide))
  exact collision h m12857380619375557476353 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣12857380619375557476353+1).trans s12857380619375557476353) ((by decide : 3∣11+1).trans s11)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n z) :
    z∈({3,11,12857380619375557476353} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have all : z∈(insert 3 ({11,12857380619375557476353} : Finset ℕ)) := g0
  exact (show (insert 3 ({11,12857380619375557476353} : Finset ℕ))=({3,11,12857380619375557476353} : Finset ℕ) by decide) ▸ all



end OMA.FermatPaths.Level62
#print axioms OMA.FermatPaths.Level62.restriction
