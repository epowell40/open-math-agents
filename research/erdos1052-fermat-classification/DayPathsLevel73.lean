import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level73

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^73)=2^73) (keep : Preserves n {188894659314785808547841}) :
    7^2∣n := by
  have e2_188894659314785808547841 := seed (r:=188894659314785808547841) level (by decide +kernel)
  have m188894659314785808547841 := member h (two_member h) OMA.WidePathPrimes.p188894659314785808547841 (by decide) e2_188894659314785808547841
  have s188894659314785808547841 := preserved_shift (keep 188894659314785808547841 (by decide) m188894659314785808547841 (by decide))
  exact square h m188894659314785808547841 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣188894659314785808547841+1).trans s188894659314785808547841)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^73)=2^73) (only : Only n z) :
    z∈({7,188894659314785808547841} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have all : z∈(insert 7 ({188894659314785808547841} : Finset ℕ)) := g0
  exact (show (insert 7 ({188894659314785808547841} : Finset ℕ))=({7,188894659314785808547841} : Finset ℕ) by decide) ▸ all



end OMA.FermatPaths.Level73
#print axioms OMA.FermatPaths.Level73.restriction
