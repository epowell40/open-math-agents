import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level61

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^61)=2^61) (keep : Preserves n {11,4057181540151185357230047233}) :
    3^2∣n := by
  have e2_4057181540151185357230047233 := seed (r:=4057181540151185357230047233) level (by decide +kernel)
  have m4057181540151185357230047233 := member h (two_member h) OMA.WidePathPrimes.p4057181540151185357230047233 (by decide) e2_4057181540151185357230047233
  have s4057181540151185357230047233 := preserved_shift (keep 4057181540151185357230047233 (by decide) m4057181540151185357230047233 (by decide))
  have e4057181540151185357230047233_11 := (by decide : 11∣4057181540151185357230047233+1).trans s4057181540151185357230047233
  have m11 := member h m4057181540151185357230047233 OMA.FermatPathPrimes.p11 (by decide) e4057181540151185357230047233_11
  have s11 := preserved_shift (keep 11 (by decide) m11 (by decide))
  exact collision h m4057181540151185357230047233 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣4057181540151185357230047233+1).trans s4057181540151185357230047233) ((by decide : 3∣11+1).trans s11)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^61)=2^61) (keep : Preserves n {97,4057181540151185357230047233}) :
    7^2∣n := by
  have e2_4057181540151185357230047233 := seed (r:=4057181540151185357230047233) level (by decide +kernel)
  have m4057181540151185357230047233 := member h (two_member h) OMA.WidePathPrimes.p4057181540151185357230047233 (by decide) e2_4057181540151185357230047233
  have s4057181540151185357230047233 := preserved_shift (keep 4057181540151185357230047233 (by decide) m4057181540151185357230047233 (by decide))
  have e4057181540151185357230047233_97 := (by decide : 97∣4057181540151185357230047233+1).trans s4057181540151185357230047233
  have m97 := member h m4057181540151185357230047233 OMA.FermatPathPrimes.p97 (by decide) e4057181540151185357230047233_97
  have s97 := preserved_shift (keep 97 (by decide) m97 (by decide))
  exact square h m97 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣97+1).trans s97)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^61)=2^61) (only : Only n z) :
    z∈({4057181540151185357230047233} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({11,4057181540151185357230047233} : Finset ℕ)) ∩ (insert 7 ({97,4057181540151185357230047233} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({11,4057181540151185357230047233} : Finset ℕ)) ∩ (insert 7 ({97,4057181540151185357230047233} : Finset ℕ))=({4057181540151185357230047233} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^61)=2^61) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level61
#print axioms OMA.FermatPaths.Level61.restriction
#print axioms OMA.FermatPaths.Level61.even_repeat
