import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level31

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^31)=2^31) (keep : Preserves n {41,3352259691276003929527,46931635677864055013377}) :
    7^2∣n := by
  have e2_46931635677864055013377 := seed (r:=46931635677864055013377) level (by decide +kernel)
  have m46931635677864055013377 := member h (two_member h) OMA.FermatPathPrimes.p46931635677864055013377 (by decide) e2_46931635677864055013377
  have s46931635677864055013377 := preserved_shift (keep 46931635677864055013377 (by decide) m46931635677864055013377 (by decide))
  have e46931635677864055013377_3352259691276003929527 := (by decide : 3352259691276003929527∣46931635677864055013377+1).trans s46931635677864055013377
  have m3352259691276003929527 := member h m46931635677864055013377 OMA.FermatPathPrimes.p3352259691276003929527 (by decide) e46931635677864055013377_3352259691276003929527
  have s3352259691276003929527 := preserved_shift (keep 3352259691276003929527 (by decide) m3352259691276003929527 (by decide))
  have e3352259691276003929527_41 := (by decide : 41∣3352259691276003929527+1).trans s3352259691276003929527
  have m41 := member h m3352259691276003929527 OMA.FermatPathPrimes.p41 (by decide) e3352259691276003929527_41
  have s41 := preserved_shift (keep 41 (by decide) m41 (by decide))
  exact collision h m46931635677864055013377 m41 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣46931635677864055013377+1).trans s46931635677864055013377) ((by decide : 7∣41+1).trans s41)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^31)=2^31) (keep : Preserves n {159526159847,3352259691276003929527,46931635677864055013377}) :
    3^2∣n := by
  have e2_46931635677864055013377 := seed (r:=46931635677864055013377) level (by decide +kernel)
  have m46931635677864055013377 := member h (two_member h) OMA.FermatPathPrimes.p46931635677864055013377 (by decide) e2_46931635677864055013377
  have s46931635677864055013377 := preserved_shift (keep 46931635677864055013377 (by decide) m46931635677864055013377 (by decide))
  have e46931635677864055013377_3352259691276003929527 := (by decide : 3352259691276003929527∣46931635677864055013377+1).trans s46931635677864055013377
  have m3352259691276003929527 := member h m46931635677864055013377 OMA.FermatPathPrimes.p3352259691276003929527 (by decide) e46931635677864055013377_3352259691276003929527
  have s3352259691276003929527 := preserved_shift (keep 3352259691276003929527 (by decide) m3352259691276003929527 (by decide))
  have e3352259691276003929527_159526159847 := (by decide : 159526159847∣3352259691276003929527+1).trans s3352259691276003929527
  have m159526159847 := member h m3352259691276003929527 OMA.FermatPathPrimes.p159526159847 (by decide) e3352259691276003929527_159526159847
  have s159526159847 := preserved_shift (keep 159526159847 (by decide) m159526159847 (by decide))
  exact square h m159526159847 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣159526159847+1).trans s159526159847)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^31)=2^31) (only : Only n z) :
    z∈({3352259691276003929527,46931635677864055013377} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 7 ({41,3352259691276003929527,46931635677864055013377} : Finset ℕ)) ∩ (insert 3 ({159526159847,3352259691276003929527,46931635677864055013377} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 7 ({41,3352259691276003929527,46931635677864055013377} : Finset ℕ)) ∩ (insert 3 ({159526159847,3352259691276003929527,46931635677864055013377} : Finset ℕ))=({3352259691276003929527,46931635677864055013377} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^31)=2^31) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level31
#print axioms OMA.FermatPaths.Level31.restriction
#print axioms OMA.FermatPaths.Level31.even_repeat
