import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level40

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^40)=2^40) (keep : Preserves n {326895348124320718380574179329}) :
    3^2∣n := by
  have e2_326895348124320718380574179329 := seed (r:=326895348124320718380574179329) level (by decide +kernel)
  have m326895348124320718380574179329 := member h (two_member h) OMA.FermatPathPrimes.p326895348124320718380574179329 (by decide) e2_326895348124320718380574179329
  have s326895348124320718380574179329 := preserved_shift (keep 326895348124320718380574179329 (by decide) m326895348124320718380574179329 (by decide))
  exact square h m326895348124320718380574179329 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣326895348124320718380574179329+1).trans s326895348124320718380574179329)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^40)=2^40) (keep : Preserves n {3919,5220107,326895348124320718380574179329}) :
    5^2∣n := by
  have e2_326895348124320718380574179329 := seed (r:=326895348124320718380574179329) level (by decide +kernel)
  have m326895348124320718380574179329 := member h (two_member h) OMA.FermatPathPrimes.p326895348124320718380574179329 (by decide) e2_326895348124320718380574179329
  have s326895348124320718380574179329 := preserved_shift (keep 326895348124320718380574179329 (by decide) m326895348124320718380574179329 (by decide))
  have e326895348124320718380574179329_5220107 := (by decide : 5220107∣326895348124320718380574179329+1).trans s326895348124320718380574179329
  have m5220107 := member h m326895348124320718380574179329 OMA.FermatPathPrimes.p5220107 (by decide) e326895348124320718380574179329_5220107
  have s5220107 := preserved_shift (keep 5220107 (by decide) m5220107 (by decide))
  have e5220107_3919 := (by decide : 3919∣5220107+1).trans s5220107
  have m3919 := member h m5220107 OMA.FermatPathPrimes.p3919 (by decide) e5220107_3919
  have s3919 := preserved_shift (keep 3919 (by decide) m3919 (by decide))
  exact collision h m326895348124320718380574179329 m3919 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣326895348124320718380574179329+1).trans s326895348124320718380574179329) ((by decide : 5∣3919+1).trans s3919)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^40)=2^40) (only : Only n z) :
    z∈({326895348124320718380574179329} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({326895348124320718380574179329} : Finset ℕ)) ∩ (insert 5 ({3919,5220107,326895348124320718380574179329} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({326895348124320718380574179329} : Finset ℕ)) ∩ (insert 5 ({3919,5220107,326895348124320718380574179329} : Finset ℕ))=({326895348124320718380574179329} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^40)=2^40) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level40
#print axioms OMA.FermatPaths.Level40.restriction
#print axioms OMA.FermatPaths.Level40.even_repeat
