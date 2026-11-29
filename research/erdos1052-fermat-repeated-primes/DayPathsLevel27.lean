import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level27

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^27)=2^27) (keep : Preserves n {179,151413703311361}) :
    3^2∣n := by
  have e2_151413703311361 := seed (r:=151413703311361) level (by decide +kernel)
  have m151413703311361 := member h (two_member h) OMA.FermatPathPrimes.p151413703311361 (by decide) e2_151413703311361
  have s151413703311361 := preserved_shift (keep 151413703311361 (by decide) m151413703311361 (by decide))
  have e151413703311361_179 := (by decide : 179∣151413703311361+1).trans s151413703311361
  have m179 := member h m151413703311361 OMA.FermatPathPrimes.p179 (by decide) e151413703311361_179
  have s179 := preserved_shift (keep 179 (by decide) m179 (by decide))
  exact square h m179 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣179+1).trans s179)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^27)=2^27) (keep : Preserves n {236399,3503797707257,21022786243541,231292694251438081}) :
    5^2∣n := by
  have e2_231292694251438081 := seed (r:=231292694251438081) level (by decide +kernel)
  have m231292694251438081 := member h (two_member h) OMA.FermatPathPrimes.p231292694251438081 (by decide) e2_231292694251438081
  have s231292694251438081 := preserved_shift (keep 231292694251438081 (by decide) m231292694251438081 (by decide))
  have e231292694251438081_21022786243541 := (by decide : 21022786243541∣231292694251438081+1).trans s231292694251438081
  have m21022786243541 := member h m231292694251438081 OMA.FermatPathPrimes.p21022786243541 (by decide) e231292694251438081_21022786243541
  have s21022786243541 := preserved_shift (keep 21022786243541 (by decide) m21022786243541 (by decide))
  have e21022786243541_3503797707257 := (by decide : 3503797707257∣21022786243541+1).trans s21022786243541
  have m3503797707257 := member h m21022786243541 OMA.FermatPathPrimes.p3503797707257 (by decide) e21022786243541_3503797707257
  have s3503797707257 := preserved_shift (keep 3503797707257 (by decide) m3503797707257 (by decide))
  have e3503797707257_236399 := (by decide : 236399∣3503797707257+1).trans s3503797707257
  have m236399 := member h m3503797707257 OMA.FermatPathPrimes.p236399 (by decide) e3503797707257_236399
  have s236399 := preserved_shift (keep 236399 (by decide) m236399 (by decide))
  exact square h m236399 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣236399+1).trans s236399)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^27)=2^27) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({179,151413703311361} : Finset ℕ)) ∩ (insert 5 ({236399,3503797707257,21022786243541,231292694251438081} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({179,151413703311361} : Finset ℕ)) ∩ (insert 5 ({236399,3503797707257,21022786243541,231292694251438081} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^27)=2^27) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^27)=2^27) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level27
#print axioms OMA.FermatPaths.Level27.restriction
#print axioms OMA.FermatPaths.Level27.two_repeats
#print axioms OMA.FermatPaths.Level27.even_repeat
