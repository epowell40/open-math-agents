import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level5
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^5)=2^5) (keep : Preserves n {107,641}) :
    3^2∣n := by
  have e2_641 := seed (r:=641) level (by decide +kernel)
  have m641 := member h (two_member h) OMA.SparsePowerPrimes.p641 (by decide) e2_641
  have s641 := preserved_shift (keep 641 (by decide) m641 (by decide))
  have e641_107 := (by decide : 107∣641+1).trans s641
  have m107 := member h m641 OMA.FermatPathPrimes.p107 (by decide) e641_107
  have s107 := preserved_shift (keep 107 (by decide) m107 (by decide))
  exact collision h m641 m107 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣641+1).trans s641) ((by decide : 3∣107+1).trans s107)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^5)=2^5) (keep : Preserves n {27919,55837,335021,3350209,6700417}) :
    5^2∣n := by
  have e2_6700417 := seed (r:=6700417) level (by decide +kernel)
  have m6700417 := member h (two_member h) OMA.LowClassPrimes.p6700417 (by decide) e2_6700417
  have s6700417 := preserved_shift (keep 6700417 (by decide) m6700417 (by decide))
  have e6700417_3350209 := (by decide : 3350209∣6700417+1).trans s6700417
  have m3350209 := member h m6700417 OMA.LowClassPrimes.p3350209 (by decide) e6700417_3350209
  have s3350209 := preserved_shift (keep 3350209 (by decide) m3350209 (by decide))
  have e3350209_335021 := (by decide : 335021∣3350209+1).trans s3350209
  have m335021 := member h m3350209 OMA.LowClassPrimes.p335021 (by decide) e3350209_335021
  have s335021 := preserved_shift (keep 335021 (by decide) m335021 (by decide))
  have e335021_55837 := (by decide : 55837∣335021+1).trans s335021
  have m55837 := member h m335021 OMA.LowClassPrimes.p55837 (by decide) e335021_55837
  have s55837 := preserved_shift (keep 55837 (by decide) m55837 (by decide))
  have e55837_27919 := (by decide : 27919∣55837+1).trans s55837
  have m27919 := member h m55837 OMA.LowClassPrimes.p27919 (by decide) e55837_27919
  have s27919 := preserved_shift (keep 27919 (by decide) m27919 (by decide))
  exact collision h m3350209 m27919 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣3350209+1).trans s3350209) ((by decide : 5∣27919+1).trans s27919)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^5)=2^5) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({107,641} : Finset ℕ)) ∩ (insert 5 ({27919,55837,335021,3350209,6700417} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({107,641} : Finset ℕ)) ∩ (insert 5 ({27919,55837,335021,3350209,6700417} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^5)=2^5) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^5)=2^5) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level5
#print axioms OMA.FermatPaths.LowClass.Level5.restriction
#print axioms OMA.FermatPaths.LowClass.Level5.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level5.even_repeat
