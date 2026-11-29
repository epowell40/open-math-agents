import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level16
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^16)=2^16) (keep : Preserves n {113,3653777,825753601}) :
    3^2∣n := by
  have e2_825753601 := seed (r:=825753601) level (by decide +kernel)
  have m825753601 := member h (two_member h) OMA.LowClassPrimes.p825753601 (by decide) e2_825753601
  have s825753601 := preserved_shift (keep 825753601 (by decide) m825753601 (by decide))
  have e825753601_113 := (by decide : 113∣825753601+1).trans s825753601
  have m113 := member h m825753601 OMA.FermatPathPrimes.p113 (by decide) e825753601_113
  have s113 := preserved_shift (keep 113 (by decide) m113 (by decide))
  have e825753601_3653777 := (by decide : 3653777∣825753601+1).trans s825753601
  have m3653777 := member h m825753601 OMA.LowClassPrimes.p3653777 (by decide) e825753601_3653777
  have s3653777 := preserved_shift (keep 3653777 (by decide) m3653777 (by decide))
  exact collision h m113 m3653777 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣113+1).trans s113) ((by decide : 3∣3653777+1).trans s3653777)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^16)=2^16) (keep : Preserves n {241,240517,188981757975021318420037633}) :
    11^2∣n := by
  have e2_188981757975021318420037633 := seed (r:=188981757975021318420037633) level (by decide +kernel)
  have m188981757975021318420037633 := member h (two_member h) OMA.LowClassPrimes.p188981757975021318420037633 (by decide) e2_188981757975021318420037633
  have s188981757975021318420037633 := preserved_shift (keep 188981757975021318420037633 (by decide) m188981757975021318420037633 (by decide))
  have e188981757975021318420037633_240517 := (by decide : 240517∣188981757975021318420037633+1).trans s188981757975021318420037633
  have m240517 := member h m188981757975021318420037633 OMA.LowClassPrimes.p240517 (by decide) e188981757975021318420037633_240517
  have s240517 := preserved_shift (keep 240517 (by decide) m240517 (by decide))
  have e240517_241 := (by decide : 241∣240517+1).trans s240517
  have m241 := member h m240517 OMA.FermatPathPrimes.p241 (by decide) e240517_241
  have s241 := preserved_shift (keep 241 (by decide) m241 (by decide))
  exact square h m241 OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11^2∣241+1).trans s241)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^16)=2^16) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path1 h level)
  have all : z∈(insert 3 ({113,3653777,825753601} : Finset ℕ)) ∩ (insert 11 ({241,240517,188981757975021318420037633} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({113,3653777,825753601} : Finset ℕ)) ∩ (insert 11 ({241,240517,188981757975021318420037633} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^16)=2^16) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^16)=2^16) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p11 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level16
#print axioms OMA.FermatPaths.LowClass.Level16.restriction
#print axioms OMA.FermatPaths.LowClass.Level16.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level16.even_repeat
