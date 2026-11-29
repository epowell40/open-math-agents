import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level52

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^52)=2^52) (keep : Preserves n {1475547810493913550438096961537}) :
    7^2∣n := by
  have e2_1475547810493913550438096961537 := seed (r:=1475547810493913550438096961537) level (by decide +kernel)
  have m1475547810493913550438096961537 := member h (two_member h) OMA.WidePathPrimes.p1475547810493913550438096961537 (by decide) e2_1475547810493913550438096961537
  have s1475547810493913550438096961537 := preserved_shift (keep 1475547810493913550438096961537 (by decide) m1475547810493913550438096961537 (by decide))
  exact square h m1475547810493913550438096961537 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣1475547810493913550438096961537+1).trans s1475547810493913550438096961537)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^52)=2^52) (keep : Preserves n {5,29,389591181597081096683521}) :
    3^2∣n := by
  have e2_389591181597081096683521 := seed (r:=389591181597081096683521) level (by decide +kernel)
  have m389591181597081096683521 := member h (two_member h) OMA.WidePathPrimes.p389591181597081096683521 (by decide) e2_389591181597081096683521
  have s389591181597081096683521 := preserved_shift (keep 389591181597081096683521 (by decide) m389591181597081096683521 (by decide))
  have e389591181597081096683521_29 := (by decide : 29∣389591181597081096683521+1).trans s389591181597081096683521
  have m29 := member h m389591181597081096683521 OMA.FermatPathPrimes.p29 (by decide) e389591181597081096683521_29
  have s29 := preserved_shift (keep 29 (by decide) m29 (by decide))
  have e29_5 := (by decide : 5∣29+1).trans s29
  have m5 := member h m29 OMA.FermatPathPrimes.p5 (by decide) e29_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m29 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣29+1).trans s29) ((by decide : 3∣5+1).trans s5)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^52)=2^52) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 7 ({1475547810493913550438096961537} : Finset ℕ)) ∩ (insert 3 ({5,29,389591181597081096683521} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 7 ({1475547810493913550438096961537} : Finset ℕ)) ∩ (insert 3 ({5,29,389591181597081096683521} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^52)=2^52) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^52)=2^52) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level52
#print axioms OMA.FermatPaths.Level52.restriction
#print axioms OMA.FermatPaths.Level52.two_repeats
#print axioms OMA.FermatPaths.Level52.even_repeat
