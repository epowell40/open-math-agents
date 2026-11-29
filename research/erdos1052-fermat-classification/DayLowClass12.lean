import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level12
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^12)=2^12) (keep : Preserves n {26017793}) :
    3^2∣n := by
  have e2_26017793 := seed (r:=26017793) level (by decide +kernel)
  have m26017793 := member h (two_member h) OMA.LowClassPrimes.p26017793 (by decide) e2_26017793
  have s26017793 := preserved_shift (keep 26017793 (by decide) m26017793 (by decide))
  exact square h m26017793 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣26017793+1).trans s26017793)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^12)=2^12) (keep : Preserves n {114689,63766529}) :
    5^2∣n := by
  have e2_114689 := seed (r:=114689) level (by decide +kernel)
  have m114689 := member h (two_member h) OMA.SparsePowerPrimes.p114689 (by decide) e2_114689
  have s114689 := preserved_shift (keep 114689 (by decide) m114689 (by decide))
  have e2_63766529 := seed (r:=63766529) level (by decide +kernel)
  have m63766529 := member h (two_member h) OMA.LowClassPrimes.p63766529 (by decide) e2_63766529
  have s63766529 := preserved_shift (keep 63766529 (by decide) m63766529 (by decide))
  exact collision h m114689 m63766529 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣114689+1).trans s114689) ((by decide : 5∣63766529+1).trans s63766529)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^12)=2^12) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({26017793} : Finset ℕ)) ∩ (insert 5 ({114689,63766529} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({26017793} : Finset ℕ)) ∩ (insert 5 ({114689,63766529} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^12)=2^12) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^12)=2^12) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level12
#print axioms OMA.FermatPaths.LowClass.Level12.restriction
#print axioms OMA.FermatPaths.LowClass.Level12.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level12.even_repeat
