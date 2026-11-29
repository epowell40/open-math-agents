import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level13
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^13)=2^13) (keep : Preserves n {2663848877152141313}) :
    3^2∣n := by
  have e2_2663848877152141313 := seed (r:=2663848877152141313) level (by decide +kernel)
  have m2663848877152141313 := member h (two_member h) OMA.LowClassPrimes.p2663848877152141313 (by decide) e2_2663848877152141313
  have s2663848877152141313 := preserved_shift (keep 2663848877152141313 (by decide) m2663848877152141313 (by decide))
  exact square h m2663848877152141313 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣2663848877152141313+1).trans s2663848877152141313)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^13)=2^13) (keep : Preserves n {319546020820551643220672513}) :
    7^2∣n := by
  have e2_319546020820551643220672513 := seed (r:=319546020820551643220672513) level (by decide +kernel)
  have m319546020820551643220672513 := member h (two_member h) OMA.LowClassPrimes.p319546020820551643220672513 (by decide) e2_319546020820551643220672513
  have s319546020820551643220672513 := preserved_shift (keep 319546020820551643220672513 (by decide) m319546020820551643220672513 (by decide))
  exact square h m319546020820551643220672513 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣319546020820551643220672513+1).trans s319546020820551643220672513)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^13)=2^13) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({2663848877152141313} : Finset ℕ)) ∩ (insert 7 ({319546020820551643220672513} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({2663848877152141313} : Finset ℕ)) ∩ (insert 7 ({319546020820551643220672513} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^13)=2^13) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^13)=2^13) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level13
#print axioms OMA.FermatPaths.LowClass.Level13.restriction
#print axioms OMA.FermatPaths.LowClass.Level13.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level13.even_repeat
