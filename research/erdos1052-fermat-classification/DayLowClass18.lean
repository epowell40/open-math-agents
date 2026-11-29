import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level18
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^18)=2^18) (keep : Preserves n {13631489}) :
    3^2∣n := by
  have e2_13631489 := seed (r:=13631489) level (by decide +kernel)
  have m13631489 := member h (two_member h) OMA.SparsePowerPrimes.p13631489 (by decide) e2_13631489
  have s13631489 := preserved_shift (keep 13631489 (by decide) m13631489 (by decide))
  exact square h m13631489 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣13631489+1).trans s13631489)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^18)=2^18) (keep : Preserves n {19011749,81274690703860512587777}) :
    5^2∣n := by
  have e2_81274690703860512587777 := seed (r:=81274690703860512587777) level (by decide +kernel)
  have m81274690703860512587777 := member h (two_member h) OMA.LowClassPrimes.p81274690703860512587777 (by decide) e2_81274690703860512587777
  have s81274690703860512587777 := preserved_shift (keep 81274690703860512587777 (by decide) m81274690703860512587777 (by decide))
  have e81274690703860512587777_19011749 := (by decide : 19011749∣81274690703860512587777+1).trans s81274690703860512587777
  have m19011749 := member h m81274690703860512587777 OMA.LowClassPrimes.p19011749 (by decide) e81274690703860512587777_19011749
  have s19011749 := preserved_shift (keep 19011749 (by decide) m19011749 (by decide))
  exact square h m19011749 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣19011749+1).trans s19011749)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^18)=2^18) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({13631489} : Finset ℕ)) ∩ (insert 5 ({19011749,81274690703860512587777} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({13631489} : Finset ℕ)) ∩ (insert 5 ({19011749,81274690703860512587777} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^18)=2^18) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^18)=2^18) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level18
#print axioms OMA.FermatPaths.LowClass.Level18.restriction
#print axioms OMA.FermatPaths.LowClass.Level18.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level18.even_repeat
