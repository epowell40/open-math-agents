import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level15
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^15)=2^15) (keep : Preserves n {2327042503868417}) :
    3^2∣n := by
  have e2_2327042503868417 := seed (r:=2327042503868417) level (by decide +kernel)
  have m2327042503868417 := member h (two_member h) OMA.LowClassPrimes.p2327042503868417 (by decide) e2_2327042503868417
  have s2327042503868417 := preserved_shift (keep 2327042503868417 (by decide) m2327042503868417 (by decide))
  exact square h m2327042503868417 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣2327042503868417+1).trans s2327042503868417)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^15)=2^15) (keep : Preserves n {1020379,1214251009}) :
    5^2∣n := by
  have e2_1214251009 := seed (r:=1214251009) level (by decide +kernel)
  have m1214251009 := member h (two_member h) OMA.LowClassPrimes.p1214251009 (by decide) e2_1214251009
  have s1214251009 := preserved_shift (keep 1214251009 (by decide) m1214251009 (by decide))
  have e1214251009_1020379 := (by decide : 1020379∣1214251009+1).trans s1214251009
  have m1020379 := member h m1214251009 OMA.LowClassPrimes.p1020379 (by decide) e1214251009_1020379
  have s1020379 := preserved_shift (keep 1020379 (by decide) m1020379 (by decide))
  exact collision h m1214251009 m1020379 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣1214251009+1).trans s1214251009) ((by decide : 5∣1020379+1).trans s1020379)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^15)=2^15) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({2327042503868417} : Finset ℕ)) ∩ (insert 5 ({1020379,1214251009} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({2327042503868417} : Finset ℕ)) ∩ (insert 5 ({1020379,1214251009} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^15)=2^15) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^15)=2^15) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level15
#print axioms OMA.FermatPaths.LowClass.Level15.restriction
#print axioms OMA.FermatPaths.LowClass.Level15.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level15.even_repeat
