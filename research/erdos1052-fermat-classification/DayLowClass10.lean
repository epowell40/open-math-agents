import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level10
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^10)=2^10) (keep : Preserves n {45592577}) :
    3^2∣n := by
  have e2_45592577 := seed (r:=45592577) level (by decide +kernel)
  have m45592577 := member h (two_member h) OMA.LowClassPrimes.p45592577 (by decide) e2_45592577
  have s45592577 := preserved_shift (keep 45592577 (by decide) m45592577 (by decide))
  exact square h m45592577 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣45592577+1).trans s45592577)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^10)=2^10) (keep : Preserves n {2887,4659775785220018543264560743076778192897}) :
    19^2∣n := by
  have e2_4659775785220018543264560743076778192897 := seed (r:=4659775785220018543264560743076778192897) level (by decide +kernel)
  have m4659775785220018543264560743076778192897 := member h (two_member h) OMA.LowClassPrimes.p4659775785220018543264560743076778192897 (by decide) e2_4659775785220018543264560743076778192897
  have s4659775785220018543264560743076778192897 := preserved_shift (keep 4659775785220018543264560743076778192897 (by decide) m4659775785220018543264560743076778192897 (by decide))
  have e4659775785220018543264560743076778192897_2887 := (by decide : 2887∣4659775785220018543264560743076778192897+1).trans s4659775785220018543264560743076778192897
  have m2887 := member h m4659775785220018543264560743076778192897 OMA.FermatPathPrimes.p2887 (by decide) e4659775785220018543264560743076778192897_2887
  have s2887 := preserved_shift (keep 2887 (by decide) m2887 (by decide))
  exact square h m2887 OMA.FermatPathPrimes.p19 (by decide) ((by decide : 19^2∣2887+1).trans s2887)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^10)=2^10) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p19 (by decide) (path1 h level)
  have all : z∈(insert 3 ({45592577} : Finset ℕ)) ∩ (insert 19 ({2887,4659775785220018543264560743076778192897} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({45592577} : Finset ℕ)) ∩ (insert 19 ({2887,4659775785220018543264560743076778192897} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^10)=2^10) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^10)=2^10) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p19 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level10
#print axioms OMA.FermatPaths.LowClass.Level10.restriction
#print axioms OMA.FermatPaths.LowClass.Level10.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level10.even_repeat
