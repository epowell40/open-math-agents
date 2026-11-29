import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level38

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^38)=2^38) (keep : Preserves n {5,2917004348489729}) :
    3^2∣n := by
  have e2_2917004348489729 := seed (r:=2917004348489729) level (by decide +kernel)
  have m2917004348489729 := member h (two_member h) OMA.FermatPathPrimes.p2917004348489729 (by decide) e2_2917004348489729
  have s2917004348489729 := preserved_shift (keep 2917004348489729 (by decide) m2917004348489729 (by decide))
  have e2917004348489729_5 := (by decide : 5∣2917004348489729+1).trans s2917004348489729
  have m5 := member h m2917004348489729 OMA.FermatPathPrimes.p5 (by decide) e2917004348489729_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m2917004348489729 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣2917004348489729+1).trans s2917004348489729) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^38)=2^38) (keep : Preserves n {13,10243,6597069766657}) :
    7^2∣n := by
  have e2_6597069766657 := seed (r:=6597069766657) level (by decide +kernel)
  have m6597069766657 := member h (two_member h) OMA.FermatPathPrimes.p6597069766657 (by decide) e2_6597069766657
  have s6597069766657 := preserved_shift (keep 6597069766657 (by decide) m6597069766657 (by decide))
  have e6597069766657_10243 := (by decide : 10243∣6597069766657+1).trans s6597069766657
  have m10243 := member h m6597069766657 OMA.FermatPathPrimes.p10243 (by decide) e6597069766657_10243
  have s10243 := preserved_shift (keep 10243 (by decide) m10243 (by decide))
  have e10243_13 := (by decide : 13∣10243+1).trans s10243
  have m13 := member h m10243 OMA.FermatPathPrimes.p13 (by decide) e10243_13
  have s13 := preserved_shift (keep 13 (by decide) m13 (by decide))
  exact collision h m6597069766657 m13 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣6597069766657+1).trans s6597069766657) ((by decide : 7∣13+1).trans s13)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^38)=2^38) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,2917004348489729} : Finset ℕ)) ∩ (insert 7 ({13,10243,6597069766657} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,2917004348489729} : Finset ℕ)) ∩ (insert 7 ({13,10243,6597069766657} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^38)=2^38) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^38)=2^38) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level38
#print axioms OMA.FermatPaths.Level38.restriction
#print axioms OMA.FermatPaths.Level38.two_repeats
#print axioms OMA.FermatPaths.Level38.even_repeat
