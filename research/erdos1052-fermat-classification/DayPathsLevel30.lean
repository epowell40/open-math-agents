import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level30

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^30)=2^30) (keep : Preserves n {53,640126220763137}) :
    3^2∣n := by
  have e2_640126220763137 := seed (r:=640126220763137) level (by decide +kernel)
  have m640126220763137 := member h (two_member h) OMA.FermatPathPrimes.p640126220763137 (by decide) e2_640126220763137
  have s640126220763137 := preserved_shift (keep 640126220763137 (by decide) m640126220763137 (by decide))
  have e640126220763137_53 := (by decide : 53∣640126220763137+1).trans s640126220763137
  have m53 := member h m640126220763137 OMA.FermatPathPrimes.p53 (by decide) e640126220763137_53
  have s53 := preserved_shift (keep 53 (by decide) m53 (by decide))
  exact collision h m640126220763137 m53 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣640126220763137+1).trans s640126220763137) ((by decide : 3∣53+1).trans s53)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^30)=2^30) (keep : Preserves n {1032318107,1095981164658689}) :
    23^2∣n := by
  have e2_1095981164658689 := seed (r:=1095981164658689) level (by decide +kernel)
  have m1095981164658689 := member h (two_member h) OMA.FermatPathPrimes.p1095981164658689 (by decide) e2_1095981164658689
  have s1095981164658689 := preserved_shift (keep 1095981164658689 (by decide) m1095981164658689 (by decide))
  have e1095981164658689_1032318107 := (by decide : 1032318107∣1095981164658689+1).trans s1095981164658689
  have m1032318107 := member h m1095981164658689 OMA.FermatPathPrimes.p1032318107 (by decide) e1095981164658689_1032318107
  have s1032318107 := preserved_shift (keep 1032318107 (by decide) m1032318107 (by decide))
  exact square h m1032318107 OMA.FermatPathPrimes.p23 (by decide) ((by decide : 23^2∣1032318107+1).trans s1032318107)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^30)=2^30) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p23 (by decide) (path1 h level)
  have all : z∈(insert 3 ({53,640126220763137} : Finset ℕ)) ∩ (insert 23 ({1032318107,1095981164658689} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({53,640126220763137} : Finset ℕ)) ∩ (insert 23 ({1032318107,1095981164658689} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^30)=2^30) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^30)=2^30) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p23 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level30
#print axioms OMA.FermatPaths.Level30.restriction
#print axioms OMA.FermatPaths.Level30.two_repeats
#print axioms OMA.FermatPaths.Level30.even_repeat
