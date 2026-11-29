import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level36

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^36)=2^36) (keep : Preserves n {23,2748779069441}) :
    3^2∣n := by
  have e2_2748779069441 := seed (r:=2748779069441) level (by decide +kernel)
  have m2748779069441 := member h (two_member h) OMA.FermatPathPrimes.p2748779069441 (by decide) e2_2748779069441
  have s2748779069441 := preserved_shift (keep 2748779069441 (by decide) m2748779069441 (by decide))
  have e2748779069441_23 := (by decide : 23∣2748779069441+1).trans s2748779069441
  have m23 := member h m2748779069441 OMA.FermatPathPrimes.p23 (by decide) e2748779069441_23
  have s23 := preserved_shift (keep 23 (by decide) m23 (by decide))
  exact collision h m2748779069441 m23 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣2748779069441+1).trans s2748779069441) ((by decide : 3∣23+1).trans s23)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^36)=2^36) (keep : Preserves n {857,373207,746413,1033434552359452673}) :
    11^2∣n := by
  have e2_1033434552359452673 := seed (r:=1033434552359452673) level (by decide +kernel)
  have m1033434552359452673 := member h (two_member h) OMA.FermatPathPrimes.p1033434552359452673 (by decide) e2_1033434552359452673
  have s1033434552359452673 := preserved_shift (keep 1033434552359452673 (by decide) m1033434552359452673 (by decide))
  have e1033434552359452673_857 := (by decide : 857∣1033434552359452673+1).trans s1033434552359452673
  have m857 := member h m1033434552359452673 OMA.FermatPathPrimes.p857 (by decide) e1033434552359452673_857
  have s857 := preserved_shift (keep 857 (by decide) m857 (by decide))
  have e1033434552359452673_746413 := (by decide : 746413∣1033434552359452673+1).trans s1033434552359452673
  have m746413 := member h m1033434552359452673 OMA.FermatPathPrimes.p746413 (by decide) e1033434552359452673_746413
  have s746413 := preserved_shift (keep 746413 (by decide) m746413 (by decide))
  have e746413_373207 := (by decide : 373207∣746413+1).trans s746413
  have m373207 := member h m746413 OMA.FermatPathPrimes.p373207 (by decide) e746413_373207
  have s373207 := preserved_shift (keep 373207 (by decide) m373207 (by decide))
  exact collision h m857 m373207 (by decide) OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11∣857+1).trans s857) ((by decide : 11∣373207+1).trans s373207)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^36)=2^36) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path1 h level)
  have all : z∈(insert 3 ({23,2748779069441} : Finset ℕ)) ∩ (insert 11 ({857,373207,746413,1033434552359452673} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({23,2748779069441} : Finset ℕ)) ∩ (insert 11 ({857,373207,746413,1033434552359452673} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^36)=2^36) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^36)=2^36) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p11 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level36
#print axioms OMA.FermatPaths.Level36.restriction
#print axioms OMA.FermatPaths.Level36.two_repeats
#print axioms OMA.FermatPaths.Level36.even_repeat
