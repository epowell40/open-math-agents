import DayFermatPaths
import DayHigherPrimeBatch02
import DayUnknownFermatPrime

namespace OMA.FermatPaths.Higher.Level66
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^66)=2^66) (keep : Preserves n {597714242805701377,4457323664018586376077313}) :
    7^2∣n := by
  have e2_4457323664018586376077313 := seed (r:=4457323664018586376077313) level (by decide +kernel)
  have m4457323664018586376077313 := member h (two_member h) OMA.HigherPrimes.p4457323664018586376077313 (by decide) e2_4457323664018586376077313
  have s4457323664018586376077313 := preserved_shift (keep 4457323664018586376077313 (by decide) m4457323664018586376077313 (by decide))
  have e4457323664018586376077313_597714242805701377 := (by decide : 597714242805701377∣4457323664018586376077313+1).trans s4457323664018586376077313
  have m597714242805701377 := member h m4457323664018586376077313 OMA.HigherPrimes.p597714242805701377 (by decide) e4457323664018586376077313_597714242805701377
  have s597714242805701377 := preserved_shift (keep 597714242805701377 (by decide) m597714242805701377 (by decide))
  exact collision h m4457323664018586376077313 m597714242805701377 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣4457323664018586376077313+1).trans s4457323664018586376077313) ((by decide : 7∣597714242805701377+1).trans s597714242805701377)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^66)=2^66) (keep : Preserves n {11,6053,532663,4457323664018586376077313}) :
    3^2∣n := by
  have e2_4457323664018586376077313 := seed (r:=4457323664018586376077313) level (by decide +kernel)
  have m4457323664018586376077313 := member h (two_member h) OMA.HigherPrimes.p4457323664018586376077313 (by decide) e2_4457323664018586376077313
  have s4457323664018586376077313 := preserved_shift (keep 4457323664018586376077313 (by decide) m4457323664018586376077313 (by decide))
  have e4457323664018586376077313_532663 := (by decide : 532663∣4457323664018586376077313+1).trans s4457323664018586376077313
  have m532663 := member h m4457323664018586376077313 OMA.HigherPrimes.p532663 (by decide) e4457323664018586376077313_532663
  have s532663 := preserved_shift (keep 532663 (by decide) m532663 (by decide))
  have e532663_11 := (by decide : 11∣532663+1).trans s532663
  have m11 := member h m532663 OMA.FermatPathPrimes.p11 (by decide) e532663_11
  have s11 := preserved_shift (keep 11 (by decide) m11 (by decide))
  have e532663_6053 := (by decide : 6053∣532663+1).trans s532663
  have m6053 := member h m532663 OMA.HigherPrimes.p6053 (by decide) e532663_6053
  have s6053 := preserved_shift (keep 6053 (by decide) m6053 (by decide))
  exact collision h m11 m6053 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣11+1).trans s11) ((by decide : 3∣6053+1).trans s6053)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^66)=2^66) (only : Only n z) :
    z∈({4457323664018586376077313} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 7 ({597714242805701377,4457323664018586376077313} : Finset ℕ)) ∩ (insert 3 ({11,6053,532663,4457323664018586376077313} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 7 ({597714242805701377,4457323664018586376077313} : Finset ℕ)) ∩ (insert 3 ({11,6053,532663,4457323664018586376077313} : Finset ℕ))=({4457323664018586376077313} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^66)=2^66) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^66)=2^66) :
    ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  apply two_of_no_single
  intro z only
  have C := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at C
  subst z
  exact (by decide : 4457323664018586376077313%3≠2) ((singleton_fermat_factor h only OMA.HigherPrimes.p4457323664018586376077313 (by decide) (by decide : 4≤66) level).2)

end OMA.FermatPaths.Higher.Level66
#print axioms OMA.FermatPaths.Higher.Level66.restriction
#print axioms OMA.FermatPaths.Higher.Level66.even_repeat
#print axioms OMA.FermatPaths.Higher.Level66.two_repeats
