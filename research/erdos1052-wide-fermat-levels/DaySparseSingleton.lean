import DayRepeatMinimum
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Combine the divisor paths with the sparse exceptional-prime bound of
@adammcarter, based on Graham's theorem. -/
namespace OMA.FermatPaths
open Finset

theorem sparse_single {n z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (prime : z.Prime) (large : 2100≤z) (high : 9<padicValNat 2 n) :
    z∣2^(padicValNat 2 n)+1 ∧ z%3=2 := by
  by_contra missing
  have admit : ∀w∈({z} : Finset ℕ),w.Prime ∧ 128≤w ∧ ({z}:Finset ℕ).card+3≤w := by
    intro w h
    rw [Finset.mem_singleton] at h
    subst w
    exact ⟨prime,by omega,by simp; omega⟩
  have mass : ∏w∈({z} : Finset ℕ), (((w : ℚ)+1)/((w:ℚ)-2-(({z}:Finset ℕ).card:ℚ))) ≤ 2101/2097 := by
    simp only [Finset.card_singleton,Nat.cast_one,Finset.prod_singleton]
    have hz : (2100:ℚ)≤z := by exact_mod_cast large
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith
  have simple (p : ℕ) (mem : p∈n.primeFactors) (ne2 : p≠2) (out : p∉({z}:Finset ℕ)) :
      n.factorization p=1 := by
    have pr := Nat.prime_of_mem_primeFactors mem
    have gt := pr.two_le
    have lo := pr.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤n.factorization p := fun hd => out (Finset.mem_singleton.mpr
      (only p pr (by omega) ((pr.pow_dvd_iff_le_factorization perfect.2.ne').mpr hd)))
    omega
  have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_adic_le_nine_of_sparse_nonsimple
    perfect admit mass simple (by
      intro _ endpoint _
      obtain ⟨w,mem,dv,res⟩ := endpoint
      rw [Finset.mem_singleton] at mem
      subst w
      exact False.elim (missing ⟨dv,res⟩))
  omega

theorem prime_mod_four {p m : ℕ} (prime : p.Prime) (even : Even m) (factor : p∣2^m+1) :
    p%4≠3 := by
  letI : Fact p.Prime := ⟨prime⟩
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp
  obtain ⟨k,hk⟩ := even
  have zero : (((2^m+1:ℕ):ZMod p))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr factor
  push_cast at zero
  refine ⟨(2:ZMod p)^k,?_⟩
  rw [hk,pow_add] at zero
  linear_combination -zero

def listed : Finset ℕ := {21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48}

theorem selected_sparse {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (index : t∈listed)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : z%3=2 ∧ z%4≠3 := by
  have bound := repeat_lower h index level only
  have repeated : ∃p : ℕ,p.Prime ∧ 2<p ∧ p^2∣n := by
    by_contra! empty
    have none : Only n 0 := fun p prime gt dv => False.elim (empty p prime gt dv)
    have zero := repeat_lower h index level none
    omega
  obtain ⟨p,prime,gt,sq⟩ := repeated
  have equal := only p prime gt sq
  subst p
  have low : 10≤t := by
    simp only [listed,Finset.mem_insert,Finset.mem_singleton] at index
    omega
  have power := Nat.pow_le_pow_right (n:=2) (by decide) low
  have le := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at le
  have res := sparse_single h only prime (by omega) (by omega)
  have twopow : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have even : Even (padicValNat 2 n) := by
    apply even_iff_two_dvd.mpr
    have d := Nat.mod_add_div (padicValNat 2 n) (2*2^t)
    rw [level] at d
    rw [←d]
    exact dvd_add twopow (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
  exact ⟨res.2,prime_mod_four prime even res.1⟩

end OMA.FermatPaths
#print axioms OMA.FermatPaths.sparse_single
#print axioms OMA.FermatPaths.prime_mod_four
#print axioms OMA.FermatPaths.selected_sparse
