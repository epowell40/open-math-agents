import DayFourSmallSingletons

/-! Exact alternatives for any single repeated odd prime above three when four divides the two-adic exponent. -/
namespace OMA.GrahamVariable
open Finset OMA.FermatPaths OMA.FermatPaths.Classification
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private theorem not_five_at_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 5)
    (level : padicValNat 2 n%(2*2^3)=2^3) : False := by
  have m257 := fermat_member h level (by norm_num : Nat.Prime 257) (by decide) (by decide +kernel)
  have a := simple_at h only m257 (by decide : 2<257) (by decide)
  have m43 := member h m257 (by norm_num : Nat.Prime 43) (by decide) (by rw [a]; decide)
  have b := simple_at h only m43 (by decide : 2<43) (by decide)
  have m11 := member h m43 (by norm_num : Nat.Prime 11) (by decide) (by rw [b]; decide)
  have c := simple_at h only m11 (by decide : 2<11) (by decide)
  have eq := only 3 Nat.prime_three (by decide) (collision h m257 m11 (by decide) Nat.prime_three (by decide)
    (by rw [a]; decide) (by rw [c]; decide))
  exact (by decide : 3≠5) eq

private theorem not_five_at_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 5)
    (level : padicValNat 2 n%(2*2^4)=2^4) : False := by
  have m := fermat_member h level OMA.SparsePowerPrimes.p65537 (by decide) (Nat.dvd_refl 65537)
  have eq := simple_at h only m (by decide : 2<65537) (by decide)
  exact (by decide : 3≠5) (only 3 Nat.prime_three (by decide) (square h m Nat.prime_three (by decide) (by rw [eq]; decide)))

theorem singleton_alternatives {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (rep : z^2∣n) (four : 4∣padicValNat 2 n) :
    Even (n.factorization z) ∧
      (((padicValNat 2 n%8=4 ∧ z=17) ∨ (padicValNat 2 n%16=8 ∧ z=257) ∨
        (padicValNat 2 n%32=16 ∧ z=65537)) ∨
      (1048576∣padicValNat 2 n ∧ (z=5 ∨ z=167772161 ∨ 4485296422913≤z))) := by
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (two_member h))
  rw [Nat.factorization_def n Nat.prime_two] at pos
  obtain ⟨t,b,odd,val⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=padicValNat 2 n) pos.ne' 2 (by decide)
  have level : padicValNat 2 n%(2*2^t)=2^t := by
    rw [val,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have tl : 2≤t := by
    by_contra! low
    interval_cases t <;> norm_num at level <;> omega
  by_cases t2 : t=2
  · subst t
    obtain ⟨eq,even⟩ := level_two_all h only zg level
    exact ⟨even,Or.inl (Or.inl ⟨level,eq⟩)⟩
  have even := all_odd_multiplicities h only zp zg rep (by omega) level
  refine ⟨even,?_⟩
  by_cases t3 : t=3
  · subst t
    by_cases eq : z=5
    · subst z; exact (not_five_at_three h only level).elim
    have large : 5<z := by
      by_contra! low
      have four' : z=4 := by omega
      subst z; norm_num at zp
    have pick := (all_fermat_singletons h only zp large rep (by decide) level).2.2.2.2.2.1
    exact Or.inl (Or.inr (Or.inl ⟨level,(pick 257 (by norm_num) (by decide) (by decide +kernel)).symm⟩))
  by_cases t4 : t=4
  · subst t
    by_cases eq : z=5
    · subst z; exact (not_five_at_four h only level).elim
    have large : 5<z := by
      by_contra! low
      have four' : z=4 := by omega
      subst z; norm_num at zp
    have pick := (all_fermat_singletons h only zp large rep (by decide) level).2.2.2.2.2.1
    exact Or.inl (Or.inr (Or.inr ⟨level,(pick 65537 OMA.SparsePowerPrimes.p65537 (by decide) (Nat.dvd_refl 65537)).symm⟩))
  have high : 20≤t := by
    by_contra! low
    obtain ⟨p,q,pp,qp,pg,qg,ne,pd,qd⟩ := fifteen_consecutive h (by omega) (by omega) level
    exact ne ((only p pp pg pd).trans (only q qp qg qd).symm)
  have dv : 1048576∣padicValNat 2 n := by
    rw [val]
    exact (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
  refine Or.inr ⟨dv,?_⟩
  by_cases five : z=5
  · exact Or.inl five
  have large : 5<z := by
    by_contra! low
    have four' : z=4 := by omega
    subst z; norm_num at zp
  obtain ⟨pick,_⟩ := small_pairs_at_level h only zp large rep tl level
  rcases pick with pick|big
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at pick
    omega
  · exact Or.inr (Or.inr big)
end OMA.GrahamVariable
#print axioms OMA.GrahamVariable.singleton_alternatives
