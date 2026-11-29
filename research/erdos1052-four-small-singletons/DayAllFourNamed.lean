import DayFourFinalOutcomes

/-! Reassemble the fourth named prime and its multiplicity into the all-level classification. -/
namespace OMA.FermatPaths.NamedDivisors
open OMA.GrahamVariable

theorem fourth_named {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 167772161)
    (rep : 167772161^2∣n) (four : 4∣padicValNat 2 n) :
    padicValNat 2 n%16777216=8388608 ∧ 2048∣n.factorization 167772161 := by
  have mpos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (two_member h))
  rw [Nat.factorization_def n Nat.prime_two] at mpos
  obtain ⟨t,b,odd,val⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=padicValNat 2 n) mpos.ne' 2 (by decide)
  have level : padicValNat 2 n%(2*2^t)=2^t := by
    rw [val,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have tl : 2≤t := by
    by_contra! low
    interval_cases t <;> norm_num at level <;> omega
  have prime := OMA.FermatPathPrimes.p167772161
  obtain ⟨pick,_⟩ := small_pairs_at_level h only prime (by decide) rep tl level
  have idx : t=23 := by
    rcases pick with a|impossible
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at a
      omega
    · omega
  subst t
  exact ⟨level,Power23.multiple2048 h level only⟩

end OMA.FermatPaths.NamedDivisors
#print axioms OMA.FermatPaths.NamedDivisors.fourth_named
