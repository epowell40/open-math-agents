import ExtendedSevenBases

namespace OMA.OddViaSix
open scoped BigOperators

/-- For odd m the factor 2^m+1 supplies a 3. Cancel it along with 547. -/
theorem odd_ledger {P : Finset ℕ} {m : ℕ} (odd : Odd m) (h547 : 547∈P)
    (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    (∏p∈P,(p+1))∣2^(m+1)*3^6*∏p∈P.erase 547,p := by
  have div : 3∣2^m+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2:ℕ) 1
  obtain ⟨v,hv⟩ := div
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [←prod] at E
  refine ⟨4*v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=1641) (by decide)
  calc
    1641*(2^(m+1)*3^6*∏p∈P.erase 547,p) =
      2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = 1641*((∏p∈P,(p+1))*(4*v)) := by rw [hv]; ring

/-- The six-factor gap from the earlier reduction excludes every odd exponent
in the original seven-factor problem. The finite part is included above. -/
theorem no_odd (gap : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H1) {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7) :
    ¬Odd (padicValNat 2 n) := by
  intro odd
  have lo := OMA.SmallSevenExponents.unitary_exponent perfect onlyThree exp
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance perfect onlyThree exp
  generalize hv : padicValNat 2 n = m at odd lo E
  obtain ⟨core,primes,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.support_points pr no3 (by omega) E
  have ledger := odd_ledger odd (core (by decide)) E
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := gap P primes core ⟨m+1,ledger⟩ below
  have large : 256 ≤ m := by omega
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full (B:=2^256) (Nat.pow_le_pow_right (by decide) large) (by positivity) full
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.OddViaSix
#print axioms OMA.OddViaSix.no_odd
