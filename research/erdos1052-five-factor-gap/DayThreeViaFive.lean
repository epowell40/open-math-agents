import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! Odd multiples of three in the seven-factor case. This uses the product balance
and forced primes in the six-factor reduction contributed by @nocluetoday. -/
namespace OMA.OddThreeViaFive
open scoped BigOperators

def FiveGap : Prop := ∀ P : Finset ℕ, (∀p∈P,p.Prime ∧ 3<p) →
  ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^5*∏p∈P.erase 547,p) →
  2188*(∏p∈P,(p+1))<4374*∏p∈P,p →
  (2^51+1)*2188*(∏p∈P,(p+1))<2^51*4374*∏p∈P,p

theorem three_ledger {P : Finset ℕ} {m : ℕ} (given : ∃ k, Odd k ∧ m = 3*k) (h547 : 547∈P)
    (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    (∏p∈P,(p+1))∣2^(m+1)*3^5*∏p∈P.erase 547,p := by
  have div : 9 ∣ 2^m+1 := by
    obtain ⟨k,odd,eq⟩ := given
    rw [eq,pow_mul]
    have d : (2:ℕ)^3+1 ∣ (2^3)^k+1 := by
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^3) 1
    exact dvd_trans (by decide : 9 ∣ (2:ℕ)^3+1) d
  obtain ⟨v,hv⟩ := div
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [←prod] at E
  refine ⟨4*v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=4923) (by decide)
  calc
    4923*(2^(m+1)*3^5*∏p∈P.erase 547,p) =
      2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = 4923*((∏p∈P,(p+1))*(4*v)) := by rw [hv]; ring

theorem exclude (gap : FiveGap) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7)
    (lo : 256 ≤ padicValNat 2 n) :
    ¬ ∃ k, Odd k ∧ padicValNat 2 n = 3*k := by
  intro given
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance perfect onlyThree exp
  generalize hv : padicValNat 2 n = m at given lo E
  obtain ⟨core,primes,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.support_points pr no3 (by omega) E
  have ledger := three_ledger given (core (by decide)) E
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
  have large : 51 ≤ m := by omega
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full (B:=2^51) (Nat.pow_le_pow_right (by decide) large) (by positivity) full
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.OddThreeViaFive
#print axioms OMA.OddThreeViaFive.exclude
