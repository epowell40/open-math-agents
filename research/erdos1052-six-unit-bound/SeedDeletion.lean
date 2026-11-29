import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! An exact seed-size consequence of a six-factor product gap. The algebra
retains the separate errors from the seed and the exponent of two. -/

namespace OMA.SevenSeedSize

/-- For b at least d(d+2), the deleted seed is already at most d. -/
theorem exact_size {d b q A B : ℕ} (hb : 0<b) (hp : 0<q) (wide : d*(d+2)≤b)
    (balance : (b+1)*(q+1)*A=b*q*B) (gap : (d+1)*A<d*B) : q≤d := by
  by_contra! bad
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show d+1≤q by omega)
  have db : d≤b := (Nat.le_mul_of_pos_right d (by omega : 0<d+2)).trans wide
  have error : d*(b+1)*(q+1)≤(d+1)*b*q := by
    rw [hr]
    nlinarith only [wide,Nat.mul_le_mul_right r db]
  have opposite : d*B≤(d+1)*A := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hb hp)
    calc
      (b*q)*(d*B) = d*((b+1)*(q+1)*A) := by rw [balance]; ring
      _ = (d*(b+1)*(q+1))*A := by ring
      _ ≤ ((d+1)*b*q)*A := Nat.mul_le_mul_right A error
      _ = (b*q)*((d+1)*A) := by ring
  exact (not_lt_of_ge opposite) gap

/-- Apply the exact deletion estimate to the original seven-factor balance.
Here the six-factor gap is an explicit hypothesis. -/
theorem prime_bound
    (six : ∀ P : Finset ℕ, (∀p∈P,p.Prime ∧ 3<p) →
      ({5,7,23,137,547} : Finset ℕ)⊆P →
      (∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
      2188*(∏p∈P,(p+1))<4374*∏p∈P,p →
      (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*∏p∈P,p)
    {P : Finset ℕ} {m q : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (large : 139 ≤ m)
    (mq : q∈P) (three : q%3=2) (outside : 547<q) (seed : q∣2^m + 1)
    (balance : (2^m + 1)*(1+3^7)*(∏p∈P,(p+1))=2^(m + 1)*3^7*∏p∈P,p) :
    q<2^69 := by
  have remain : ({5,7,23,137,547} : Finset ℕ)⊆P.erase q := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_,anchor hp⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have retained : 547∈P.erase q := remain (by decide)
  have div := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.deleted_divisibility mq (pr q mq).1.pos retained seed (by omega) balance
  have es := Finset.mul_prod_erase P (fun p : ℕ => p+1) mq
  have ep := Finset.mul_prod_erase P (fun p : ℕ => p) mq
  change (q+1)*(∏p∈P.erase q,(p+1))=_ at es
  change q*(∏p∈P.erase q,p)=_ at ep
  rw [← es,← ep,pow_succ] at balance
  let A := 2188*(∏p∈P.erase q,(p+1))
  let B := 4374*(∏p∈P.erase q,p)
  have deleted : (2^m + 1)*(q+1)*A=2^m*q*B := by
    dsimp only [A,B]
    calc
      _ = (2^m + 1)*(1+3^7)*((q+1)*(∏p∈P.erase q,(p+1))) := by ring
      _ = _ := balance.trans (by ring)
  have positive : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.below_ratio positive deleted
  have raw := six (P.erase q) (fun p hp => pr p (Finset.mem_of_mem_erase hp)) remain ⟨m + 1,div⟩ below
  have gap : (2^69+1)*A<2^69*B := by simpa only [A,B,Nat.mul_assoc] using raw
  have enough : (2:ℕ)^69*(2^69+2)≤2^m :=
    (by decide : (2:ℕ)^69*(2^69+2)≤2^139).trans (Nat.pow_le_pow_right (by decide) large)
  have bound := exact_size (by positivity) (pr q mq).1.pos enough deleted gap
  refine lt_of_le_of_ne bound ?_
  intro eq
  have composite : ¬Nat.Prime ((2:ℕ)^69) := by
    intro h
    have alternative := (Nat.dvd_prime h).mp (dvd_pow_self 2 (by decide : 69≠0))
    rcases alternative with absurd|absurd <;> norm_num at absurd
  exact composite (eq ▸ (pr q mq).1)

end OMA.SevenSeedSize
#print axioms OMA.SevenSeedSize.exact_size
#print axioms OMA.SevenSeedSize.prime_bound
