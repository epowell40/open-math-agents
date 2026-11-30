import NightEffectiveSize

/-! A prime appearing next is small or divides the current partial numerator.
This is the connected-divisor argument in Tang and Yang (2016), Theorem 2. -/
namespace OMA.PerfectRecovery.Rank
open Finset

private theorem tail_weight (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (low : ∀i∈s, m ≤ f i + 1) :
    m*(∏i∈s,(f i+1)) ≤ m*(∏i∈s,f i)+s.card*(∏i∈s,(f i+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := ih (fun j hj => low j (mem_insert_of_mem hj))
    have hm := low i (mem_insert_self i s)
    simp only [prod_insert hi,card_insert_of_notMem hi]
    let U := ∏j∈s,(f j+1)
    let V := ∏j∈s,f j
    change m*U ≤ m*V+s.card*U at h
    change m*((f i+1)*U) ≤ m*(f i*V)+(s.card+1)*((f i+1)*U)
    calc
      _ = f i*(m*U)+m*U := by ring
      _ ≤ f i*(m*V+s.card*U)+(f i+1)*U := Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hm)
      _ ≤ _ := by nlinarith [Nat.zero_le (s.card*U)]

theorem next_prime {k A B : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (ne : s.Nonempty) (small : s.card≤k) (apos : 0<A)
    (pr : ∀p∈s, Nat.Prime p) (ep : ∀p∈s, 0<e p)
    (bal : A*(∏p∈s,(p^(e p)+1))=2*B*(∏p∈s,p^(e p))) :
    ∃ p∈s, p≤2*k ∨ p∣A := by
  classical
  by_contra! bad
  let f (p : ℕ) := p^(e p)
  let U := ∏p∈s,(f p+1)
  let V := ∏p∈s,f p
  have fp (p) (hp:p∈s) : 0<f p := Nat.pow_pos (pr p hp).pos
  have cop : Nat.Coprime A V := by
    dsimp [V,f]
    exact Nat.Coprime.prod_right fun p hp => (((pr p hp).coprime_iff_not_dvd.mpr (bad p hp).2).symm).pow_right _
  change A*U=2*B*V at bal
  have div : A∣2*B := cop.dvd_of_dvd_mul_right (bal ▸ Nat.dvd_mul_right A U)
  obtain ⟨c,hc⟩ := div
  have relation : U=c*V := by
    apply Nat.eq_of_mul_eq_mul_left apos
    rw [bal,hc,Nat.mul_assoc]
  have strict : V<U := Finset.prod_lt_prod fp (fun p _ => Nat.le_succ _) (ne.imp fun p hp => ⟨hp,Nat.lt_succ_self _⟩)
  have cp : 2≤c := by by_contra! h; interval_cases c <;> simp_all
  have two : 2*V≤U := relation ▸ Nat.mul_le_mul_right _ cp
  have lo (p) (hp:p∈s) : 2*k+1≤f p+1 := by
    have le : p≤f p := by dsimp [f]; exact Nat.le_self_pow (ep p hp).ne' p
    have h := (bad p hp).1
    omega
  have w := tail_weight s f (2*k+1) lo
  change (2*k+1)*U≤(2*k+1)*V+s.card*U at w
  have sk := Nat.mul_le_mul_right U small
  have both := Nat.mul_le_mul_left (k+1) two
  have pos : 0<V := prod_pos fp
  nlinarith

end OMA.PerfectRecovery.Rank
#print axioms OMA.PerfectRecovery.Rank.next_prime
