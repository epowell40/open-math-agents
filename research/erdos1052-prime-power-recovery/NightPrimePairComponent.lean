import NightPrimePairChains
import Mathlib.Data.Set.Card

/-! A component under two-prime steps has at most four members, allowing steps in either direction. -/
namespace OMA.PrimePairSteps

private def level (e : ℕ) := (e+1)/2

private def fill (r e : ℕ) :=
  if e%2=1 then r*((1+r^(2*level e))/(r-1)) else 1

private def value (m : ℕ) := m*fill 2 (m.factorization 2)*fill 3 (m.factorization 3)

private def signature (m : ℕ) :=
  (level (m.factorization 2),level (m.factorization 3),value m)

private theorem same_signature {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) : signature (r*q*m)=signature m := by
  let e := m.factorization r
  obtain ⟨k,hk⟩ := exponent_odd h hr hq s
  change e=2*k+1 at hk
  have l : level (e+1)=level e := by unfold level; omega
  have double : 2*level e=e+1 := by unfold level; omega
  have old : e%2=1 := by omega
  have newp : (e+1)%2≠1 := by omega
  have growth : fill r e = r*q := by
    rw [fill,if_pos old,double,←s.2.2]
    have rp : 0 < r-1 := by have := hr.two_le; omega
    rw [Nat.mul_div_cancel_left _ rp]
  have used : fill r (e+1)=1 := by rw [fill,if_neg newp]
  change level (m.factorization r+1)=level (m.factorization r) at l
  change fill r (m.factorization r)=r*q at growth
  change fill r (m.factorization r+1)=1 at used
  have large := large_fresh h hr hq s
  have no2 : q≠2 := by omega
  have no3 : q≠3 := by omega
  have fac (p) : (r*q*m).factorization p =
      (if r=p then 1 else 0)+(if q=p then 1 else 0)+m.factorization p := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero hr.ne_zero hq.ne_zero) h.2.ne',
      Nat.factorization_mul hr.ne_zero hq.ne_zero,hr.factorization,hq.factorization]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
  rcases old_prime_two_or_three hr s with rfl|rfl <;>
    simp only [signature,value,fac] <;>
    simp [no2,no3,Nat.add_comm 1,l,used,growth,mul_assoc,mul_left_comm,mul_comm]

/-- An upward edge always has two prime multipliers and both endpoints are perfect. -/
def edge (m n : ℕ) : Prop := Erdos1052.IsUnitaryPerfect m ∧ Erdos1052.IsUnitaryPerfect n ∧
  ∃r q : ℕ, r.Prime ∧ q.Prime ∧ n=r*q*m

private theorem edge_sig {m n : ℕ} (e : edge m n) : signature m=signature n := by
  obtain ⟨h,h',r,q,hr,hq,rfl⟩ := e
  rcases (pair_iff h hr hq).mp h' with forward|backward
  · exact (same_signature h hr hq forward).symm
  · rw [mul_comm r q]; exact (same_signature h hq hr backward).symm

/-- A finite walk can follow any of its edges in either direction. -/
inductive Connected (m : ℕ) : ℕ → Prop
  | start : Connected m m
  | step {a b} (prev : Connected m a) (move : edge a b ∨ edge b a) : Connected m b

private theorem same {m n : ℕ} (c : Connected m n) : signature m=signature n := by
  induction c with
  | start => rfl
  | step _ move ih =>
    rcases move with f|b
    · exact ih.trans (edge_sig f)
    · exact ih.trans (edge_sig b).symm

private theorem fill_pos {r e : ℕ} (small : r=2 ∨ r=3) : 0 < fill r e := by
  unfold fill
  split
  · apply Nat.mul_pos (by rcases small with rfl|rfl <;> decide)
    apply Nat.div_pos
    · have hp : 0 < r^(2*level e) := Nat.pow_pos (by rcases small with rfl|rfl <;> decide)
      rcases small with rfl|rfl <;> omega
    · rcases small with rfl|rfl <;> decide
  · decide

private def slots (m : ℕ) : Fin 2 × Fin 2 :=
  (⟨m.factorization 2%2,Nat.mod_lt _ (by decide)⟩,⟨m.factorization 3%2,Nat.mod_lt _ (by decide)⟩)

private theorem injective_slots (m : ℕ) : Set.InjOn slots {n | Connected m n} := by
  intro a ca b cb pair
  have keys := (same ca).symm.trans (same cb)
  simp only [signature,Prod.mk.injEq] at keys
  obtain ⟨l2,l3,total⟩ := keys
  have two := congrArg (fun u : Fin 2 × Fin 2 => u.1.val) pair
  have three := congrArg (fun u : Fin 2 × Fin 2 => u.2.val) pair
  change a.factorization 2%2=b.factorization 2%2 at two
  change a.factorization 3%2=b.factorization 3%2 at three
  unfold level at l2 l3
  have e2 : a.factorization 2=b.factorization 2 := by omega
  have e3 : a.factorization 3=b.factorization 3 := by omega
  unfold value at total
  rw [e2,e3] at total
  exact (Nat.mul_left_inj (fill_pos (Or.inl rfl)).ne').mp
    ((Nat.mul_left_inj (fill_pos (Or.inr rfl)).ne').mp total)

theorem at_most_four (m : ℕ) : {n | Connected m n}.Finite ∧ {n | Connected m n}.ncard ≤ 4 := by
  apply Set.encard_le_coe_iff_finite_ncard_le.mp
  have bound := Set.encard_le_encard_of_injOn
    (t:=Set.univ) (fun _ _ => Set.mem_univ _) (injective_slots m)
  simpa using bound

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.at_most_four
