import DayFermatCheck

/-! One modular computation can screen a whole block of candidate divisors.
Every candidate divides the product of its block. A common divisor smaller
than the first candidate rules out the entire block. -/
namespace OMA.FermatBudgetScreen

def blockProduct (s : ℕ) : ℕ → ℕ → ℕ
  | 0,q => q
  | h+1,q => blockProduct s h q * blockProduct s h (q+s*2^h)

theorem divides_block {i h q s : ℕ} (inside : i<2^h) : q+s*i ∣ blockProduct s h q := by
  induction h generalizing i q with
  | zero =>
    have zero : i=0 := by simpa using inside
    simp [zero,blockProduct]
  | succ h ih =>
    change _ ∣ blockProduct s h q * blockProduct s h (q+s*2^h)
    by_cases left : i<2^h
    · exact dvd_mul_of_dvd_left (ih left) _
    · have split : i=2^h+(i-2^h) := by omega
      have ix : i-2^h<2^h := by rw [pow_succ] at inside; omega
      have eq : q+s*i=(q+s*2^h)+s*(i-2^h) := by
        conv_lhs => rw [split]
        ring
      rw [eq]
      exact dvd_mul_of_dvd_right (ih ix) _

def batchCell (t q s h : ℕ) : Bool :=
  let m := blockProduct s h q
  decide (Nat.gcd m (tower m t+1)<q)

theorem batch_sound {t q s h : ℕ} (pass : batchCell t q s h=true) : Clear t q s (2^h) := by
  intro i inside _ dv
  let m := blockProduct s h q
  let n := q+s*i
  have factor : n∣m := divides_block inside
  have eq : tower m t ≡ 2^(2^t) [MOD n] := by
    rw [tower_eq]
    exact (Nat.mod_modEq _ _).of_dvd factor
  have divisor : n∣tower m t+1 := Nat.modEq_zero_iff_dvd.mp
    ((eq.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have both := Nat.dvd_gcd factor divisor
  have value := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)) both
  have check : Nat.gcd m (tower m t+1)<q := of_decide_eq_true pass
  dsimp [n] at value
  omega

def blocks (t s h : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,q => (batchCell t q s h || scan t s (2^h) q) && blocks t s h n (q+s*2^h)

theorem blocks_sound {t q s h n : ℕ} (pass : blocks t s h n q=true) : Clear t q s (2^h*n) := by
  induction n generalizing q with
  | zero => intro i hi; simp at hi
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pass
    have head : Clear t q s (2^h) := (Bool.or_eq_true_iff.mp a).elim batch_sound scan_sound
    have tail := ih b
    rw [Nat.mul_succ,Nat.add_comm]
    exact combine head tail

end OMA.FermatBudgetScreen
#print axioms OMA.FermatBudgetScreen.batch_sound
#print axioms OMA.FermatBudgetScreen.blocks_sound
