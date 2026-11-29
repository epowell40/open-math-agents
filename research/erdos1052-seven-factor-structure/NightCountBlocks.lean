import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Prime.Basic

/-! Upper bounds for counts of primes. Each excluded integer carries a checked
proper divisor; integers without a witness are counted in full. -/
namespace OMA.PrimeReceipts
def countFrom (a n : ℕ) := Nat.count (fun k => (a+k).Prime) n

def bound : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,a,tape =>
    let d := tape%1024
    (if a<2 ∨ (1<d ∧ d<a ∧ a%d=0) then 0 else 1) + bound n (a+1) (tape/1024)

theorem append (a n m : ℕ) : countFrom a (n+m)=countFrom a n+countFrom (a+n) m := by
  unfold countFrom
  rw [Nat.count_add]
  simp only [Nat.add_assoc]

theorem bound_sound (n a tape : ℕ) : countFrom a n ≤ bound n a tape := by
  induction n generalizing a tape with
  | zero => simp [countFrom,bound]
  | succ n ih =>
    rw [show n+1=1+n by omega,append]
    have one : countFrom a 1=(if a.Prime then 1 else 0) := by simp [countFrom,Nat.count_one]
    rw [one]
    simp only [show 1+n=n+1 by omega,bound]
    have later := ih (a+1) (tape/1024)
    apply Nat.add_le_add _ later
    split_ifs with hp small small
    · exfalso
      rcases small with h|⟨pos,less,mod⟩
      · exact (not_lt_of_ge hp.two_le) h
      · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero mod) with eq|eq <;> omega
    all_goals decide

theorem join {a n m u v : ℕ} (left : countFrom a n≤u) (right : countFrom (a+n) m≤v) :
    countFrom a (n+m)≤u+v := (append _ _ _).le.trans (Nat.add_le_add left right)

end OMA.PrimeReceipts
#print axioms OMA.PrimeReceipts.bound_sound
