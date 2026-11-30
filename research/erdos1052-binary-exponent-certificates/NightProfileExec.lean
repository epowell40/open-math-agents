import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Sqrt

/-! Short arithmetic witnesses for exclusion of repeated-prime profiles. -/
namespace OMA.ProfileCheck

def noSmallDivisor (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (p%(k+2)≠0) && noSmallDivisor p k

def primeTest (p : ℕ) := decide (2≤p) && noSmallDivisor p (p.sqrt-1)

theorem primeTest_sound {p : ℕ} (pass : primeTest p=true) : p.Prime := by
  obtain ⟨min,all⟩ := Bool.and_eq_true_iff.mp pass
  have two : 2≤p := of_decide_eq_true min
  have no {k} (checked : noSmallDivisor p k=true) :
      ∀d, 2≤d → d≤k+1 → ¬d∣p := by
    induction k with
    | zero => intro d h bound; omega
    | succ k ih =>
      obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp checked
      intro d low high
      by_cases eq : d=k+2
      · subst d
        exact fun dv => (of_decide_eq_true top) (Nat.mod_eq_zero_of_dvd dv)
      · exact ih rest d low (by omega)
  by_contra composite
  have root := Nat.le_sqrt.mpr (by simpa only [←sq] using Nat.minFac_sq_le_self (by omega : 0<p) composite)
  have lower := (Nat.minFac_prime (by omega : p≠1)).two_le
  exact no all p.minFac lower (by omega) (Nat.minFac_dvd p)

def conflict (c a b : ℕ) : List ℕ → Bool
  | [] => false
  | p::rest =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    (primeTest p && decide (p∣gb ∧ ¬p∣ga)) &&
      (decide (p=2 ∨ p∣c) || conflict (c*p) (ga*p) (gb*(p+1)) rest)

def factorsValid (c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (c=1)
  | (p,e)::rest =>
    let power := p^e
    let tail := c / power
    (primeTest p && decide (0<e ∧ 0<tail ∧ power*tail=c ∧ ¬p∣tail)) && factorsValid tail rest

def factorSum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::rest => (1+p^e)*factorSum rest

abbrev Witness := List (ℕ × ℕ) × List ℕ

def known (k : ℕ) := decide (k=1 ∨ k=4 ∨ k=9 ∨ k=64 ∨ k=163840000)

def certifies (k : ℕ) (w : Witness) : Bool :=
  let c := if k%2=0 then k else 2*k
  known k || (factorsValid c w.1 && conflict c (2*c) (factorSum w.1) w.2)

def chunk (b first : ℕ) : List Witness → Bool
  | [] => true
  | w::rest => certifies (first^2*b^3) w && chunk b (first+1) rest

def rowsCheck (firstB : ℕ) : List (List Witness) → Bool
  | [] => true
  | row::rest => chunk firstB 1 row && rowsCheck (firstB+1) rest

end OMA.ProfileCheck
