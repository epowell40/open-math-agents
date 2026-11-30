import NightProfileExec
import FamilyPrimeList

/-! Finite windows of arithmetic checks for any of the seven scales. A small
shared list of primes is validated once when the windows are interpreted. -/
namespace OMA.FamilyProfiles
open OMA.ProfileCheck

def trialPrime (p : ℕ) := listedPrime p || primeTest p
def trail (c a b : ℕ) : List ℕ → Bool
  | [] => false
  | p::rest =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    (trialPrime p && decide (p∣gb ∧ ¬p∣ga)) &&
      (decide (p=2 ∨ p∣c) || trail (c*p) (ga*p) (gb*(p+1)) rest)
def accepts (k : ℕ) (w : Witness) : Bool :=
  let c := if k%2=0 then k else 2*k
  known k || (factorsValid c w.1 && trail c (2*c) (factorSum w.1) w.2)
def chunk (s b first : ℕ) : List Witness → Bool
  | [] => true
  | w::rest => accepts (s*(first^2*b^3)) w && chunk s b (first+1) rest
def available (s b a : ℕ) := ∃ w, accepts (s*(a^2*b^3)) w=true
def window (s b lo hi : ℕ) := ∀ a, lo≤a → a<hi → available s b a
def rows (s limit lo hi : ℕ) := ∀ b, lo≤b → b<hi → ∀ a, 0<a → a^2*b^3≤limit → available s b a

theorem chunk_window {s b first hi : ℕ} {ws : List Witness} (h : chunk s b first ws=true)
    (endEq : first+ws.length=hi) : window s b first hi := by
  intro a low high
  induction ws generalizing first with
  | nil => simp at endEq; omega
  | cons w rest ih =>
    obtain ⟨checked,tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : first=a
    · exact ⟨w,eq ▸ checked⟩
    · apply ih tail _ (by omega)
      simp only [List.length_cons] at endEq
      omega

theorem join_windows {s b a cut z : ℕ} (lo : window s b a cut) (hi : window s b cut z) : window s b a z := by
  intro v h1 h2
  by_cases first : v<cut
  · exact lo v h1 first
  · exact hi v (by omega) h2

theorem entire_row {s limit b hi : ℕ} (checked : window s b 1 hi) (cap : limit<hi^2*b^3) :
    rows s limit b (b+1) := by
  intro j h1 h2 a pos bound
  have eq : j=b := by omega
  subst j
  apply checked a pos
  by_contra! bad
  have := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left bad 2)
  omega

theorem join_rows {s limit a cut z : ℕ} (lo : rows s limit a cut) (hi : rows s limit cut z) :
    rows s limit a z := by
  intro b h1 h2
  by_cases first : b<cut
  · exact lo b h1 first
  · exact hi b (by omega) h2

theorem empty_rows (s limit i : ℕ) : rows s limit i i := by intro b lo hi; omega
end OMA.FamilyProfiles
#print axioms OMA.FamilyProfiles.entire_row
