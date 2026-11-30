import NightQuadWindows
import FivePrimes

/-! Five recurring large primes have short Lucas certificates. Substituting
their checked primality avoids repeating millions of trial divisions in a row. -/
namespace OMA.QuadProfiles
open OMA.ProfileCheck

private def largePrimes : List ℕ :=
  [715827883,2139127681,4278255361,8831418697,2932031007403]

private theorem in_list_prime {p : ℕ} (mem : p∈largePrimes) : Nat.Prime p := by
  simp only [largePrimes,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact OMA.FiveCopies.prime715827883
  · exact OMA.FiveCopies.prime2139127681
  · exact OMA.FiveCopies.prime4278255361
  · exact OMA.FiveCopies.prime8831418697
  · exact OMA.FiveCopies.prime2932031007403

private theorem primeTest_complete {p : ℕ} (pr : p.Prime) : primeTest p=true := by
  have checked (k : ℕ) (bound : k+1<p) : noSmallDivisor p k=true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have no : ¬(k+2)∣p := by
        intro dv
        rcases (Nat.dvd_prime pr).mp dv with one|eq <;> omega
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (fun v => no (Nat.dvd_of_mod_eq_zero v)),ih (by omega)⟩
  have two := pr.two_le
  have rt : p.sqrt<p := Nat.sqrt_lt.mpr (by nlinarith [show 0≤p*(p-2) by positivity])
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true two,checked _ (by omega)⟩

def fastPrime (p : ℕ) := decide (p∈largePrimes) || primeTest p
private theorem fastPrime_eq (p : ℕ) : fastPrime p=primeTest p := by
  by_cases mem : p∈largePrimes
  · simp [fastPrime,mem,primeTest_complete (in_list_prime mem)]
  · simp [fastPrime,mem]

def fastConflict (c a b : ℕ) : List ℕ → Bool
  | [] => false
  | p::rest =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    (fastPrime p && decide (p∣gb ∧ ¬p∣ga)) &&
      (decide (p=2 ∨ p∣c) || fastConflict (c*p) (ga*p) (gb*(p+1)) rest)

private theorem conflict_eq (c a b : ℕ) (w : List ℕ) : fastConflict c a b w=conflict c a b w := by
  induction w generalizing c a b with
  | nil => rfl
  | cons p w ih => simp only [fastConflict,conflict,fastPrime_eq,ih]

def fastCertifies (k : ℕ) (w : Witness) : Bool :=
  let c := if k%2=0 then k else 2*k
  known k || (factorsValid c w.1 && fastConflict c (2*c) (factorSum w.1) w.2)

def fastChunk (b first : ℕ) : List Witness → Bool
  | [] => true
  | w::rest => fastCertifies (65536*(first^2*b^3)) w && fastChunk b (first+1) rest

theorem fastChunk_eq (b i : ℕ) (w : List Witness) : fastChunk b i w=chunk b i w := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => simp only [fastChunk,chunk,fastCertifies,certifies,conflict_eq,ih]

end OMA.QuadProfiles
#print axioms OMA.QuadProfiles.fastChunk_eq
