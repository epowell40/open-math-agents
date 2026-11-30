import NightFamilyWindows
import FamilyPrimeProofs
import NightScaledFamilies

/-! Interpret the arithmetic windows using the checked list of large primes. -/
namespace OMA.FamilyProfiles
open OMA.ProfileCheck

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

private theorem prime_eq (p : ℕ) : trialPrime p=primeTest p := by
  cases hp : listedPrime p
  · simp [trialPrime,hp]
  · simp [trialPrime,hp,primeTest_complete (listed_prime_sound hp)]

private theorem trail_eq (c a b : ℕ) (w : List ℕ) : trail c a b w=conflict c a b w := by
  induction w generalizing c a b with
  | nil => rfl
  | cons p w ih => simp only [trail,conflict,prime_eq,ih]

theorem accepts_eq (k : ℕ) (w : Witness) : accepts k w=certifies k w := by
  simp only [accepts,certifies,trail_eq]
end OMA.FamilyProfiles

namespace OMA.PerfectRecovery
theorem family_from_rows {s limit endB bound n : ℕ} (all : OMA.FamilyProfiles.rows s limit 1 endB)
    (sp : 0<s) (ceiling : limit<endB^3) (h : Erdos1052.IsUnitaryPerfect n)
    (lane : scaledBy (powerfulPart n) s) (small : powerfulPart n≤bound) (cut : bound/s=limit) : oneOfFive n := by
  obtain ⟨a,b,ap,bp,shape⟩ := lane
  rw [shape] at small
  have cap : a^2*b^3≤limit := by
    rw [←cut]
    exact (Nat.le_div_iff_mul_le sp).mpr (by simpa [Nat.mul_comm s] using small)
  have below : b<endB := by
    by_contra! big
    have cube := Nat.pow_le_pow_left big 3
    have least := Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos (n:=2) ap)
    omega
  obtain ⟨w,ok⟩ := all b bp below a ap cap
  rw [OMA.FamilyProfiles.accepts_eq] at ok
  exact certifies_correct (by positivity) h shape ok
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.family_from_rows
