import NightSquarefreeRecovery

/-! A constructive step for recovering the odd primes from a given abundancy ratio. -/
namespace OMA.SquarefreeRecovery
open Finset

def fits (a b : ℕ) (s : Finset ℕ) := a * denominator s = b * numerator s

theorem normalize {a b : ℕ} (ha : 0 < a) (s : Finset ℕ) :
    fits (a / a.gcd b) (b / a.gcd b) s ↔ fits a b s := by
  have g := Nat.gcd_pos_of_pos_left b ha
  have A := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have B := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  unfold fits
  constructor
  · intro eq
    calc
      a * denominator s = (a / a.gcd b * denominator s) * a.gcd b := by
        rw [Nat.mul_right_comm, A]
      _ = (b / a.gcd b * numerator s) * a.gcd b := by rw [eq]
      _ = b * numerator s := by rw [Nat.mul_right_comm, B]
  · intro eq
    apply Nat.eq_of_mul_eq_mul_right g
    simpa only [Nat.mul_right_comm (a / a.gcd b), Nat.mul_right_comm (b / a.gcd b), A, B] using eq

def largest (d : ℕ) := if h : d.primeFactors.Nonempty then d.primeFactors.max' h else 0

theorem forced {a b : ℕ} {s : Finset ℕ} (ha : 0<a) (hb : 0<b) (odd : oddPrimes s)
    (shape : fits a b s) (ne : s.Nonempty) :
    largest (b / a.gcd b) = s.max' ne := by
  let d := b / a.gcd b
  have gcdpos := Nat.gcd_pos_of_pos_left b ha
  have dpos : 0<d := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) gcdpos
  have cop : (a / a.gcd b).Coprime d := Nat.gcd_div_gcd_div_gcd_of_pos_left ha
  obtain ⟨div, all⟩ := largest_factor ne odd cop ((normalize ha s).mpr shape)
  have mem := max'_mem s ne
  have md : s.max' ne ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨(odd _ mem).1,div,dpos.ne'⟩
  have dn : d.primeFactors.Nonempty := ⟨_,md⟩
  change largest d = _
  rw [largest, dif_pos dn]
  apply Nat.le_antisymm
  · have top := max'_mem d.primeFactors dn
    exact le_max' _ _ (all _ (Nat.prime_of_mem_primeFactors top) (Nat.dvd_of_mem_primeFactors top))
  · exact le_max' _ _ md

theorem remove_factor {a b p : ℕ} {s : Finset ℕ} (h : p ∈ s) :
    fits a b s ↔ fits (a*p) (b*(p+1)) (s.erase p) := by
  have D : p * denominator (s.erase p) = denominator s := mul_prod_erase s id h
  have N : (p+1) * numerator (s.erase p) = numerator s := mul_prod_erase s (fun q => q+1) h
  simp only [fits, Nat.mul_assoc, D, N]

theorem end_condition {a b : ℕ} {s : Finset ℕ} (ha : 0<a) (hb : 0<b)
    (odd : oddPrimes s) (shape : fits a b s) : a=b ↔ s=∅ := by
  constructor
  · intro eq
    by_contra ne
    have nonempty := Finset.nonempty_iff_ne_empty.mpr ne
    have p := forced ha hb odd shape nonempty
    have one : b / a.gcd b = 1 := by rw [eq, Nat.gcd_self, Nat.div_self hb]
    rw [one] at p
    have gt := (odd _ (max'_mem s nonempty)).2
    have : largest 1 = 0 := by simp [largest]
    omega
  · rintro rfl
    simpa [fits,denominator,numerator] using shape

end OMA.SquarefreeRecovery
#print axioms OMA.SquarefreeRecovery.forced
#print axioms OMA.SquarefreeRecovery.remove_factor
#print axioms OMA.SquarefreeRecovery.end_condition
