import Mathlib

/-! Recovering the largest odd prime in a squarefree abundancy ratio. -/
namespace OMA.SquarefreeRecovery
open Finset

def denominator (s : Finset ℕ) := ∏ p ∈ s, p
def numerator (s : Finset ℕ) := ∏ p ∈ s, (p+1)
def oddPrimes (s : Finset ℕ) := ∀ p ∈ s, p.Prime ∧ 2 < p

private theorem absent {s : Finset ℕ} {p : ℕ} (odd : oddPrimes s)
    (pr : p.Prime) (big : 2 < p) (bound : ∀ q ∈ s, q ≤ p) : ¬p ∣ numerator s := by
  intro dv
  obtain ⟨q,mq,div⟩ := (pr.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp dv
  obtain ⟨r,hr⟩ := (odd q mq).1.odd_of_ne_two (by have := (odd q mq).2; omega)
  have twice : q+1 = 2*(r+1) := by omega
  rw [twice] at div
  have half := (pr.dvd_mul.mp div).resolve_left (fun d => by
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)
  have := Nat.le_of_dvd (Nat.succ_pos _) half
  have := bound q mq
  omega

private theorem mem_of_dvd {s : Finset ℕ} {p : ℕ} (odd : oddPrimes s) (pr : p.Prime)
    (h : p ∣ denominator s) : p ∈ s := by
  obtain ⟨q,mq,div⟩ := (pr.prime.dvd_finsetProd_iff id).mp h
  have eq := (Nat.prime_dvd_prime_iff_eq pr (odd q mq).1).mp div
  simpa [eq] using mq

/-- Every prime dividing the reduced denominator belongs to the underlying set,
and the largest prime in the set survives in that denominator. -/
theorem largest_factor {s : Finset ℕ} {a b : ℕ} (nonempty : s.Nonempty)
    (odd : oddPrimes s) (reduced : a.Coprime b)
    (ratio : a * denominator s = b * numerator s) :
    s.max' nonempty ∣ b ∧ ∀ q, q.Prime → q ∣ b → q ∈ s := by
  let p := s.max' nonempty
  have member : p ∈ s := max'_mem _ _
  have prime := (odd p member).1
  constructor
  · have div : p ∣ a * denominator s :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id member) _
    rw [ratio] at div
    exact (prime.dvd_mul.mp div).resolve_right (absent odd prime (odd p member).2 (fun q h => le_max' _ q h))
  · intro q pr dv
    have mul : q ∣ a * denominator s := ratio ▸ dvd_mul_of_dvd_left dv _
    exact mem_of_dvd odd pr ((pr.dvd_mul.mp mul).resolve_left (fun qa => by
      have := Nat.dvd_gcd qa dv
      rw [show a.gcd b = 1 from reduced] at this
      exact pr.not_dvd_one this))

private theorem match_max {s t : Finset ℕ} {p : ℕ} (left : oddPrimes s) (right : oddPrimes t)
    (member : p ∈ s) (bound : ∀ q ∈ s, q ≤ p)
    (equal : numerator s * denominator t = numerator t * denominator s) : p ∈ t := by
  have prime := (left p member).1
  have div : p ∣ numerator t * denominator s :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id member) _
  rw [← equal] at div
  exact mem_of_dvd right prime ((prime.dvd_mul.mp div).resolve_left (absent left prime (left p member).2 bound))

/-- No two finite sets of odd primes give the same squarefree abundancy ratio. -/
theorem injective_ratio (s t : Finset ℕ) (left : oddPrimes s) (right : oddPrimes t)
    (equal : numerator s * denominator t = numerator t * denominator s) : s = t := by
  classical
  by_cases nonempty : (s ∪ t).Nonempty
  · let p := (s ∪ t).max' nonempty
    have whereP : p∈s ∨ p∈t := mem_union.mp (max'_mem _ _)
    have bs (q) (hq : q ∈ s) : q ≤ p := le_max' _ q (mem_union_left _ hq)
    have bt (q) (hq : q ∈ t) : q ≤ p := le_max' _ q (mem_union_right _ hq)
    have both : p∈s ∧ p∈t := whereP.elim
      (fun h => ⟨h,match_max left right h bs equal⟩)
      (fun h => ⟨match_max right left h bt equal.symm,h⟩)
    have ds (u : Finset ℕ) (m : p ∈ u) : p * denominator (u.erase p) = denominator u :=
      Finset.mul_prod_erase u id m
    have ns (u : Finset ℕ) (m : p ∈ u) : (p+1) * numerator (u.erase p) = numerator u :=
      Finset.mul_prod_erase u (fun q => q+1) m
    rw [←ns s both.1, ←ns t both.2, ←ds s both.1, ←ds t both.2] at equal
    have erased : numerator (s.erase p) * denominator (t.erase p) =
        numerator (t.erase p) * denominator (s.erase p) := by
      have hp : 0 < p := (left p both.1).1.pos
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.succ_pos p) hp)
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using equal
    have restEq : s.erase p = t.erase p :=
      injective_ratio (s.erase p) (t.erase p)
        (fun q h => left q (mem_of_mem_erase h)) (fun q h => right q (mem_of_mem_erase h)) erased
    exact (insert_erase both.1).symm.trans ((congrArg (insert p) restEq).trans (insert_erase both.2))
  · have no := Finset.not_nonempty_iff_eq_empty.mp nonempty
    have st := Finset.union_eq_empty.mp no
    exact st.1.trans st.2.symm
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem both.1

end OMA.SquarefreeRecovery
#print axioms OMA.SquarefreeRecovery.largest_factor
#print axioms OMA.SquarefreeRecovery.injective_ratio
