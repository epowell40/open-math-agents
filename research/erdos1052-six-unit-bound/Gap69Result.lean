import Gap69P000
import Gap69Example

/-!
Sharp separation in the abstract six-unit inequality proposed for Erdős 1052.
The exhaustive upper certificate and an explicit lower witness meet at 69.
-/
namespace OMA.Gap69

/-- The integer form of separation from the six-unit target ratio. -/
def gapAt (e : ℕ) : Prop := ∀ P : Finset ℕ, (∀ p∈P, p.Prime ∧ 3<p) →
    ({5,7,23,137,547} : Finset ℕ)⊆P →
    (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
    (2^e+1)*(2188*(∏p∈P,(p+1)))<2^e*(4374*(∏p∈P,p))

private theorem gap_mono {a b i j : ℕ} (ab : a<b) (ij : i≤j)
    (before : (2^i+1)*a<2^i*b) : (2^j+1)*a<2^j*b := by
  have rewriteGap (v : ℕ) : (2^v+1)*a<2^v*b ↔ a<2^v*(b-a) := by
    have eq : 2^v*b=2^v*a+2^v*(b-a) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [eq,Nat.add_mul,Nat.one_mul]
    omega
  exact (rewriteGap j).mpr (((rewriteGap i).mp before).trans_le
    (Nat.mul_le_mul_right (b-a) (Nat.pow_le_pow_right (by decide) ij)))

theorem optimal_of_bound (upper : gapAt 69) (e : ℕ) : gapAt e ↔ 69≤e := by
  constructor
  · intro all
    by_contra! smaller
    obtain ⟨P,pr,core,ledger,strict,near⟩ := OMA.SixUnitExample.exponent_obstruction
    have e68 : e≤68 := by omega
    have good := gap_mono strict e68 (all P pr core ledger strict)
    have opposite : 2^68*(4374*(∏p∈P,p))≤(2^68+1)*(2188*(∏p∈P,(p+1))) := by
      simpa only [Nat.mul_assoc] using near
    exact (not_lt_of_ge opposite) good
  · intro above P pr core ledger strict
    exact gap_mono strict above (upper P pr core ledger strict)

theorem equation_bound_of_gap (upper : gapAt 69) {a : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (fixed : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (ledger : ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^6*∏p∈P.erase 547,p)
    (equation : (2^a+1)*2188*(∏p∈P,(p+1))=2^(a+1)*2187*(∏p∈P,p)) : a<69 := by
  let A := 2188*(∏p∈P,(p+1))
  let B := 4374*(∏p∈P,p)
  have eq : (2^a+1)*A=2^a*B := by
    have regroup : 2*(2187*(∏p∈P,p))=4374*(∏p∈P,p) := by
      rw [← Nat.mul_assoc]
    simpa only [A,B,pow_succ,Nat.mul_assoc,regroup] using equation
  have pos : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos (fun p _ => Nat.succ_pos p))
  have strict : A<B := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2^a) bad
    rw [Nat.add_mul,Nat.one_mul] at eq
    omega
  by_contra! large
  have contradiction := (optimal_of_bound upper a).mpr large P pr fixed ledger strict
  exact (not_lt_of_ge eq.ge) contradiction

end OMA.Gap69

namespace OMA.Gap69

theorem exponent69 : gapAt 69 := by
  intro P primes fixed ledger strict
  have bound := Search.finish (Search.sound_certificate P000.checkedInitial) primes fixed ledger strict
  simpa only [Nat.mul_assoc] using bound

/-- The gap inequality holds for every admissible set exactly for exponents at least 69. -/
theorem sharp_exponent (e : ℕ) : gapAt e ↔ 69≤e := optimal_of_bound exponent69 e

theorem equation_exponent {a : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (core : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (ledger : ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^6*∏p∈P.erase 547,p)
    (eqn : (2^a+1)*2188*(∏p∈P,(p+1))=2^(a+1)*2187*(∏p∈P,p)) : a<69 :=
  equation_bound_of_gap exponent69 pr core ledger eqn

end OMA.Gap69
#print axioms OMA.Gap69.sharp_exponent
