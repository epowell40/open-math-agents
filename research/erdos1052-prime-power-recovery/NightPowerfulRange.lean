import NightPowerfulPart

/-! Exhaustive bounds on the repeated prime powers of a unitary perfect number. -/
namespace OMA.PerfectRecovery
open Finset

theorem square_times_cube (n : ℕ) : ∃ a b : ℕ, 0<a ∧ 0<b ∧ powerfulPart n = a^2*b^3 := by
  let P := repeatedPrimes n
  let x (p : ℕ) := (n.factorization p - 3*(n.factorization p%2))/2
  let y (p : ℕ) := n.factorization p%2
  have facts (p : ℕ) (hp : p∈P) : p.Prime ∧ 2≤n.factorization p := by
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ mem)
    exact ⟨prime,by omega⟩
  refine ⟨∏ p ∈ P,p^(x p),∏ p ∈ P,p^(y p),?_,?_,?_⟩
  · exact Finset.prod_pos (fun p hp => Nat.pow_pos (facts p hp).1.pos)
  · exact Finset.prod_pos (fun p hp => Nat.pow_pos (facts p hp).1.pos)
  · rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    have := (facts p hp).2
    dsimp [x,y]
    omega

def oneOfFour (n : ℕ) := n=6 ∨ n=60 ∨ n=90 ∨ n=87360
instance (n : ℕ) : Decidable (oneOfFour n) := by unfold oneOfFour; infer_instance

def testProfile (k : ℕ) : Bool :=
  match fromPowerfulPart k with
  | none => true
  | some n => decide (oneOfFour n)

def scanRow (limit b start count : ℕ) : Bool :=
  (List.range count).all fun i =>
    let k := (start+i)^2*b^3
    decide (limit < k) || testProfile k

theorem row_result {limit b start count a n : ℕ} (checked : scanRow limit b start count = true)
    (within : start≤a ∧ a<start+count) (cap : a^2*b^3≤limit)
    (perfect : Erdos1052.IsUnitaryPerfect n) (profile : powerfulPart n = a^2*b^3) :
    oneOfFour n := by
  have present : a-start ∈ List.range count := List.mem_range.mpr (by omega)
  have row := (List.all_eq_true.mp checked) (a-start) present
  have original : start+(a-start)=a := by omega
  have found := fromPowerfulPart_iff.mpr ⟨perfect,profile⟩
  simpa [original, Nat.not_lt.mpr cap, testProfile,found] using row

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.square_times_cube
#print axioms OMA.PerfectRecovery.row_result
