import NightBinaryResult
import NightProfileMeaning

/-! Every as yet unknown example has 4096 times a square times a cube
as its repeated-prime product. The exceptional exponent 13 is already checked. -/
namespace OMA.PerfectRecovery
open Finset

theorem compressed_shape {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : ¬oneOfFive n) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ powerfulPart n=4096*(a^2*b^3) := by
  have forbid (tested : n.factorization 2 ≤ 11 ∨ n.factorization 2=13 ∨ n.factorization 2=15 ∨ n.factorization 2=17) : False := by
    rcases OMA.BinarySearch.classify_small h tested with eq|eq|eq|eq <;> apply new <;> simp [oneOfFive,oneOfFour,eq]
  have high : 12 ≤ n.factorization 2 := by
    by_contra! low
    exact forbid (Or.inl (by omega))
  have not13 : n.factorization 2 ≠ 13 := fun eq => forbid (Or.inr (Or.inl eq))
  let P := repeatedPrimes n
  let x (p : ℕ) := (n.factorization p - 3*(n.factorization p%2))/2
  let y (p : ℕ) := n.factorization p%2
  have facts (p : ℕ) (hp : p∈P) : p.Prime ∧ 2≤n.factorization p := by
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ mem)
    exact ⟨prime,by omega⟩
  let A := ∏p∈P,p^(x p)
  let B := ∏p∈P,p^(y p)
  have ap : 0<A := Finset.prod_pos (fun p hp => Nat.pow_pos (facts p hp).1.pos)
  have bp : 0<B := Finset.prod_pos (fun p hp => Nat.pow_pos (facts p hp).1.pos)
  have eq : powerfulPart n=A^2*B^3 := by
    dsimp only [A,B]
    rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    have := (facts p hp).2
    dsimp [x,y]
    omega
  have two : 2∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩,by omega⟩
  have binary : 6 ≤ x 2 := by dsimp [x]; omega
  have div : 64 ∣ A := dvd_trans (pow_dvd_pow 2 binary) (Finset.dvd_prod_of_mem (fun p => p^(x p)) two)
  obtain ⟨a,ha⟩ := div
  refine ⟨a,B,by omega,bp,?_⟩
  rw [eq,ha]
  ring

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.compressed_shape
