import NightFamilyGeometry

/-! Remove an arbitrarily large power of four from the repeated part when the binary exponent is large. -/
namespace OMA.PerfectRecovery.Sparse
open Finset

theorem scaled {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (high : 2*j+2 ≤ n.factorization 2) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ powerfulPart n=(2^j)^2*(a^2*b^3) := by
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
  have binary : j ≤ x 2 := by dsimp [x]; omega
  have div : 2^j ∣ A := dvd_trans (pow_dvd_pow 2 binary) (Finset.dvd_prod_of_mem (fun p => p^(x p)) two)
  obtain ⟨a,ha⟩ := div
  have apos : 0<a := by by_contra! hz; have := Nat.eq_zero_of_le_zero hz; simp [this] at ha; omega
  refine ⟨a,B,apos,bp,?_⟩
  rw [eq,ha]
  ring

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.scaled
