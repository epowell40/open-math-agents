import DayNineFinal
import DayPrior243

/-! This combines the residual obstruction proved by @NonEstSpes in PR 44930
with the checked four-factor bound. The residual balance and the argument
stripping the three fixed primes come from the project's earlier odd reduction.
The resulting divisibility exclusion also follows from the project's earlier
residual cases and sieve. -/
namespace OMA.OddThreeFromPrior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7) :
    ¬ ∃ k, Odd k ∧ padicValNat 2 n=3*k := by
  rintro ⟨k,hk,eq⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hn0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩)
    (by norm_num) hsimple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1) * (1+3^7) * (∏ p ∈ P, (p+1)) = 2^(a+1) * 3^7 * (∏ p ∈ P, p) at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^7 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨nextPrime, rootPrime, _, _, _, _, fixedPrime, _⟩ := facts hP hK E
  have g547 : 547 ∈ P := fixedPrime 547 (by norm_num) (by decide) (by decide) (by decide)
  have g137 : 137 ∈ P := nextPrime 137 (by norm_num) (by decide) (by decide) 547 g547 (by decide)
  have g23 : 23 ∈ P := nextPrime 23 (by norm_num) (by decide) (by decide) 137 g137 (by decide)
  have good {S : Finset ℕ} {p : ℕ} (hp : p ∈ P \ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    have hpP := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p hpP).1, (hP p hpP).2, by simpa using (Finset.mem_filter.mp hpP).2⟩
  have ho : Odd a := by rw [show a=3*k from eq]; exact (by decide : Odd 3).mul hk
  have ha : 0 < a := by
    have := OMA.SmallSevenExponents.unitary_exponent h hiff he
    dsimp [a]; omega
  have hd : 3 ∣ a := ⟨k,eq⟩
  have hvpos := Nat.prime_three.factorization_pos_of_dvd (by omega : a ≠ 0) hd
  have hv : a.factorization 3=1 := by
    by_contra ne
    have d := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : a≠0)).mpr
      (by omega : 2≤a.factorization 3)
    change 9 ∣ a at d
    obtain ⟨t,ht⟩ := d
    have oddt : Odd t := by
      rw [ht] at ho
      exact (Nat.odd_mul.mp ho).2
    exact OMA.OddNineViaFour.no_odd_multiple_of_nine h hiff he ⟨t,oddt,ht⟩
  have fixed : ({23, 137, 547} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have standard := strip_chains (c := 7) (K := 243) (D := 15512373) fixed
    (by decide) (by decide) (by decide) E
  have absurdBound : a≤0 := by
    apply residual_bound (e := 3) ha ho hv (fun _ hp => good hp)
      (by decide) (by decide) (Nat.factorization_pow_self (n := 5) Nat.prime_three) standard
    dsimp only
    intro bOdd bVal sum balance
    exfalso
    apply Residual243.never_one_three _ bOdd bVal sum balance
    intro p hp
    obtain ⟨hpr, hn2, hn3⟩ := good hp
    exact ⟨hpr, by simpa [hn2, hn3] using (Finset.mem_sdiff.mp hp).2⟩
  omega
end OMA.OddThreeFromPrior
#print axioms OMA.OddThreeFromPrior.no_three
