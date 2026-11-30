import NightFermatContraction
import NightBinaryResult

/-! Two fixed exponents of 2 force particular odd primes to repeat. -/
namespace OMA.SeedForcing
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

private theorem two_mem {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩

private theorem seed_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (cop : Nat.Coprime p 2)
    (dvd : p ∣ 1+2^n.factorization 2) : p∣n := by
  apply cop.dvd_of_dvd_mul_left
  rw [←prod_eq_two_mul h]
  exact dvd.trans (Finset.dvd_prod_of_mem (fun q=>1+q^n.factorization q) (two_mem h))

theorem sixteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ex : n.factorization 2=16) :
    2≤n.factorization 65537 := by
  have prime : Nat.Prime 65537 := by norm_num1
  have dvd : 65537∣n := seed_dvd h (by decide) (by rw [ex]; decide)
  have pos := prime.factorization_pos_of_dvd h.2.ne' dvd
  by_contra! low
  have one : n.factorization 65537=1 := by omega
  have pad : padicValNat 2 n=16 := (Nat.factorization_def n Nat.prime_two).symm.trans ex
  obtain ⟨hm,exp,_,_⟩ := OMA.ExtremalContraction.contract h (by omega) prime (by rw [pad]; decide) one
  apply (OMA.BinarySearch.no_fifteen_or_seventeen hm).1
  rw [Nat.factorization_def _ Nat.prime_two,exp,pad]

theorem eighteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ex : n.factorization 2=18) :
    2≤n.factorization 5 ∨ 2≤n.factorization 109 := by
  have prime : Nat.Prime 109 := by decide
  have dvd : 109∣n := seed_dvd h (by decide) (by rw [ex]; decide)
  have pos := prime.factorization_pos_of_dvd h.2.ne' dvd
  by_cases high : 2≤n.factorization 109
  · exact Or.inr high
  have one : n.factorization 109=1 := by omega
  have member : 109∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,dvd,h.2.ne'⟩
  have sub : 2∈n.primeFactors.erase 109 := Finset.mem_erase.mpr ⟨by decide,two_mem h⟩
  let f (q : ℕ) := 1+q^n.factorization q
  have d2 : 5∣f 2 := by dsimp [f]; rw [ex]; decide
  have d109 : 5∣f 109 := by dsimp [f]; rw [one]; decide
  have both := Nat.mul_dvd_mul d109 (d2.trans (Finset.dvd_prod_of_mem f sub))
  rw [Finset.mul_prod_erase _ f member] at both
  change 5*5 ∣ ∏ q∈n.primeFactors, (1+q^n.factorization q) at both
  rw [prod_eq_two_mul h] at both
  have square : 5^2∣n := (show Nat.Coprime (5^2) 2 by decide).dvd_of_dvd_mul_left both
  exact Or.inl (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mp square)

end OMA.SeedForcing
#print axioms OMA.SeedForcing.sixteen
#print axioms OMA.SeedForcing.eighteen
