import NightKiloResult
import Curve811Row00
import Curve827Row00

/-! The two large seed primes exclude every odd multiple of 811 and 827. -/
namespace OMA.CurveCounts
open OMA.KiloCounts (Obstructs power_divides through_thousand)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem exclude_811 : Obstructs 811 := by
  intro m e P pr eq shift
  let seedPrime : ℕ := 98199596042124949125013478188775952689686718992465237776451599408076386095908750237239026906894080675994972045925050689169285010901715891269024665508042741318721806222896833975423276178305803925404320317393664566514781927251963336502927344684472128513295701869598384095769178093036642855012732968830853323605050889961455632614504116083354898894458134119444015264909
  have prime : seedPrime.Prime := Curve811Row00
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,_,seed,_⟩ := facts pr fixed eq
  have root : seedPrime∈P := seed seedPrime prime (by decide) (outside (by decide)) ((by decide +kernel : seedPrime∣1+3^811).trans shift)
  have forced1753 : 1753∈P := child 1753 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  have forced877 : 877∈P := child 877 (by norm_num) (by decide) (outside (by decide)) 1753 forced1753 (by decide +kernel)
  have forced439 : 439∈P := child 439 (by norm_num) (by decide) (outside (by decide)) 877 forced877 (by decide +kernel)
  exact (by decide : 439≠seedPrime) (unique 5 (by norm_num) (by decide) (outside (by decide)) 439 forced439 seedPrime root (by decide +kernel) (by decide +kernel))

theorem exclude_827 : Obstructs 827 := by
  intro m e P pr eq shift
  let seedPrime : ℕ := 6527709612748429630625435766534963882166533549260901890424470137992293617585816884673560350424177107976317862560679789793095582618419053972707596520433195250856576524073391728753885506337610470408834333773139896603757359527953689879804481667877229060630216704205130087831673611824262378149578210393777874489901879002938672120615933051587678685565236295861906589
  have prime : seedPrime.Prime := Curve827Row00
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,_,seed,_⟩ := facts pr fixed eq
  have root : seedPrime∈P := seed seedPrime prime (by decide) (outside (by decide)) ((by decide +kernel : seedPrime∣1+3^827).trans shift)
  have forced19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  exact (by decide : 19≠seedPrime) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 forced19 seedPrime root (by decide +kernel) (by decide +kernel))

/-- These exclusions have no upper bound on the count or on the number itself. -/
theorem avoid_two_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    n.factorization 3%1622≠811 ∧ n.factorization 3%1654≠827 := by
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization r := fun k =>
      three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr k⟩)
    omega
  have div : 3∣n := (by decide : 3∣3^2).trans ((only 3).mpr rfl).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div,h.2.ne'⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one h mem (by decide) simple
  exact ⟨fun res => exclude_811 pr eq (power_divides res), fun res => exclude_827 pr eq (power_divides res)⟩

theorem eight_counts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (other : n≠90) (bound : n.factorization 3≤1000) :
    n.factorization 3 ∈ ([11,13,19,764,877,914,953,983] : List ℕ) := by
  obtain ⟨a,b⟩ := avoid_two_families h only
  have no811 : n.factorization 3≠811 := by omega
  have no827 : n.factorization 3≠827 := by omega
  have ten := through_thousand h only other bound
  simpa only [List.mem_cons,List.not_mem_nil,or_false,no811,no827,false_or] using ten

end OMA.CurveCounts
#print axioms OMA.CurveCounts.avoid_two_families
#print axioms OMA.CurveCounts.eight_counts
