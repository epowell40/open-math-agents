import NightPerfectRecovery
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The product of all repeated prime powers is a complete input for the recovery algorithm. -/
namespace OMA.PerfectRecovery
open Finset OMA.SquarefreeRecovery
open OMA.R_Erdos1052_erdos_1052_R1 (factorization_ppart primeFactors_ppart)

def repeatedPrimes (n : ℕ) := n.primeFactors.filter (fun p => n.factorization p ≠ 1)
def powerfulPart (n : ℕ) := ∏ p ∈ repeatedPrimes n, p ^ n.factorization p
def withTwo (k : ℕ) := if 2 ∈ k.primeFactors then k else 2*k
def unitarySum (c : ℕ) := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)

private theorem complete_base {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    withTwo (powerfulPart n) = fixedProduct n := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have ids : fixed n = insert 2 (repeatedPrimes n) := by
    ext p
    simp only [fixed,keep,repeatedPrimes,mem_filter,mem_insert]
    constructor
    · rintro ⟨mem, eq | rep⟩
      · exact Or.inl eq
      · exact Or.inr ⟨mem,rep⟩
    · rintro (rfl | ⟨mem,rep⟩)
      · exact ⟨two,Or.inl rfl⟩
      · exact ⟨mem,Or.inr rep⟩
  have subset : repeatedPrimes n ⊆ n.primeFactors := filter_subset _ _
  have pf : (powerfulPart n).primeFactors = repeatedPrimes n := primeFactors_ppart subset
  rw [withTwo,pf,fixedProduct,ids]
  by_cases rep : 2 ∈ repeatedPrimes n
  · rw [if_pos rep,insert_eq_of_mem rep]; rfl
  · have one : n.factorization 2 = 1 := by
      by_contra ne
      exact rep (mem_filter.mpr ⟨two,ne⟩)
    rw [if_neg rep,prod_insert rep,one,pow_one]; rfl

private theorem sum_base (n : ℕ) : unitarySum (fixedProduct n) = fixedSigma n := by
  have sub : fixed n ⊆ n.primeFactors := filter_subset _ _
  have ids : (fixedProduct n).primeFactors = fixed n := primeFactors_ppart sub
  unfold unitarySum fixedSigma
  rw [ids]
  apply prod_congr rfl
  intro p member
  have value : (fixedProduct n).factorization p = n.factorization p :=
    (factorization_ppart sub p).trans (if_pos member)
  rw [value]

/-- An arbitrary integer k specifies the product of the complete prime powers
whose exponents are at least two. An unsuccessful trial returns none. -/
def fromPowerfulPart (k : ℕ) : Option ℕ :=
  let c := withTwo k
  (completeTrial c (unitarySum c)).filter (fun n => decide (powerfulPart n = k))

theorem fromPowerfulPart_iff {k n : ℕ} :
    fromPowerfulPart k = some n ↔ Erdos1052.IsUnitaryPerfect n ∧ powerfulPart n = k := by
  unfold fromPowerfulPart
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨found,part⟩
    exact ⟨(completeTrial_iff.mp found).2.2,of_decide_eq_true part⟩
  · rintro ⟨perfect,rfl⟩
    rw [complete_base perfect,sum_base]
    exact ⟨completeTrial_iff.mpr ⟨rfl,rfl,perfect⟩,by simp⟩

theorem powerfulPart_injective {m n : ℕ} (hm : Erdos1052.IsUnitaryPerfect m)
    (hn : Erdos1052.IsUnitaryPerfect n) (same : powerfulPart m = powerfulPart n) : m=n := by
  have left := fromPowerfulPart_iff.mpr ⟨hm,same⟩
  have right := fromPowerfulPart_iff.mpr ⟨hn,rfl⟩
  exact Option.some.inj (left.symm.trans right)

example : fromPowerfulPart 1 = some 6 := by decide +kernel
example : fromPowerfulPart 4 = some 60 := by decide +kernel
example : fromPowerfulPart 9 = some 90 := by decide +kernel
example : fromPowerfulPart 64 = some 87360 := by decide +kernel
example : fromPowerfulPart 163840000 = some 146361946186458562560000 := by decide +kernel
example : fromPowerfulPart 36 = none := by decide +kernel

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.fromPowerfulPart_iff
#print axioms OMA.PerfectRecovery.powerfulPart_injective
