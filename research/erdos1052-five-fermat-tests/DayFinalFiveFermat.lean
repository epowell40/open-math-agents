import DayActualSevenTrials
import DayFiveKernelTrials
import DayActualTenSupport
import DaySevenActualMultipliers
import DayWholeSevenFinal

/-! Unconditional five-layer bounds for an actual unitary-perfect number
in the seven-factor family. The complete arithmetic exclusions are stated
separately as computational evidence. -/
namespace OMA.Gap69
open Finset OMA.FiveTrials

theorem five_kernel_ranges (t : ℕ) (idx : t∈five) : Covered t (t+21) := by
  simp only [five,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl
  · exact Batch.covered20
  · exact Batch.covered24
  · exact Batch.covered33
  · exact Batch.covered34
  · exact Batch.covered35

theorem actual_two_factors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ∃t∈five,padicValNat 2 n%(2*2^t)=2^t ∧
      ∃z∈n.primeFactors,∃q∈n.primeFactors,z≠q ∧ z%3=2 ∧ q%3=1 ∧
        2^(t+21)<z ∧ z≤2^69 ∧ 2^(if t=35 then 69 else OMA.FermatSize.bits t)<q ∧
        z∣Nat.fermatNumber t ∧ q∣Nat.fermatNumber t := by
  obtain ⟨t,idx,level,z,zm,q,qm,ne,zr,qr,cap,large,zf,qf⟩ := actual_fermat_pair h onlyThree seven
  have lower : 2^(t+21)<z := by
    by_contra! small
    exact excludes_factor idx (five_kernel_ranges t idx) (Nat.prime_of_mem_primeFactors zm) zr small zf
  exact ⟨t,idx,level,z,zm,q,qm,ne,zr,qr,lower,cap,large,zf,qf⟩

end OMA.Gap69
#print axioms OMA.Gap69.five_kernel_ranges
#print axioms OMA.Gap69.actual_two_factors
