import DayFiveTrialIntervals
import DayActualF35
import DaySevenTrialReduction

/-! Unconditional structural restrictions on the exponent-seven family and
the exact residual trial conditions left by a partial independent replay. -/
namespace OMA.Gap69
open Finset OMA.SeedBudgets OMA.FiveTrials

theorem actual_fermat_pair {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ∃t∈five,padicValNat 2 n%(2*2^t)=2^t ∧
      ∃z∈n.primeFactors,∃q∈n.primeFactors,z≠q ∧ z%3=2 ∧ q%3=1 ∧
        z≤2^69 ∧ 2^(if t=35 then 69 else OMA.FermatSize.bits t)<q ∧
        z∣Nat.fermatNumber t ∧ q∣Nat.fermatNumber t := by
  have high := exponent_multiple_of_million h onlyThree seven
  obtain ⟨t,idx,level,z,zm,q,qm,diff,zr,qr,cap,big,zh,qh⟩ :=
    located_pair six_allowance h onlyThree seven high
  refine ⟨t,idx,level,z,zm,?_⟩
  by_cases eq : t=35
  · subst t
    obtain ⟨_,r,rm,ne,rh,rr,rg⟩ := OMA.FermatSize.level35_mass h onlyThree seven high level
      (Nat.prime_of_mem_primeFactors zm) zr cap zh
    exact ⟨r,rm,ne.symm,zr,rr,cap,by simpa using rg,zh,rh⟩
  · exact ⟨q,qm,diff,zr,qr,cap,by simpa only [if_neg eq] using big,zh,qh⟩

theorem two_remaining_intervals {n b20 b24 : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (c20 : Covered 20 b20) (c24 : Covered 24 b24)
    (c33 : Covered 33 69) (c34 : Covered 34 69) (c35 : Covered 35 69) :
    ∃t∈({20,24} : Finset ℕ),padicValNat 2 n%(2*2^t)=2^t ∧
      ∃q : ℕ,q.Prime ∧ q%3=2 ∧ 2^(if t=20 then b20 else b24)<q ∧ q≤2^69 ∧ q∣Nat.fermatNumber t :=
  remaining_two six_allowance h onlyThree seven (exponent_multiple_of_million h onlyThree seven)
    c20 c24 c33 c34 c35

theorem excludes_seven_of_five_checks (complete : ∀t∈five,Covered t 69)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : n.factorization 3≠7 := by
  apply excludes_seven_of_trial_ranges _ h onlyThree
  intro t idx q pr res cap
  exact excludes_factor idx (complete t idx) pr res cap

end OMA.Gap69
#print axioms OMA.Gap69.actual_fermat_pair
#print axioms OMA.Gap69.two_remaining_intervals
#print axioms OMA.Gap69.excludes_seven_of_five_checks
