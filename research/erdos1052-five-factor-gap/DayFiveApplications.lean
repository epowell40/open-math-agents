import DayFastResult
import DaySharp51
import DayThreeViaFive
import ExtendedSevenBases

namespace OMA.FiveGap51
open scoped BigOperators

theorem exponent51 : gapAt 51 := by
  intro P pr base ledger strict
  simpa only [Nat.mul_assoc] using (OMA.FiveFactorGap.Search.sharp_upper pr base ledger strict)

/-- The first exponent that works for every admissible prime set is 51. -/
theorem sharp_exponent (e : ℕ) : gapAt e ↔ 51 ≤ e := optimal_of_bound exponent51 e

/-- The independent five-factor gap proof also excludes odd multiples of three. -/
theorem no_odd_multiple_of_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ¬ ∃ k, Odd k ∧ padicValNat 2 n=3*k := by
  have lo := OMA.SmallSevenExponents.unitary_exponent h onlyThree seven
  apply OMA.OddThreeViaFive.exclude _ h onlyThree seven (by omega)
  intro P pr base ledger strict
  exact OMA.FiveFactorGap.Search.sharp_upper pr base ledger strict
end OMA.FiveGap51

#print axioms OMA.FiveGap51.sharp_exponent
#print axioms OMA.FiveGap51.no_odd_multiple_of_three
