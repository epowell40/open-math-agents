import DayNine
import DayFourP061
import ExtendedSevenBases

/-! The six-factor reduction of @nocluetoday supplies the balance identity.
The finite-exponent work supplies the lower bound used here. -/
namespace OMA.OddNineViaFour

theorem no_odd_multiple_of_nine {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7) :
    ¬ ∃ k, Odd k ∧ padicValNat 2 n = 9*k := by
  have gap : FourGap := by
    intro P pr base ledger strict
    exact OMA.FourFactorGap.Search.sharp_upper pr base ledger strict
  have lo := OMA.SmallSevenExponents.unitary_exponent perfect onlyThree exp
  exact exclude gap perfect onlyThree exp (by omega)

end OMA.OddNineViaFour
#print axioms OMA.OddNineViaFour.no_odd_multiple_of_nine
