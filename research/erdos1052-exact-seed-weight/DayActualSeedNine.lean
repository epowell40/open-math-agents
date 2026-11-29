import DayUniqueLedger
import DayPriorThreeSeeds
import DayFermatSeedNineFinal

namespace OMA.SeedBudgets
open scoped BigOperators

theorem actual_seed_ledger {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (high : 1048576∣padicValNat 2 n) :
    (Exceptional (padicValNat 2 n)).card=1 ∧
    (∏r∈Exceptional (padicValNat 2 n), (r+1)).factorization 3=1 :=
  exact_seed_ledger h onlyThree seven high (ThreeSeedExclusion.impossible h onlyThree seven high)
    (@one_three_in_successor)

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.actual_seed_ledger
