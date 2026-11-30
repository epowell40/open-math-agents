import NightFamiliesOfRange
import NightNineteenResult
import BinaryExponent21Result

/-! The verified exclusions at 19 and 21 remove both exceptional cases
from the large-exponent search. -/
namespace OMA.PerfectRecovery
theorem upper_range_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (high : 16≤n.factorization 2) (no17 : n.factorization 2≠17) : inFamilies (powerfulPart n) :=
  families_of_range h high no17 (OMA.BinaryDemand.no_nineteen h) (OMA.BinaryDemand.no_exponent_21 h)
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.upper_range_families
