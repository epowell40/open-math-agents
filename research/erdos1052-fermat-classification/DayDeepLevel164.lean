import DayUnknownLevel164
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level164
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^164)=2^164) (only : Only n 3) : False := by
  have m343390041044181900054983258125842173093877961821829176754177 := member h (two_member h) OMA.WidePathPrimes.p343390041044181900054983258125842173093877961821829176754177 (by decide) (seed (r:=343390041044181900054983258125842173093877961821829176754177) level (by decide +kernel))
  have m19489 := member h m343390041044181900054983258125842173093877961821829176754177 OMA.ExtraFactorPrimes.p19489 (by decide) (show 19489∣component n 343390041044181900054983258125842173093877961821829176754177 by rw [simple_at h only m343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide)]; decide)
  have m1949 := member h m19489 OMA.ExtraFactorPrimes.p1949 (by decide) (show 1949∣component n 19489 by rw [simple_at h only m19489 (by decide) (by decide)]; decide)
  have div1949 : 5^2∣component n 1949 := by rw [simple_at h only m1949 (by decide) (by decide)]; decide
  exact (by decide : 5≠3) (only 5 OMA.FermatPathPrimes.p5 (by decide) (square h m1949 OMA.FermatPathPrimes.p5 (by decide) div1949))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^164)=2^164) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.UnknownPrime.Level164.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  exact False.elim (no3 h level only)

end OMA.FermatPaths.DeepTable.Level164
#print axioms OMA.FermatPaths.DeepTable.Level164.candidates
