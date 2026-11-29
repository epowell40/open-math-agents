import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level116
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem excludes29 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^116)=2^116) (only : Only n 29) : False := by
  have m4563438810603420826872624280490561141381005313 := member h (two_member h) OMA.WidePathPrimes.p4563438810603420826872624280490561141381005313 (by decide) (seed (r:=4563438810603420826872624280490561141381005313) level (by decide +kernel))
  have m2060752872559096859090904574520139703 := member h m4563438810603420826872624280490561141381005313 OMA.ExtraFactorPrimes.p2060752872559096859090904574520139703 (by decide) (show 2060752872559096859090904574520139703∣component n 4563438810603420826872624280490561141381005313 by rw [simple_at h only m4563438810603420826872624280490561141381005313 (by decide) (by decide)]; decide)
  have m294766169 := member h m2060752872559096859090904574520139703 OMA.ExtraFactorPrimes.p294766169 (by decide) (show 294766169∣component n 2060752872559096859090904574520139703 by rw [simple_at h only m2060752872559096859090904574520139703 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤116) level (by decide) (by decide) m294766169 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^116)=2^116) (only : Only n z) : z∈({4563438810603420826872624280490561141381005313} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level116.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (excludes29 h level only)
  · decide

end OMA.FermatPaths.UnknownPrime.Level116
#print axioms OMA.FermatPaths.UnknownPrime.Level116.refined
