import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level73
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem excludes7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^73)=2^73) (only : Only n 7) : False := by
  have m188894659314785808547841 := member h (two_member h) OMA.WidePathPrimes.p188894659314785808547841 (by decide) (seed (r:=188894659314785808547841) level (by decide +kernel))
  have m10223 := member h m188894659314785808547841 OMA.ExtraFactorPrimes.p10223 (by decide) (show 10223∣component n 188894659314785808547841 by rw [simple_at h only m188894659314785808547841 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤73) level (by decide) (by decide) m10223 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^73)=2^73) (only : Only n z) : z∈({188894659314785808547841} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level73.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (excludes7 h level only)
  · decide

end OMA.FermatPaths.UnknownPrime.Level73
#print axioms OMA.FermatPaths.UnknownPrime.Level73.refined
