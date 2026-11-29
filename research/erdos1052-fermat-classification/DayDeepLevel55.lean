import DayUnknownLevel55
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level55
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^55)=2^55) (only : Only n 3) : False := by
  have m4179340454199820289 := member h (two_member h) OMA.WidePathPrimes.p4179340454199820289 (by decide) (seed (r:=4179340454199820289) level (by decide +kernel))
  have m11299 := member h m4179340454199820289 OMA.ExtraFactorPrimes.p11299 (by decide) (show 11299∣component n 4179340454199820289 by rw [simple_at h only m4179340454199820289 (by decide) (by decide)]; decide)
  have div11299 : 5^2∣component n 11299 := by rw [simple_at h only m11299 (by decide) (by decide)]; decide
  exact (by decide : 5≠3) (only 5 OMA.FermatPathPrimes.p5 (by decide) (square h m11299 OMA.FermatPathPrimes.p5 (by decide) div11299))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^55)=2^55) (only : Only n z) : z∈({4179340454199820289} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level55.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level55
#print axioms OMA.FermatPaths.DeepTable.Level55.candidates
