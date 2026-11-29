import DayUnknownLevel71
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level71
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^71)=2^71) (only : Only n 3) : False := by
  have m6450752615599935361908737 := member h (two_member h) OMA.WidePathPrimes.p6450752615599935361908737 (by decide) (seed (r:=6450752615599935361908737) level (by decide +kernel))
  have m5435519 := member h m6450752615599935361908737 OMA.ExtraFactorPrimes.p5435519 (by decide) (show 5435519∣component n 6450752615599935361908737 by rw [simple_at h only m6450752615599935361908737 (by decide) (by decide)]; decide)
  have m149 := member h m5435519 OMA.FermatPathPrimes.p149 (by decide) (show 149∣component n 5435519 by rw [simple_at h only m5435519 (by decide) (by decide)]; decide)
  have div149 : 5^2∣component n 149 := by rw [simple_at h only m149 (by decide) (by decide)]; decide
  exact (by decide : 5≠3) (only 5 OMA.FermatPathPrimes.p5 (by decide) (square h m149 OMA.FermatPathPrimes.p5 (by decide) div149))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^71)=2^71) (only : Only n z) : z∈({6450752615599935361908737} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level71.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level71
#print axioms OMA.FermatPaths.DeepTable.Level71.candidates
