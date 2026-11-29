import DayUnknownLevel144
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level144
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^144)=2^144) (only : Only n 3) : False := by
  have m3032901347000164747248857685080177164813336577 := member h (two_member h) OMA.WidePathPrimes.p3032901347000164747248857685080177164813336577 (by decide) (seed (r:=3032901347000164747248857685080177164813336577) level (by decide +kernel))
  have m749423 := member h m3032901347000164747248857685080177164813336577 OMA.ExtraFactorPrimes.p749423 (by decide) (show 749423∣component n 3032901347000164747248857685080177164813336577 by rw [simple_at h only m3032901347000164747248857685080177164813336577 (by decide) (by decide)]; decide)
  have m13 := member h m749423 OMA.FermatPathPrimes.p13 (by decide) (show 13∣component n 749423 by rw [simple_at h only m749423 (by decide) (by decide)]; decide)
  have m167 := member h m3032901347000164747248857685080177164813336577 OMA.FermatPathPrimes.p167 (by decide) (show 167∣component n 3032901347000164747248857685080177164813336577 by rw [simple_at h only m3032901347000164747248857685080177164813336577 (by decide) (by decide)]; decide)
  have div13 : 7∣component n 13 := by rw [simple_at h only m13 (by decide) (by decide)]; decide
  have div167 : 7∣component n 167 := by rw [simple_at h only m167 (by decide) (by decide)]; decide
  exact (by decide : 7≠3) (only 7 OMA.FermatPathPrimes.p7 (by decide) (collision h m13 m167 (by decide) OMA.FermatPathPrimes.p7 (by decide) div13 div167))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^144)=2^144) (only : Only n z) : z∈({3032901347000164747248857685080177164813336577} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level144.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level144
#print axioms OMA.FermatPaths.DeepTable.Level144.candidates
