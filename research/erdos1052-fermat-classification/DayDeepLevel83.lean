import DayUnknownLevel83
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level83
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^83)=2^83) (only : Only n 3) : False := by
  have m246947940268608417020015902258307792897 := member h (two_member h) OMA.WidePathPrimes.p246947940268608417020015902258307792897 (by decide) (seed (r:=246947940268608417020015902258307792897) level (by decide +kernel))
  have m957162559180652779147348458365534081 := member h m246947940268608417020015902258307792897 OMA.WidePathPrimes.p957162559180652779147348458365534081 (by decide) (show 957162559180652779147348458365534081∣component n 246947940268608417020015902258307792897 by rw [simple_at h only m246947940268608417020015902258307792897 (by decide) (by decide)]; decide)
  have m952763275464931388729 := member h m957162559180652779147348458365534081 OMA.ExtraFactorPrimes.p952763275464931388729 (by decide) (show 952763275464931388729∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have div952763275464931388729 : 31^2∣component n 952763275464931388729 := by rw [simple_at h only m952763275464931388729 (by decide) (by decide)]; decide
  exact (by decide : 31≠3) (only 31 OMA.FermatPathPrimes.p31 (by decide) (square h m952763275464931388729 OMA.FermatPathPrimes.p31 (by decide) div952763275464931388729))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^83)=2^83) (only : Only n z) : z∈({246947940268608417020015902258307792897} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level83.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level83
#print axioms OMA.FermatPaths.DeepTable.Level83.candidates
