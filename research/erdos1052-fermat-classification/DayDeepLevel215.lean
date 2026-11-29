import DayUnknownLevel215
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level215
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^215)=2^215) (only : Only n 3) : False := by
  have m6763365995538079644113691573900682504384080816814065022974359599316993 := member h (two_member h) OMA.WidePathPrimes.p6763365995538079644113691573900682504384080816814065022974359599316993 (by decide) (seed (r:=6763365995538079644113691573900682504384080816814065022974359599316993) level (by decide +kernel))
  have m375742555307671091339649531883371250243560045378559167943019977739833 := member h m6763365995538079644113691573900682504384080816814065022974359599316993 OMA.ExtraFactorPrimes.p375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (show 375742555307671091339649531883371250243560045378559167943019977739833∣component n 6763365995538079644113691573900682504384080816814065022974359599316993 by rw [simple_at h only m6763365995538079644113691573900682504384080816814065022974359599316993 (by decide) (by decide)]; decide)
  have m31256377 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.ExtraFactorPrimes.p31256377 (by decide) (show 31256377∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have m3637 := member h m31256377 OMA.WidePathPrimes.p3637 (by decide) (show 3637∣component n 31256377 by rw [simple_at h only m31256377 (by decide) (by decide)]; decide)
  have m101 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.FermatPathPrimes.p101 (by decide) (show 101∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have div3637 : 17∣component n 3637 := by rw [simple_at h only m3637 (by decide) (by decide)]; decide
  have div101 : 17∣component n 101 := by rw [simple_at h only m101 (by decide) (by decide)]; decide
  exact (by decide : 17≠3) (only 17 OMA.FermatPathPrimes.p17 (by decide) (collision h m3637 m101 (by decide) OMA.FermatPathPrimes.p17 (by decide) div3637 div101))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^215)=2^215) (only : Only n z) : z∈({6763365995538079644113691573900682504384080816814065022974359599316993} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level215.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level215
#print axioms OMA.FermatPaths.DeepTable.Level215.candidates
