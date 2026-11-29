import DayUnknownLevel62
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level62
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n 3) : False := by
  have m12857380619375557476353 := member h (two_member h) OMA.WidePathPrimes.p12857380619375557476353 (by decide) (seed (r:=12857380619375557476353) level (by decide +kernel))
  have m148287070307 := member h m12857380619375557476353 OMA.ExtraFactorPrimes.p148287070307 (by decide) (show 148287070307∣component n 12857380619375557476353 by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide)
  have div148287070307 : 13∣component n 148287070307 := by rw [simple_at h only m148287070307 (by decide) (by decide)]; decide
  have div12857380619375557476353 : 13∣component n 12857380619375557476353 := by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide
  exact (by decide : 13≠3) (only 13 OMA.FermatPathPrimes.p13 (by decide) (collision h m148287070307 m12857380619375557476353 (by decide) OMA.FermatPathPrimes.p13 (by decide) div148287070307 div12857380619375557476353))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n z) : z∈({12857380619375557476353} : Finset ℕ) := by
  have hz := OMA.FermatPaths.UnknownPrime.Level62.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level62
#print axioms OMA.FermatPaths.DeepTable.Level62.candidates
