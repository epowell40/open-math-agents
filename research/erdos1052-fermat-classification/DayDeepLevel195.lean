import DayUnknownLevel195
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level195
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^195)=2^195) (only : Only n 3) : False := by
  have m9761213910603494986281795830720869047027739722070601061612088452553113601 := member h (two_member h) OMA.WidePathPrimes.p9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (seed (r:=9761213910603494986281795830720869047027739722070601061612088452553113601) level (by decide +kernel))
  have m706067701 := member h m9761213910603494986281795830720869047027739722070601061612088452553113601 OMA.ExtraFactorPrimes.p706067701 (by decide) (show 706067701∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 by rw [simple_at h only m9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide)]; decide)
  have m18580729 := member h m706067701 OMA.ExtraFactorPrimes.p18580729 (by decide) (show 18580729∣component n 706067701 by rw [simple_at h only m706067701 (by decide) (by decide)]; decide)
  have m6173 := member h m18580729 OMA.ExtraFactorPrimes.p6173 (by decide) (show 6173∣component n 18580729 by rw [simple_at h only m18580729 (by decide) (by decide)]; decide)
  have div6173 : 7^2∣component n 6173 := by rw [simple_at h only m6173 (by decide) (by decide)]; decide
  exact (by decide : 7≠3) (only 7 OMA.FermatPathPrimes.p7 (by decide) (square h m6173 OMA.FermatPathPrimes.p7 (by decide) div6173))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^195)=2^195) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.UnknownPrime.Level195.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  exact False.elim (no3 h level only)

end OMA.FermatPaths.DeepTable.Level195
#print axioms OMA.FermatPaths.DeepTable.Level195.candidates
