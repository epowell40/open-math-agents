import DayUnknownLevel117
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level117
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^117)=2^117) (only : Only n 3) : False := by
  have m9304595970494411110326649421962412033 := member h (two_member h) OMA.WidePathPrimes.p9304595970494411110326649421962412033 (by decide) (seed (r:=9304595970494411110326649421962412033) level (by decide +kernel))
  have m490710251460534650994457 := member h m9304595970494411110326649421962412033 OMA.ExtraFactorPrimes.p490710251460534650994457 (by decide) (show 490710251460534650994457∣component n 9304595970494411110326649421962412033 by rw [simple_at h only m9304595970494411110326649421962412033 (by decide) (by decide)]; decide)
  have m1447070389378349693 := member h m490710251460534650994457 OMA.ExtraFactorPrimes.p1447070389378349693 (by decide) (show 1447070389378349693∣component n 490710251460534650994457 by rw [simple_at h only m490710251460534650994457 (by decide) (by decide)]; decide)
  have m1104377 := member h m1447070389378349693 OMA.ExtraFactorPrimes.p1104377 (by decide) (show 1104377∣component n 1447070389378349693 by rw [simple_at h only m1447070389378349693 (by decide) (by decide)]; decide)
  have m577 := member h m1104377 OMA.SevenMultPrimes.p577 (by decide) (show 577∣component n 1104377 by rw [simple_at h only m1104377 (by decide) (by decide)]; decide)
  have div577 : 17^2∣component n 577 := by rw [simple_at h only m577 (by decide) (by decide)]; decide
  exact (by decide : 17≠3) (only 17 OMA.FermatPathPrimes.p17 (by decide) (square h m577 OMA.FermatPathPrimes.p17 (by decide) div577))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^117)=2^117) (only : Only n z) : z∈({9304595970494411110326649421962412033} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level117.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level117
#print axioms OMA.FermatPaths.DeepTable.Level117.candidates
