import DayUnknownLevel178
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level178
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^178)=2^178) (only : Only n 3) : False := by
  have m479744144560996421795040836675707785358665797968769873751310337 := member h (two_member h) OMA.WidePathPrimes.p479744144560996421795040836675707785358665797968769873751310337 (by decide) (seed (r:=479744144560996421795040836675707785358665797968769873751310337) level (by decide +kernel))
  have m3476406844644901607210440845476143372164244912817172998197901 := member h m479744144560996421795040836675707785358665797968769873751310337 OMA.WidePathPrimes.p3476406844644901607210440845476143372164244912817172998197901 (by decide) (show 3476406844644901607210440845476143372164244912817172998197901∣component n 479744144560996421795040836675707785358665797968769873751310337 by rw [simple_at h only m479744144560996421795040836675707785358665797968769873751310337 (by decide) (by decide)]; decide)
  have m679319 := member h m3476406844644901607210440845476143372164244912817172998197901 OMA.ExtraFactorPrimes.p679319 (by decide) (show 679319∣component n 3476406844644901607210440845476143372164244912817172998197901 by rw [simple_at h only m3476406844644901607210440845476143372164244912817172998197901 (by decide) (by decide)]; decide)
  have m37 := member h m679319 OMA.FermatPathPrimes.p37 (by decide) (show 37∣component n 679319 by rw [simple_at h only m679319 (by decide) (by decide)]; decide)
  have m19 := member h m37 OMA.FermatPathPrimes.p19 (by decide) (show 19∣component n 37 by rw [simple_at h only m37 (by decide) (by decide)]; decide)
  have div19 : 5∣component n 19 := by rw [simple_at h only m19 (by decide) (by decide)]; decide
  have div679319 : 5∣component n 679319 := by rw [simple_at h only m679319 (by decide) (by decide)]; decide
  exact (by decide : 5≠3) (only 5 OMA.FermatPathPrimes.p5 (by decide) (collision h m19 m679319 (by decide) OMA.FermatPathPrimes.p5 (by decide) div19 div679319))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^178)=2^178) (only : Only n z) : z∈({479744144560996421795040836675707785358665797968769873751310337} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level178.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level178
#print axioms OMA.FermatPaths.DeepTable.Level178.candidates
