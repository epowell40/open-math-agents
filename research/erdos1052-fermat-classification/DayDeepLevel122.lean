import DayUnknownLevel122
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level122
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^122)=2^122) (only : Only n 3) : False := by
  have m111331351706159727817280425663664652445286401 := member h (two_member h) OMA.WidePathPrimes.p111331351706159727817280425663664652445286401 (by decide) (seed (r:=111331351706159727817280425663664652445286401) level (by decide +kernel))
  have m173023 := member h m111331351706159727817280425663664652445286401 OMA.ExtraFactorPrimes.p173023 (by decide) (show 173023∣component n 111331351706159727817280425663664652445286401 by rw [simple_at h only m111331351706159727817280425663664652445286401 (by decide) (by decide)]; decide)
  have m5407 := member h m173023 OMA.ExtraFactorPrimes.p5407 (by decide) (show 5407∣component n 173023 by rw [simple_at h only m173023 (by decide) (by decide)]; decide)
  have div5407 : 13^2∣component n 5407 := by rw [simple_at h only m5407 (by decide) (by decide)]; decide
  exact (by decide : 13≠3) (only 13 OMA.FermatPathPrimes.p13 (by decide) (square h m5407 OMA.FermatPathPrimes.p13 (by decide) div5407))

theorem no197 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^122)=2^122) (only : Only n 197) : False := by
  have m111331351706159727817280425663664652445286401 := member h (two_member h) OMA.WidePathPrimes.p111331351706159727817280425663664652445286401 (by decide) (seed (r:=111331351706159727817280425663664652445286401) level (by decide +kernel))
  have m173023 := member h m111331351706159727817280425663664652445286401 OMA.ExtraFactorPrimes.p173023 (by decide) (show 173023∣component n 111331351706159727817280425663664652445286401 by rw [simple_at h only m111331351706159727817280425663664652445286401 (by decide) (by decide)]; decide)
  have m5407 := member h m173023 OMA.ExtraFactorPrimes.p5407 (by decide) (show 5407∣component n 173023 by rw [simple_at h only m173023 (by decide) (by decide)]; decide)
  have div5407 : 13^2∣component n 5407 := by rw [simple_at h only m5407 (by decide) (by decide)]; decide
  exact (by decide : 13≠197) (only 13 OMA.FermatPathPrimes.p13 (by decide) (square h m5407 OMA.FermatPathPrimes.p13 (by decide) div5407))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^122)=2^122) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level122.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · exact False.elim (no197 h level only)

end OMA.FermatPaths.DeepTable.Level122
#print axioms OMA.FermatPaths.DeepTable.Level122.candidates
