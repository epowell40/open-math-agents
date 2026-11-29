import DayUnknownLevel107
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level107
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^107)=2^107) (only : Only n 3) : False := by
  have m3346902437331832346018436558958369334886401 := member h (two_member h) OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 (by decide) (seed (r:=3346902437331832346018436558958369334886401) level (by decide +kernel))
  have m6703 := member h m3346902437331832346018436558958369334886401 OMA.ExtraFactorPrimes.p6703 (by decide) (show 6703∣component n 3346902437331832346018436558958369334886401 by rw [simple_at h only m3346902437331832346018436558958369334886401 (by decide) (by decide)]; decide)
  have m419 := member h m6703 OMA.FermatPathPrimes.p419 (by decide) (show 419∣component n 6703 by rw [simple_at h only m6703 (by decide) (by decide)]; decide)
  have div419 : 7∣component n 419 := by rw [simple_at h only m419 (by decide) (by decide)]; decide
  have div3346902437331832346018436558958369334886401 : 7∣component n 3346902437331832346018436558958369334886401 := by rw [simple_at h only m3346902437331832346018436558958369334886401 (by decide) (by decide)]; decide
  exact (by decide : 7≠3) (only 7 OMA.FermatPathPrimes.p7 (by decide) (collision h m419 m3346902437331832346018436558958369334886401 (by decide) OMA.FermatPathPrimes.p7 (by decide) div419 div3346902437331832346018436558958369334886401))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^107)=2^107) (only : Only n z) : z∈({3346902437331832346018436558958369334886401} : Finset ℕ) := by
  have hz := OMA.FermatPaths.UnknownPrime.Level107.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level107
#print axioms OMA.FermatPaths.DeepTable.Level107.candidates
