import DayUnknownLevel125
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level125
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^125)=2^125) (only : Only n 3) : False := by
  have m850705917302346158658436518579420528641 := member h (two_member h) OMA.WidePathPrimes.p850705917302346158658436518579420528641 (by decide) (seed (r:=850705917302346158658436518579420528641) level (by decide +kernel))
  have m3588000107 := member h m850705917302346158658436518579420528641 OMA.ExtraFactorPrimes.p3588000107 (by decide) (show 3588000107∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have div3588000107 : 7^2∣component n 3588000107 := by rw [simple_at h only m3588000107 (by decide) (by decide)]; decide
  exact (by decide : 7≠3) (only 7 OMA.FermatPathPrimes.p7 (by decide) (square h m3588000107 OMA.FermatPathPrimes.p7 (by decide) div3588000107))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^125)=2^125) (only : Only n z) : z∈({850705917302346158658436518579420528641} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level125.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (no3 h level only)
  · decide

end OMA.FermatPaths.DeepTable.Level125
#print axioms OMA.FermatPaths.DeepTable.Level125.candidates
