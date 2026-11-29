import DayUnknownLevel201
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level201
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^201)=2^201) (only : Only n 3) : False := by
  have m124569837190956926160012901398286924947521176078042100592562667521 := member h (two_member h) OMA.WidePathPrimes.p124569837190956926160012901398286924947521176078042100592562667521 (by decide) (seed (r:=124569837190956926160012901398286924947521176078042100592562667521) level (by decide +kernel))
  have m35677 := member h m124569837190956926160012901398286924947521176078042100592562667521 OMA.ExtraFactorPrimes.p35677 (by decide) (show 35677∣component n 124569837190956926160012901398286924947521176078042100592562667521 by rw [simple_at h only m124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide)]; decide)
  have m17839 := member h m35677 OMA.ExtraFactorPrimes.p17839 (by decide) (show 17839∣component n 35677 by rw [simple_at h only m35677 (by decide) (by decide)]; decide)
  have m683 := member h m124569837190956926160012901398286924947521176078042100592562667521 OMA.SparsePowerPrimes.p683 (by decide) (show 683∣component n 124569837190956926160012901398286924947521176078042100592562667521 by rw [simple_at h only m124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide)]; decide)
  have m19 := member h m683 OMA.FermatPathPrimes.p19 (by decide) (show 19∣component n 683 by rw [simple_at h only m683 (by decide) (by decide)]; decide)
  have div17839 : 5∣component n 17839 := by rw [simple_at h only m17839 (by decide) (by decide)]; decide
  have div19 : 5∣component n 19 := by rw [simple_at h only m19 (by decide) (by decide)]; decide
  exact (by decide : 5≠3) (only 5 OMA.FermatPathPrimes.p5 (by decide) (collision h m17839 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) div17839 div19))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^201)=2^201) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.UnknownPrime.Level201.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  exact False.elim (no3 h level only)

end OMA.FermatPaths.DeepTable.Level201
#print axioms OMA.FermatPaths.DeepTable.Level201.candidates
