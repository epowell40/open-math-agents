import DayUnknownLevel205
import DayExtraFactorPrimes

/-! Extended fixed-prime paths for one Fermat level. -/
namespace OMA.FermatPaths.DeepTable.Level205
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem no3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^205)=2^205) (only : Only n 3) : False := by
  have m47905779865361936656012887182939964920375512098173614759150973091841 := member h (two_member h) OMA.WidePathPrimes.p47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (seed (r:=47905779865361936656012887182939964920375512098173614759150973091841) level (by decide +kernel))
  have m99467917 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.ExtraFactorPrimes.p99467917 (by decide) (show 99467917∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m265957 := member h m99467917 OMA.ExtraFactorPrimes.p265957 (by decide) (show 265957∣component n 99467917 by rw [simple_at h only m99467917 (by decide) (by decide)]; decide)
  have div265957 : 11^2∣component n 265957 := by rw [simple_at h only m265957 (by decide) (by decide)]; decide
  exact (by decide : 11≠3) (only 11 OMA.FermatPathPrimes.p11 (by decide) (square h m265957 OMA.FermatPathPrimes.p11 (by decide) div265957))

theorem candidates {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^205)=2^205) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level205.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  exact False.elim (no3 h level only)

end OMA.FermatPaths.DeepTable.Level205
#print axioms OMA.FermatPaths.DeepTable.Level205.candidates
