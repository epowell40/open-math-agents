import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level205
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^205)=2^205) (only : Only n 3) : 22≤n.factorization 3 := by
  have m47905779865361936656012887182939964920375512098173614759150973091841 := member h (two_member h) OMA.WidePathPrimes.p47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (seed (r:=47905779865361936656012887182939964920375512098173614759150973091841) level (by decide +kernel))
  have m89 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.FermatPathPrimes.p89 (by decide) (show 89∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m317 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.SevenMultPrimes.p317 (by decide) (show 317∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m2382409691 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.ExtraFactorPrimes.p2382409691 (by decide) (show 2382409691∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m3582689572343128203595099051943421148864035011 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.ExtraFactorPrimes.p3582689572343128203595099051943421148864035011 (by decide) (show 3582689572343128203595099051943421148864035011∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m5 := member h m89 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 89 by rw [simple_at h only m89 (by decide) (by decide)]; decide)
  have m53 := member h m317 OMA.FermatPathPrimes.p53 (by decide) (show 53∣component n 317 by rw [simple_at h only m317 (by decide) (by decide)]; decide)
  have m99467917 := member h m47905779865361936656012887182939964920375512098173614759150973091841 OMA.ExtraFactorPrimes.p99467917 (by decide) (show 99467917∣component n 47905779865361936656012887182939964920375512098173614759150973091841 by rw [simple_at h only m47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide)]; decide)
  have m11 := member h m99467917 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 99467917 by rw [simple_at h only m99467917 (by decide) (by decide)]; decide)
  have m17 := member h m99467917 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 99467917 by rw [simple_at h only m99467917 (by decide) (by decide)]; decide)
  have m7033652893300524190156938951208607496533 := member h m3582689572343128203595099051943421148864035011 OMA.ExtraFactorPrimes.p7033652893300524190156938951208607496533 (by decide) (show 7033652893300524190156938951208607496533∣component n 3582689572343128203595099051943421148864035011 by rw [simple_at h only m3582689572343128203595099051943421148864035011 (by decide) (by decide)]; decide)
  have m8527 := member h m2382409691 OMA.ExtraFactorPrimes.p8527 (by decide) (show 8527∣component n 2382409691 by rw [simple_at h only m2382409691 (by decide) (by decide)]; decide)
  have m41 := member h m8527 OMA.FermatPathPrimes.p41 (by decide) (show 41∣component n 8527 by rw [simple_at h only m8527 (by decide) (by decide)]; decide)
  have m1847 := member h m7033652893300524190156938951208607496533 OMA.ExtraFactorPrimes.p1847 (by decide) (show 1847∣component n 7033652893300524190156938951208607496533 by rw [simple_at h only m7033652893300524190156938951208607496533 (by decide) (by decide)]; decide)
  have m14149 := member h m3582689572343128203595099051943421148864035011 OMA.ExtraFactorPrimes.p14149 (by decide) (show 14149∣component n 3582689572343128203595099051943421148864035011 by rw [simple_at h only m3582689572343128203595099051943421148864035011 (by decide) (by decide)]; decide)
  have m283 := member h m14149 OMA.SparsePowerPrimes.p283 (by decide) (show 283∣component n 14149 by rw [simple_at h only m14149 (by decide) (by decide)]; decide)
  have m71 := member h m283 OMA.FermatPathPrimes.p71 (by decide) (show 71∣component n 283 by rw [simple_at h only m283 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,41,53,71,89,317,1847,2382409691,7033652893300524190156938951208607496533,3582689572343128203595099051943421148864035011} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m41,by decide⟩
    · exact ⟨m53,by decide⟩
    · exact ⟨m71,by decide⟩
    · exact ⟨m89,by decide⟩
    · exact ⟨m317,by decide⟩
    · exact ⟨m1847,by decide⟩
    · exact ⟨m2382409691,by decide⟩
    · exact ⟨m7033652893300524190156938951208607496533,by decide⟩
    · exact ⟨m3582689572343128203595099051943421148864035011,by decide⟩
  have outside : ∀p∈({5,11,17,41,53,71,89,317,1847,2382409691,7033652893300524190156938951208607496533,3582689572343128203595099051943421148864035011} : Finset ℕ),¬p∣Nat.fermatNumber 205 := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
  exact charged_extra (c:=21) h only (by decide : 2≤205) level ({5,11,17,41,53,71,89,317,1847,2382409691,7033652893300524190156938951208607496533,3582689572343128203595099051943421148864035011} : Finset ℕ) inside (by decide +kernel) outside


end OMA.FermatPaths.UnknownPrime.Level205
#print axioms OMA.FermatPaths.UnknownPrime.Level205.three_cost
