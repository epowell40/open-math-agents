import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level83
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^83)=2^83) (only : Only n 3) : 21≤n.factorization 3 := by
  have m246947940268608417020015902258307792897 := member h (two_member h) OMA.WidePathPrimes.p246947940268608417020015902258307792897 (by decide) (seed (r:=246947940268608417020015902258307792897) level (by decide +kernel))
  have m957162559180652779147348458365534081 := member h m246947940268608417020015902258307792897 OMA.WidePathPrimes.p957162559180652779147348458365534081 (by decide) (show 957162559180652779147348458365534081∣component n 246947940268608417020015902258307792897 by rw [simple_at h only m246947940268608417020015902258307792897 (by decide) (by decide)]; decide)
  have m43 := member h m246947940268608417020015902258307792897 OMA.FermatPathPrimes.p43 (by decide) (show 43∣component n 246947940268608417020015902258307792897 by rw [simple_at h only m246947940268608417020015902258307792897 (by decide) (by decide)]; decide)
  have m11 := member h m43 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 43 by rw [simple_at h only m43 (by decide) (by decide)]; decide)
  have m17 := member h m957162559180652779147348458365534081 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have m347 := member h m957162559180652779147348458365534081 OMA.SparsePowerPrimes.p347 (by decide) (show 347∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have m6581 := member h m957162559180652779147348458365534081 OMA.ExtraFactorPrimes.p6581 (by decide) (show 6581∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have m331769 := member h m957162559180652779147348458365534081 OMA.ExtraFactorPrimes.p331769 (by decide) (show 331769∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have m952763275464931388729 := member h m957162559180652779147348458365534081 OMA.ExtraFactorPrimes.p952763275464931388729 (by decide) (show 952763275464931388729∣component n 957162559180652779147348458365534081 by rw [simple_at h only m957162559180652779147348458365534081 (by decide) (by decide)]; decide)
  have m29 := member h m347 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 347 by rw [simple_at h only m347 (by decide) (by decide)]; decide)
  have m1097 := member h m6581 OMA.SevenMultPrimes.p1097 (by decide) (show 1097∣component n 6581 by rw [simple_at h only m6581 (by decide) (by decide)]; decide)
  have m5 := member h m331769 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 331769 by rw [simple_at h only m331769 (by decide) (by decide)]; decide)
  have m1613 := member h m952763275464931388729 OMA.ExtraFactorPrimes.p1613 (by decide) (show 1613∣component n 952763275464931388729 by rw [simple_at h only m952763275464931388729 (by decide) (by decide)]; decide)
  have m20488303507487 := member h m952763275464931388729 OMA.ExtraFactorPrimes.p20488303507487 (by decide) (show 20488303507487∣component n 952763275464931388729 by rw [simple_at h only m952763275464931388729 (by decide) (by decide)]; decide)
  have m269 := member h m1613 OMA.FermatPathPrimes.p269 (by decide) (show 269∣component n 1613 by rw [simple_at h only m1613 (by decide) (by decide)]; decide)
  have m11232622537 := member h m20488303507487 OMA.ExtraFactorPrimes.p11232622537 (by decide) (show 11232622537∣component n 20488303507487 by rw [simple_at h only m20488303507487 (by decide) (by decide)]; decide)
  have m89 := member h m11232622537 OMA.FermatPathPrimes.p89 (by decide) (show 89∣component n 11232622537 by rw [simple_at h only m11232622537 (by decide) (by decide)]; decide)
  have m63104621 := member h m11232622537 OMA.ExtraFactorPrimes.p63104621 (by decide) (show 63104621∣component n 11232622537 by rw [simple_at h only m11232622537 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,29,89,269,347,1097,1613,6581,331769,63104621,20488303507487,952763275464931388729,957162559180652779147348458365534081,246947940268608417020015902258307792897} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m29,by decide⟩
    · exact ⟨m89,by decide⟩
    · exact ⟨m269,by decide⟩
    · exact ⟨m347,by decide⟩
    · exact ⟨m1097,by decide⟩
    · exact ⟨m1613,by decide⟩
    · exact ⟨m6581,by decide⟩
    · exact ⟨m331769,by decide⟩
    · exact ⟨m63104621,by decide⟩
    · exact ⟨m20488303507487,by decide⟩
    · exact ⟨m952763275464931388729,by decide⟩
    · exact ⟨m957162559180652779147348458365534081,by decide⟩
    · exact ⟨m246947940268608417020015902258307792897,by decide⟩
  exact charged (c:=21) h only ({5,11,17,29,89,269,347,1097,1613,6581,331769,63104621,20488303507487,952763275464931388729,957162559180652779147348458365534081,246947940268608417020015902258307792897} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level83
#print axioms OMA.FermatPaths.UnknownPrime.Level83.three_cost
