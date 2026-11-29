import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level215
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^215)=2^215) (only : Only n 3) : 16≤n.factorization 3 := by
  have m6763365995538079644113691573900682504384080816814065022974359599316993 := member h (two_member h) OMA.WidePathPrimes.p6763365995538079644113691573900682504384080816814065022974359599316993 (by decide) (seed (r:=6763365995538079644113691573900682504384080816814065022974359599316993) level (by decide +kernel))
  have m375742555307671091339649531883371250243560045378559167943019977739833 := member h m6763365995538079644113691573900682504384080816814065022974359599316993 OMA.ExtraFactorPrimes.p375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (show 375742555307671091339649531883371250243560045378559167943019977739833∣component n 6763365995538079644113691573900682504384080816814065022974359599316993 by rw [simple_at h only m6763365995538079644113691573900682504384080816814065022974359599316993 (by decide) (by decide)]; decide)
  have m101 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.FermatPathPrimes.p101 (by decide) (show 101∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have m2297 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.SevenMultPrimes.p2297 (by decide) (show 2297∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have m176327843 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.ExtraFactorPrimes.p176327843 (by decide) (show 176327843∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have m17 := member h m101 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 101 by rw [simple_at h only m101 (by decide) (by decide)]; decide)
  have m383 := member h m2297 OMA.ExtraFactorPrimes.p383 (by decide) (show 383∣component n 2297 by rw [simple_at h only m2297 (by decide) (by decide)]; decide)
  have m11 := member h m176327843 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 176327843 by rw [simple_at h only m176327843 (by decide) (by decide)]; decide)
  have m23 := member h m176327843 OMA.FermatPathPrimes.p23 (by decide) (show 23∣component n 176327843 by rw [simple_at h only m176327843 (by decide) (by decide)]; decide)
  have m8297 := member h m176327843 OMA.ExtraFactorPrimes.p8297 (by decide) (show 8297∣component n 176327843 by rw [simple_at h only m176327843 (by decide) (by decide)]; decide)
  have m31256377 := member h m375742555307671091339649531883371250243560045378559167943019977739833 OMA.ExtraFactorPrimes.p31256377 (by decide) (show 31256377∣component n 375742555307671091339649531883371250243560045378559167943019977739833 by rw [simple_at h only m375742555307671091339649531883371250243560045378559167943019977739833 (by decide) (by decide)]; decide)
  have m3637 := member h m31256377 OMA.WidePathPrimes.p3637 (by decide) (show 3637∣component n 31256377 by rw [simple_at h only m31256377 (by decide) (by decide)]; decide)
  have m107 := member h m3637 OMA.FermatPathPrimes.p107 (by decide) (show 107∣component n 3637 by rw [simple_at h only m3637 (by decide) (by decide)]; decide)
  have m461 := member h m8297 OMA.ExtraFactorPrimes.p461 (by decide) (show 461∣component n 8297 by rw [simple_at h only m8297 (by decide) (by decide)]; decide)
  have inside : ∀p∈({11,17,23,101,107,383,461,2297,8297,176327843,6763365995538079644113691573900682504384080816814065022974359599316993} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m23,by decide⟩
    · exact ⟨m101,by decide⟩
    · exact ⟨m107,by decide⟩
    · exact ⟨m383,by decide⟩
    · exact ⟨m461,by decide⟩
    · exact ⟨m2297,by decide⟩
    · exact ⟨m8297,by decide⟩
    · exact ⟨m176327843,by decide⟩
    · exact ⟨m6763365995538079644113691573900682504384080816814065022974359599316993,by decide⟩
  exact charged (c:=16) h only ({11,17,23,101,107,383,461,2297,8297,176327843,6763365995538079644113691573900682504384080816814065022974359599316993} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level215
#print axioms OMA.FermatPaths.UnknownPrime.Level215.three_cost
