import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level55
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^55)=2^55) (only : Only n 3) : 10≤n.factorization 3 := by
  have m4179340454199820289 := member h (two_member h) OMA.WidePathPrimes.p4179340454199820289 (by decide) (seed (r:=4179340454199820289) level (by decide +kernel))
  have m5 := member h m4179340454199820289 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 4179340454199820289 by rw [simple_at h only m4179340454199820289 (by decide) (by decide)]; decide)
  have m123704753 := member h m4179340454199820289 OMA.ExtraFactorPrimes.p123704753 (by decide) (show 123704753∣component n 4179340454199820289 by rw [simple_at h only m4179340454199820289 (by decide) (by decide)]; decide)
  have m11299 := member h m4179340454199820289 OMA.ExtraFactorPrimes.p11299 (by decide) (show 11299∣component n 4179340454199820289 by rw [simple_at h only m4179340454199820289 (by decide) (by decide)]; decide)
  have m113 := member h m11299 OMA.FermatPathPrimes.p113 (by decide) (show 113∣component n 11299 by rw [simple_at h only m11299 (by decide) (by decide)]; decide)
  have m109 := member h m123704753 OMA.FermatPathPrimes.p109 (by decide) (show 109∣component n 123704753 by rw [simple_at h only m123704753 (by decide) (by decide)]; decide)
  have m11 := member h m109 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 109 by rw [simple_at h only m109 (by decide) (by decide)]; decide)
  have m189151 := member h m123704753 OMA.ExtraFactorPrimes.p189151 (by decide) (show 189151∣component n 123704753 by rw [simple_at h only m123704753 (by decide) (by decide)]; decide)
  have m23 := member h m189151 OMA.FermatPathPrimes.p23 (by decide) (show 23∣component n 189151 by rw [simple_at h only m189151 (by decide) (by decide)]; decide)
  have m257 := member h m189151 OMA.FermatPathPrimes.p257 (by decide) (show 257∣component n 189151 by rw [simple_at h only m189151 (by decide) (by decide)]; decide)
  have m33223 := member h m4179340454199820289 OMA.ExtraFactorPrimes.p33223 (by decide) (show 33223∣component n 4179340454199820289 by rw [simple_at h only m4179340454199820289 (by decide) (by decide)]; decide)
  have m4153 := member h m33223 OMA.ExtraFactorPrimes.p4153 (by decide) (show 4153∣component n 33223 by rw [simple_at h only m33223 (by decide) (by decide)]; decide)
  have m67 := member h m4153 OMA.FermatPathPrimes.p67 (by decide) (show 67∣component n 4153 by rw [simple_at h only m4153 (by decide) (by decide)]; decide)
  have m17 := member h m67 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 67 by rw [simple_at h only m67 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,23,113,257,123704753,4179340454199820289} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m23,by decide⟩
    · exact ⟨m113,by decide⟩
    · exact ⟨m257,by decide⟩
    · exact ⟨m123704753,by decide⟩
    · exact ⟨m4179340454199820289,by decide⟩
  exact charged (c:=10) h only ({5,11,17,23,113,257,123704753,4179340454199820289} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level55
#print axioms OMA.FermatPaths.UnknownPrime.Level55.three_cost
