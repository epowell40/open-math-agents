import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level71
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^71)=2^71) (only : Only n 3) : 17≤n.factorization 3 := by
  have m6450752615599935361908737 := member h (two_member h) OMA.WidePathPrimes.p6450752615599935361908737 (by decide) (seed (r:=6450752615599935361908737) level (by decide +kernel))
  have m5435519 := member h m6450752615599935361908737 OMA.ExtraFactorPrimes.p5435519 (by decide) (show 5435519∣component n 6450752615599935361908737 by rw [simple_at h only m6450752615599935361908737 (by decide) (by decide)]; decide)
  have m75041453 := member h m6450752615599935361908737 OMA.ExtraFactorPrimes.p75041453 (by decide) (show 75041453∣component n 6450752615599935361908737 by rw [simple_at h only m6450752615599935361908737 (by decide) (by decide)]; decide)
  have m19 := member h m6450752615599935361908737 OMA.FermatPathPrimes.p19 (by decide) (show 19∣component n 6450752615599935361908737 by rw [simple_at h only m6450752615599935361908737 (by decide) (by decide)]; decide)
  have m5 := member h m19 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 19 by rw [simple_at h only m19 (by decide) (by decide)]; decide)
  have m46242577 := member h m6450752615599935361908737 OMA.ExtraFactorPrimes.p46242577 (by decide) (show 46242577∣component n 6450752615599935361908737 by rw [simple_at h only m6450752615599935361908737 (by decide) (by decide)]; decide)
  have m233 := member h m46242577 OMA.SparsePowerPrimes.p233 (by decide) (show 233∣component n 46242577 by rw [simple_at h only m46242577 (by decide) (by decide)]; decide)
  have m99233 := member h m46242577 OMA.ExtraFactorPrimes.p99233 (by decide) (show 99233∣component n 46242577 by rw [simple_at h only m46242577 (by decide) (by decide)]; decide)
  have m149 := member h m5435519 OMA.FermatPathPrimes.p149 (by decide) (show 149∣component n 5435519 by rw [simple_at h only m5435519 (by decide) (by decide)]; decide)
  have m107 := member h m75041453 OMA.FermatPathPrimes.p107 (by decide) (show 107∣component n 75041453 by rw [simple_at h only m75041453 (by decide) (by decide)]; decide)
  have m179 := member h m75041453 OMA.FermatPathPrimes.p179 (by decide) (show 179∣component n 75041453 by rw [simple_at h only m75041453 (by decide) (by decide)]; decide)
  have m653 := member h m75041453 OMA.FermatPathPrimes.p653 (by decide) (show 653∣component n 75041453 by rw [simple_at h only m75041453 (by decide) (by decide)]; decide)
  have m109 := member h m653 OMA.FermatPathPrimes.p109 (by decide) (show 109∣component n 653 by rw [simple_at h only m653 (by decide) (by decide)]; decide)
  have m11 := member h m109 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 109 by rw [simple_at h only m109 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,107,149,179,233,653,99233,5435519,75041453,6450752615599935361908737} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m107,by decide⟩
    · exact ⟨m149,by decide⟩
    · exact ⟨m179,by decide⟩
    · exact ⟨m233,by decide⟩
    · exact ⟨m653,by decide⟩
    · exact ⟨m99233,by decide⟩
    · exact ⟨m5435519,by decide⟩
    · exact ⟨m75041453,by decide⟩
    · exact ⟨m6450752615599935361908737,by decide⟩
  exact charged (c:=17) h only ({5,11,107,149,179,233,653,99233,5435519,75041453,6450752615599935361908737} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level71
#print axioms OMA.FermatPaths.UnknownPrime.Level71.three_cost
