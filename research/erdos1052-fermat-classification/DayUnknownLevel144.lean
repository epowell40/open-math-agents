import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level144
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^144)=2^144) (only : Only n 3) : 4≤n.factorization 3 := by
  have m3032901347000164747248857685080177164813336577 := member h (two_member h) OMA.WidePathPrimes.p3032901347000164747248857685080177164813336577 (by decide) (seed (r:=3032901347000164747248857685080177164813336577) level (by decide +kernel))
  have m11 := member h m3032901347000164747248857685080177164813336577 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 3032901347000164747248857685080177164813336577 by rw [simple_at h only m3032901347000164747248857685080177164813336577 (by decide) (by decide)]; decide)
  have m167 := member h m3032901347000164747248857685080177164813336577 OMA.FermatPathPrimes.p167 (by decide) (show 167∣component n 3032901347000164747248857685080177164813336577 by rw [simple_at h only m3032901347000164747248857685080177164813336577 (by decide) (by decide)]; decide)
  have m749423 := member h m3032901347000164747248857685080177164813336577 OMA.ExtraFactorPrimes.p749423 (by decide) (show 749423∣component n 3032901347000164747248857685080177164813336577 by rw [simple_at h only m3032901347000164747248857685080177164813336577 (by decide) (by decide)]; decide)
  have inside : ∀p∈({11,167,749423,3032901347000164747248857685080177164813336577} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl
    · exact ⟨m11,by decide⟩
    · exact ⟨m167,by decide⟩
    · exact ⟨m749423,by decide⟩
    · exact ⟨m3032901347000164747248857685080177164813336577,by decide⟩
  exact charged (c:=4) h only ({11,167,749423,3032901347000164747248857685080177164813336577} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level144
#print axioms OMA.FermatPaths.UnknownPrime.Level144.three_cost
