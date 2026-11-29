import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level122
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^122)=2^122) (only : Only n 3) : 4≤n.factorization 3 := by
  have m111331351706159727817280425663664652445286401 := member h (two_member h) OMA.WidePathPrimes.p111331351706159727817280425663664652445286401 (by decide) (seed (r:=111331351706159727817280425663664652445286401) level (by decide +kernel))
  have m197 := member h m111331351706159727817280425663664652445286401 OMA.FermatPathPrimes.p197 (by decide) (show 197∣component n 111331351706159727817280425663664652445286401 by rw [simple_at h only m111331351706159727817280425663664652445286401 (by decide) (by decide)]; decide)
  have m11 := member h m197 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 197 by rw [simple_at h only m197 (by decide) (by decide)]; decide)
  have inside : ∀p∈({11,197} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact ⟨m11,by decide⟩
    · exact ⟨m197,by decide⟩
  have outside : ∀p∈({11,197} : Finset ℕ),¬p∣Nat.fermatNumber 122 := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
  exact charged_extra (c:=3) h only (by decide : 2≤122) level ({11,197} : Finset ℕ) inside (by decide +kernel) outside


end OMA.FermatPaths.UnknownPrime.Level122
#print axioms OMA.FermatPaths.UnknownPrime.Level122.three_cost
