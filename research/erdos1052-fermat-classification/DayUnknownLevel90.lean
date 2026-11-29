import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level90
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem excludes23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^90)=2^90) (only : Only n 23) : False := by
  have m985016348367230226078056532654006730753 := member h (two_member h) OMA.WidePathPrimes.p985016348367230226078056532654006730753 (by decide) (seed (r:=985016348367230226078056532654006730753) level (by decide +kernel))
  have m1103 := member h m985016348367230226078056532654006730753 OMA.SparsePowerPrimes.p1103 (by decide) (show 1103∣component n 985016348367230226078056532654006730753 by rw [simple_at h only m985016348367230226078056532654006730753 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤90) level (by decide) (by decide) m1103 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^90)=2^90) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level90.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  exact False.elim (excludes23 h level only)

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^90)=2^90) :
    ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (refined h level only)

end OMA.FermatPaths.UnknownPrime.Level90
#print axioms OMA.FermatPaths.UnknownPrime.Level90.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level90.two_repeats
