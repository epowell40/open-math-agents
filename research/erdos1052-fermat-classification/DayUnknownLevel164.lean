import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level164
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^164)=2^164) (only : Only n 3) : 5≤n.factorization 3 := by
  have m343390041044181900054983258125842173093877961821829176754177 := member h (two_member h) OMA.WidePathPrimes.p343390041044181900054983258125842173093877961821829176754177 (by decide) (seed (r:=343390041044181900054983258125842173093877961821829176754177) level (by decide +kernel))
  have m17 := member h m343390041044181900054983258125842173093877961821829176754177 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 343390041044181900054983258125842173093877961821829176754177 by rw [simple_at h only m343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide)]; decide)
  have m19489 := member h m343390041044181900054983258125842173093877961821829176754177 OMA.ExtraFactorPrimes.p19489 (by decide) (show 19489∣component n 343390041044181900054983258125842173093877961821829176754177 by rw [simple_at h only m343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide)]; decide)
  have m5 := member h m19489 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 19489 by rw [simple_at h only m19489 (by decide) (by decide)]; decide)
  have m1949 := member h m19489 OMA.ExtraFactorPrimes.p1949 (by decide) (show 1949∣component n 19489 by rw [simple_at h only m19489 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,17,1949} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m1949,by decide⟩
  have outside : ∀p∈({5,17,1949} : Finset ℕ),¬p∣Nat.fermatNumber 164 := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
  exact charged_extra (c:=4) h only (by decide : 2≤164) level ({5,17,1949} : Finset ℕ) inside (by decide +kernel) outside

theorem excludes17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^164)=2^164) (only : Only n 17) : False := by
  have m343390041044181900054983258125842173093877961821829176754177 := member h (two_member h) OMA.WidePathPrimes.p343390041044181900054983258125842173093877961821829176754177 (by decide) (seed (r:=343390041044181900054983258125842173093877961821829176754177) level (by decide +kernel))
  have m19489 := member h m343390041044181900054983258125842173093877961821829176754177 OMA.ExtraFactorPrimes.p19489 (by decide) (show 19489∣component n 343390041044181900054983258125842173093877961821829176754177 by rw [simple_at h only m343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide)]; decide)
  have m5 := member h m19489 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 19489 by rw [simple_at h only m19489 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤164) level (by decide) (by decide) m5 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^164)=2^164) (only : Only n z) : z∈({3} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level164.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · decide
  · exact False.elim (excludes17 h level only)

end OMA.FermatPaths.UnknownPrime.Level164
#print axioms OMA.FermatPaths.UnknownPrime.Level164.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level164.three_cost
