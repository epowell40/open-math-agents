import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level107
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^107)=2^107) (only : Only n 3) : 4≤n.factorization 3 := by
  have m3346902437331832346018436558958369334886401 := member h (two_member h) OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 (by decide) (seed (r:=3346902437331832346018436558958369334886401) level (by decide +kernel))
  have m1877 := member h m3346902437331832346018436558958369334886401 OMA.WidePathPrimes.p1877 (by decide) (show 1877∣component n 3346902437331832346018436558958369334886401 by rw [simple_at h only m3346902437331832346018436558958369334886401 (by decide) (by decide)]; decide)
  have m6703 := member h m3346902437331832346018436558958369334886401 OMA.ExtraFactorPrimes.p6703 (by decide) (show 6703∣component n 3346902437331832346018436558958369334886401 by rw [simple_at h only m3346902437331832346018436558958369334886401 (by decide) (by decide)]; decide)
  have m419 := member h m6703 OMA.FermatPathPrimes.p419 (by decide) (show 419∣component n 6703 by rw [simple_at h only m6703 (by decide) (by decide)]; decide)
  have m5 := member h m419 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 419 by rw [simple_at h only m419 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,419,1877,3346902437331832346018436558958369334886401} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m419,by decide⟩
    · exact ⟨m1877,by decide⟩
    · exact ⟨m3346902437331832346018436558958369334886401,by decide⟩
  exact charged (c:=4) h only ({5,419,1877,3346902437331832346018436558958369334886401} : Finset ℕ) inside (by decide +kernel)

theorem excludes1877 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^107)=2^107) (only : Only n 1877) : False := by
  have m3346902437331832346018436558958369334886401 := member h (two_member h) OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 (by decide) (seed (r:=3346902437331832346018436558958369334886401) level (by decide +kernel))
  have m6703 := member h m3346902437331832346018436558958369334886401 OMA.ExtraFactorPrimes.p6703 (by decide) (show 6703∣component n 3346902437331832346018436558958369334886401 by rw [simple_at h only m3346902437331832346018436558958369334886401 (by decide) (by decide)]; decide)
  have m419 := member h m6703 OMA.FermatPathPrimes.p419 (by decide) (show 419∣component n 6703 by rw [simple_at h only m6703 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤107) level (by decide) (by decide) m419 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^107)=2^107) (only : Only n z) : z∈({3,3346902437331832346018436558958369334886401} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level107.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · decide
  · exact False.elim (excludes1877 h level only)
  · decide

end OMA.FermatPaths.UnknownPrime.Level107
#print axioms OMA.FermatPaths.UnknownPrime.Level107.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level107.three_cost
