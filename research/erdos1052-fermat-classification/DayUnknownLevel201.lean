import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level201
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^201)=2^201) (only : Only n 3) : 4≤n.factorization 3 := by
  have m124569837190956926160012901398286924947521176078042100592562667521 := member h (two_member h) OMA.WidePathPrimes.p124569837190956926160012901398286924947521176078042100592562667521 (by decide) (seed (r:=124569837190956926160012901398286924947521176078042100592562667521) level (by decide +kernel))
  have m683 := member h m124569837190956926160012901398286924947521176078042100592562667521 OMA.SparsePowerPrimes.p683 (by decide) (show 683∣component n 124569837190956926160012901398286924947521176078042100592562667521 by rw [simple_at h only m124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide)]; decide)
  have m19 := member h m683 OMA.FermatPathPrimes.p19 (by decide) (show 19∣component n 683 by rw [simple_at h only m683 (by decide) (by decide)]; decide)
  have m5 := member h m19 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 19 by rw [simple_at h only m19 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,683} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m683,by decide⟩
  have outside : ∀p∈({5,683} : Finset ℕ),¬p∣Nat.fermatNumber 201 := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
  exact charged_extra (c:=3) h only (by decide : 2≤201) level ({5,683} : Finset ℕ) inside (by decide +kernel) outside

theorem excludes683 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^201)=2^201) (only : Only n 683) : False := by
  have m124569837190956926160012901398286924947521176078042100592562667521 := member h (two_member h) OMA.WidePathPrimes.p124569837190956926160012901398286924947521176078042100592562667521 (by decide) (seed (r:=124569837190956926160012901398286924947521176078042100592562667521) level (by decide +kernel))
  have m35677 := member h m124569837190956926160012901398286924947521176078042100592562667521 OMA.ExtraFactorPrimes.p35677 (by decide) (show 35677∣component n 124569837190956926160012901398286924947521176078042100592562667521 by rw [simple_at h only m124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide)]; decide)
  have m17839 := member h m35677 OMA.ExtraFactorPrimes.p17839 (by decide) (show 17839∣component n 35677 by rw [simple_at h only m35677 (by decide) (by decide)]; decide)
  have m5 := member h m17839 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 17839 by rw [simple_at h only m17839 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤201) level (by decide) (by decide) m5 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^201)=2^201) (only : Only n z) : z∈({3} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level201.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · decide
  · exact False.elim (excludes683 h level only)

end OMA.FermatPaths.UnknownPrime.Level201
#print axioms OMA.FermatPaths.UnknownPrime.Level201.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level201.three_cost
