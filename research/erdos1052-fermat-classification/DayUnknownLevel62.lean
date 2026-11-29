import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level62
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n 3) : 9≤n.factorization 3 := by
  have m12857380619375557476353 := member h (two_member h) OMA.WidePathPrimes.p12857380619375557476353 (by decide) (seed (r:=12857380619375557476353) level (by decide +kernel))
  have m11 := member h m12857380619375557476353 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 12857380619375557476353 by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide)
  have m101055959 := member h m12857380619375557476353 OMA.ExtraFactorPrimes.p101055959 (by decide) (show 101055959∣component n 12857380619375557476353 by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide)
  have m148287070307 := member h m12857380619375557476353 OMA.ExtraFactorPrimes.p148287070307 (by decide) (show 148287070307∣component n 12857380619375557476353 by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide)
  have m5 := member h m101055959 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 101055959 by rw [simple_at h only m101055959 (by decide) (by decide)]; decide)
  have m29 := member h m148287070307 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 148287070307 by rw [simple_at h only m148287070307 (by decide) (by decide)]; decide)
  have m32777867 := member h m148287070307 OMA.ExtraFactorPrimes.p32777867 (by decide) (show 32777867∣component n 148287070307 by rw [simple_at h only m148287070307 (by decide) (by decide)]; decide)
  have m457 := member h m32777867 OMA.SparsePowerPrimes.p457 (by decide) (show 457∣component n 32777867 by rw [simple_at h only m32777867 (by decide) (by decide)]; decide)
  have m229 := member h m457 OMA.SparsePowerPrimes.p229 (by decide) (show 229∣component n 457 by rw [simple_at h only m457 (by decide) (by decide)]; decide)
  have m23 := member h m229 OMA.FermatPathPrimes.p23 (by decide) (show 23∣component n 229 by rw [simple_at h only m229 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,23,29,32777867,101055959,148287070307,12857380619375557476353} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m23,by decide⟩
    · exact ⟨m29,by decide⟩
    · exact ⟨m32777867,by decide⟩
    · exact ⟨m101055959,by decide⟩
    · exact ⟨m148287070307,by decide⟩
    · exact ⟨m12857380619375557476353,by decide⟩
  exact charged (c:=9) h only ({5,11,23,29,32777867,101055959,148287070307,12857380619375557476353} : Finset ℕ) inside (by decide +kernel)

theorem excludes11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n 11) : False := by
  have m12857380619375557476353 := member h (two_member h) OMA.WidePathPrimes.p12857380619375557476353 (by decide) (seed (r:=12857380619375557476353) level (by decide +kernel))
  have m101055959 := member h m12857380619375557476353 OMA.ExtraFactorPrimes.p101055959 (by decide) (show 101055959∣component n 12857380619375557476353 by rw [simple_at h only m12857380619375557476353 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤62) level (by decide) (by decide) m101055959 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^62)=2^62) (only : Only n z) : z∈({3,12857380619375557476353} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level62.restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · decide
  · exact False.elim (excludes11 h level only)
  · decide

end OMA.FermatPaths.UnknownPrime.Level62
#print axioms OMA.FermatPaths.UnknownPrime.Level62.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level62.three_cost
