import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level86
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem excludes5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^86)=2^86) (only : Only n 5) : False := by
  have m6195449970597928748332522715641578258433 := member h (two_member h) OMA.WidePathPrimes.p6195449970597928748332522715641578258433 (by decide) (seed (r:=6195449970597928748332522715641578258433) level (by decide +kernel))
  have m1109 := member h m6195449970597928748332522715641578258433 OMA.SevenMultPrimes.p1109 (by decide) (show 1109∣component n 6195449970597928748332522715641578258433 by rw [simple_at h only m6195449970597928748332522715641578258433 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤86) level (by decide) (by decide) m1109 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem excludes1109 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^86)=2^86) (only : Only n 1109) : False := by
  have m6195449970597928748332522715641578258433 := member h (two_member h) OMA.WidePathPrimes.p6195449970597928748332522715641578258433 (by decide) (seed (r:=6195449970597928748332522715641578258433) level (by decide +kernel))
  have m89009 := member h m6195449970597928748332522715641578258433 OMA.ExtraFactorPrimes.p89009 (by decide) (show 89009∣component n 6195449970597928748332522715641578258433 by rw [simple_at h only m6195449970597928748332522715641578258433 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤86) level (by decide) (by decide) m89009 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^86)=2^86) (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level86.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact False.elim (excludes5 h level only)
  · exact False.elim (excludes1109 h level only)

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^86)=2^86) :
    ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (refined h level only)

end OMA.FermatPaths.UnknownPrime.Level86
#print axioms OMA.FermatPaths.UnknownPrime.Level86.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level86.two_repeats
