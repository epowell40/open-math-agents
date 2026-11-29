import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level195
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^195)=2^195) (only : Only n 3) : 9≤n.factorization 3 := by
  have m9761213910603494986281795830720869047027739722070601061612088452553113601 := member h (two_member h) OMA.WidePathPrimes.p9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (seed (r:=9761213910603494986281795830720869047027739722070601061612088452553113601) level (by decide +kernel))
  have m17 := member h m9761213910603494986281795830720869047027739722070601061612088452553113601 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 by rw [simple_at h only m9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide)]; decide)
  have m236407 := member h m9761213910603494986281795830720869047027739722070601061612088452553113601 OMA.ExtraFactorPrimes.p236407 (by decide) (show 236407∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 by rw [simple_at h only m9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide)]; decide)
  have m29 := member h m236407 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 236407 by rw [simple_at h only m236407 (by decide) (by decide)]; decide)
  have m1019 := member h m236407 OMA.SparsePowerPrimes.p1019 (by decide) (show 1019∣component n 236407 by rw [simple_at h only m236407 (by decide) (by decide)]; decide)
  have m5 := member h m29 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 29 by rw [simple_at h only m29 (by decide) (by decide)]; decide)
  have m706067701 := member h m9761213910603494986281795830720869047027739722070601061612088452553113601 OMA.ExtraFactorPrimes.p706067701 (by decide) (show 706067701∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 by rw [simple_at h only m9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide)]; decide)
  have m18580729 := member h m706067701 OMA.ExtraFactorPrimes.p18580729 (by decide) (show 18580729∣component n 706067701 by rw [simple_at h only m706067701 (by decide) (by decide)]; decide)
  have m6173 := member h m18580729 OMA.ExtraFactorPrimes.p6173 (by decide) (show 6173∣component n 18580729 by rw [simple_at h only m18580729 (by decide) (by decide)]; decide)
  have m43 := member h m18580729 OMA.FermatPathPrimes.p43 (by decide) (show 43∣component n 18580729 by rw [simple_at h only m18580729 (by decide) (by decide)]; decide)
  have m11 := member h m43 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 43 by rw [simple_at h only m43 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,29,1019,6173} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m29,by decide⟩
    · exact ⟨m1019,by decide⟩
    · exact ⟨m6173,by decide⟩
  have outside : ∀p∈({5,11,17,29,1019,6173} : Finset ℕ),¬p∣Nat.fermatNumber 195 := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
    · exact misses (by decide +kernel)
  exact charged_extra (c:=8) h only (by decide : 2≤195) level ({5,11,17,29,1019,6173} : Finset ℕ) inside (by decide +kernel) outside

theorem excludes17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^195)=2^195) (only : Only n 17) : False := by
  have m9761213910603494986281795830720869047027739722070601061612088452553113601 := member h (two_member h) OMA.WidePathPrimes.p9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (seed (r:=9761213910603494986281795830720869047027739722070601061612088452553113601) level (by decide +kernel))
  have m236407 := member h m9761213910603494986281795830720869047027739722070601061612088452553113601 OMA.ExtraFactorPrimes.p236407 (by decide) (show 236407∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 by rw [simple_at h only m9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide)]; decide)
  have m29 := member h m236407 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 236407 by rw [simple_at h only m236407 (by decide) (by decide)]; decide)
  exact excludes_small h only (by decide : 2≤195) level (by decide) (by decide) m29 (by decide) (by decide) (by decide) (misses (by decide +kernel))

theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^195)=2^195) (only : Only n z) : z∈({3} : Finset ℕ) := by
  have hz := OMA.FermatPaths.Level195.refined h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · decide
  · exact False.elim (excludes17 h level only)

end OMA.FermatPaths.UnknownPrime.Level195
#print axioms OMA.FermatPaths.UnknownPrime.Level195.refined
#print axioms OMA.FermatPaths.UnknownPrime.Level195.three_cost
