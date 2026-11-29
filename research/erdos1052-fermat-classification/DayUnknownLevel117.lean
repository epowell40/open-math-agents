import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level117
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^117)=2^117) (only : Only n 3) : 25≤n.factorization 3 := by
  have m9304595970494411110326649421962412033 := member h (two_member h) OMA.WidePathPrimes.p9304595970494411110326649421962412033 (by decide) (seed (r:=9304595970494411110326649421962412033) level (by decide +kernel))
  have m971 := member h m9304595970494411110326649421962412033 OMA.WidePathPrimes.p971 (by decide) (show 971∣component n 9304595970494411110326649421962412033 by rw [simple_at h only m9304595970494411110326649421962412033 (by decide) (by decide)]; decide)
  have m767783 := member h m9304595970494411110326649421962412033 OMA.ExtraFactorPrimes.p767783 (by decide) (show 767783∣component n 9304595970494411110326649421962412033 by rw [simple_at h only m9304595970494411110326649421962412033 (by decide) (by decide)]; decide)
  have m31991 := member h m767783 OMA.ExtraFactorPrimes.p31991 (by decide) (show 31991∣component n 767783 by rw [simple_at h only m767783 (by decide) (by decide)]; decide)
  have m490710251460534650994457 := member h m9304595970494411110326649421962412033 OMA.ExtraFactorPrimes.p490710251460534650994457 (by decide) (show 490710251460534650994457∣component n 9304595970494411110326649421962412033 by rw [simple_at h only m9304595970494411110326649421962412033 (by decide) (by decide)]; decide)
  have m169553 := member h m490710251460534650994457 OMA.ExtraFactorPrimes.p169553 (by decide) (show 169553∣component n 490710251460534650994457 by rw [simple_at h only m490710251460534650994457 (by decide) (by decide)]; decide)
  have m1447070389378349693 := member h m490710251460534650994457 OMA.ExtraFactorPrimes.p1447070389378349693 (by decide) (show 1447070389378349693∣component n 490710251460534650994457 by rw [simple_at h only m490710251460534650994457 (by decide) (by decide)]; decide)
  have m157 := member h m9304595970494411110326649421962412033 OMA.SparsePowerPrimes.p157 (by decide) (show 157∣component n 9304595970494411110326649421962412033 by rw [simple_at h only m9304595970494411110326649421962412033 (by decide) (by decide)]; decide)
  have m79 := member h m157 OMA.FermatPathPrimes.p79 (by decide) (show 79∣component n 157 by rw [simple_at h only m157 (by decide) (by decide)]; decide)
  have m5 := member h m79 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 79 by rw [simple_at h only m79 (by decide) (by decide)]; decide)
  have m11 := member h m169553 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 169553 by rw [simple_at h only m169553 (by decide) (by decide)]; decide)
  have m1104377 := member h m1447070389378349693 OMA.ExtraFactorPrimes.p1104377 (by decide) (show 1104377∣component n 1447070389378349693 by rw [simple_at h only m1447070389378349693 (by decide) (by decide)]; decide)
  have m31197731291 := member h m1447070389378349693 OMA.ExtraFactorPrimes.p31197731291 (by decide) (show 31197731291∣component n 1447070389378349693 by rw [simple_at h only m1447070389378349693 (by decide) (by decide)]; decide)
  have m367 := member h m169553 OMA.SevenMultPrimes.p367 (by decide) (show 367∣component n 169553 by rw [simple_at h only m169553 (by decide) (by decide)]; decide)
  have m23 := member h m367 OMA.FermatPathPrimes.p23 (by decide) (show 23∣component n 367 by rw [simple_at h only m367 (by decide) (by decide)]; decide)
  have m29 := member h m1104377 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 1104377 by rw [simple_at h only m1104377 (by decide) (by decide)]; decide)
  have m577 := member h m1104377 OMA.SevenMultPrimes.p577 (by decide) (show 577∣component n 1104377 by rw [simple_at h only m1104377 (by decide) (by decide)]; decide)
  have m17 := member h m577 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 577 by rw [simple_at h only m577 (by decide) (by decide)]; decide)
  have m63067 := member h m31197731291 OMA.ExtraFactorPrimes.p63067 (by decide) (show 63067∣component n 31197731291 by rw [simple_at h only m31197731291 (by decide) (by decide)]; decide)
  have m15767 := member h m63067 OMA.ExtraFactorPrimes.p15767 (by decide) (show 15767∣component n 63067 by rw [simple_at h only m63067 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,23,29,971,15767,31991,169553,767783,1104377,31197731291,1447070389378349693,9304595970494411110326649421962412033} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m23,by decide⟩
    · exact ⟨m29,by decide⟩
    · exact ⟨m971,by decide⟩
    · exact ⟨m15767,by decide⟩
    · exact ⟨m31991,by decide⟩
    · exact ⟨m169553,by decide⟩
    · exact ⟨m767783,by decide⟩
    · exact ⟨m1104377,by decide⟩
    · exact ⟨m31197731291,by decide⟩
    · exact ⟨m1447070389378349693,by decide⟩
    · exact ⟨m9304595970494411110326649421962412033,by decide⟩
  exact charged (c:=25) h only ({5,11,17,23,29,971,15767,31991,169553,767783,1104377,31197731291,1447070389378349693,9304595970494411110326649421962412033} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level117
#print axioms OMA.FermatPaths.UnknownPrime.Level117.three_cost
