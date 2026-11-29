import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level125
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^125)=2^125) (only : Only n 3) : 20≤n.factorization 3 := by
  have m850705917302346158658436518579420528641 := member h (two_member h) OMA.WidePathPrimes.p850705917302346158658436518579420528641 (by decide) (seed (r:=850705917302346158658436518579420528641) level (by decide +kernel))
  have m23 := member h m850705917302346158658436518579420528641 OMA.FermatPathPrimes.p23 (by decide) (show 23∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have m101 := member h m850705917302346158658436518579420528641 OMA.FermatPathPrimes.p101 (by decide) (show 101∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have m3588000107 := member h m850705917302346158658436518579420528641 OMA.ExtraFactorPrimes.p3588000107 (by decide) (show 3588000107∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have m17 := member h m101 OMA.FermatPathPrimes.p17 (by decide) (show 17∣component n 101 by rw [simple_at h only m101 (by decide) (by decide)]; decide)
  have m11 := member h m3588000107 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 3588000107 by rw [simple_at h only m3588000107 (by decide) (by decide)]; decide)
  have m47985492332307301 := member h m850705917302346158658436518579420528641 OMA.ExtraFactorPrimes.p47985492332307301 (by decide) (show 47985492332307301∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have m112031 := member h m47985492332307301 OMA.ExtraFactorPrimes.p112031 (by decide) (show 112031∣component n 47985492332307301 by rw [simple_at h only m47985492332307301 (by decide) (by decide)]; decide)
  have m51647 := member h m47985492332307301 OMA.ExtraFactorPrimes.p51647 (by decide) (show 51647∣component n 47985492332307301 by rw [simple_at h only m47985492332307301 (by decide) (by decide)]; decide)
  have m354500287 := member h m850705917302346158658436518579420528641 OMA.ExtraFactorPrimes.p354500287 (by decide) (show 354500287∣component n 850705917302346158658436518579420528641 by rw [simple_at h only m850705917302346158658436518579420528641 (by decide) (by decide)]; decide)
  have m240829 := member h m354500287 OMA.ExtraFactorPrimes.p240829 (by decide) (show 240829∣component n 354500287 by rw [simple_at h only m354500287 (by decide) (by decide)]; decide)
  have m5 := member h m240829 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 240829 by rw [simple_at h only m240829 (by decide) (by decide)]; decide)
  have m24083 := member h m240829 OMA.ExtraFactorPrimes.p24083 (by decide) (show 24083∣component n 240829 by rw [simple_at h only m240829 (by decide) (by decide)]; decide)
  have m554731 := member h m3588000107 OMA.ExtraFactorPrimes.p554731 (by decide) (show 554731∣component n 3588000107 by rw [simple_at h only m3588000107 (by decide) (by decide)]; decide)
  have m138683 := member h m554731 OMA.ExtraFactorPrimes.p138683 (by decide) (show 138683∣component n 554731 by rw [simple_at h only m554731 (by decide) (by decide)]; decide)
  have m811 := member h m47985492332307301 OMA.SparsePowerPrimes.p811 (by decide) (show 811∣component n 47985492332307301 by rw [simple_at h only m47985492332307301 (by decide) (by decide)]; decide)
  have m29 := member h m811 OMA.FermatPathPrimes.p29 (by decide) (show 29∣component n 811 by rw [simple_at h only m811 (by decide) (by decide)]; decide)
  have m389 := member h m112031 OMA.SevenMultPrimes.p389 (by decide) (show 389∣component n 112031 by rw [simple_at h only m112031 (by decide) (by decide)]; decide)
  have m269 := member h m51647 OMA.FermatPathPrimes.p269 (by decide) (show 269∣component n 51647 by rw [simple_at h only m51647 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,11,17,23,29,101,269,389,24083,51647,112031,138683,3588000107,850705917302346158658436518579420528641} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m11,by decide⟩
    · exact ⟨m17,by decide⟩
    · exact ⟨m23,by decide⟩
    · exact ⟨m29,by decide⟩
    · exact ⟨m101,by decide⟩
    · exact ⟨m269,by decide⟩
    · exact ⟨m389,by decide⟩
    · exact ⟨m24083,by decide⟩
    · exact ⟨m51647,by decide⟩
    · exact ⟨m112031,by decide⟩
    · exact ⟨m138683,by decide⟩
    · exact ⟨m3588000107,by decide⟩
    · exact ⟨m850705917302346158658436518579420528641,by decide⟩
  exact charged (c:=20) h only ({5,11,17,23,29,101,269,389,24083,51647,112031,138683,3588000107,850705917302346158658436518579420528641} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level125
#print axioms OMA.FermatPaths.UnknownPrime.Level125.three_cost
