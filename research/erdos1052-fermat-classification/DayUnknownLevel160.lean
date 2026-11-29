import DayUnknownFermatPrime
import DayExtraFactorPrimes

/-! Cost of the forced successors and elimination using an unseen Fermat divisor. -/
namespace OMA.FermatPaths.UnknownPrime.Level160
open Finset
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem three_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^160)=2^160) (only : Only n 3) : 2≤n.factorization 3 := by
  have m1014636747094880794614972066871046493126084253283324393917775873 := member h (two_member h) OMA.WidePathPrimes.p1014636747094880794614972066871046493126084253283324393917775873 (by decide) (seed (r:=1014636747094880794614972066871046493126084253283324393917775873) level (by decide +kernel))
  have m79 := member h m1014636747094880794614972066871046493126084253283324393917775873 OMA.FermatPathPrimes.p79 (by decide) (show 79∣component n 1014636747094880794614972066871046493126084253283324393917775873 by rw [simple_at h only m1014636747094880794614972066871046493126084253283324393917775873 (by decide) (by decide)]; decide)
  have m5 := member h m79 OMA.FermatPathPrimes.p5 (by decide) (show 5∣component n 79 by rw [simple_at h only m79 (by decide) (by decide)]; decide)
  have inside : ∀p∈({5,1014636747094880794614972066871046493126084253283324393917775873} : Finset ℕ),p∈n.primeFactors ∧ 3<p := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl|rfl
    · exact ⟨m5,by decide⟩
    · exact ⟨m1014636747094880794614972066871046493126084253283324393917775873,by decide⟩
  exact charged (c:=2) h only ({5,1014636747094880794614972066871046493126084253283324393917775873} : Finset ℕ) inside (by decide +kernel)


end OMA.FermatPaths.UnknownPrime.Level160
#print axioms OMA.FermatPaths.UnknownPrime.Level160.three_cost
