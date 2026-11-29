import Day160SplitPrimes
import DayPathsLevel160

/-! Two distinct prime divisors of the successor of the known level-160
Fermat factor each supply 53. FactorDB record 1100000013251586561 gives the
factor pair. All primalities and divisions are checked in Lean. -/
namespace OMA.FermatPaths.DeepTable

theorem only160 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^160)=2^160) (only : Only n z) :
    z=1014636747094880794614972066871046493126084253283324393917775873 := by
  have possible := OMA.FermatPaths.Level160.restriction h level only
  have zm := member h (two_member h) OMA.WidePathPrimes.p1014636747094880794614972066871046493126084253283324393917775873 (by decide)
    (seed (r:=1014636747094880794614972066871046493126084253283324393917775873) level (by decide +kernel))
  by_contra diff
  have simple := simple_at h only zm (by decide) (Ne.symm diff)
  have small : z≤79 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at possible
    omega
  have ma := member h zm OMA.Level160Primes.p6851147870869949010117605143 (by decide)
    (show 6851147870869949010117605143∣component n 1014636747094880794614972066871046493126084253283324393917775873 by rw [simple]; decide)
  have mb := member h zm OMA.Level160Primes.p10078762476934897715454516788797 (by decide)
    (show 10078762476934897715454516788797∣component n 1014636747094880794614972066871046493126084253283324393917775873 by rw [simple]; decide)
  have da : 53∣component n 6851147870869949010117605143 := by rw [simple_at h only ma (by decide) (by omega)]; decide
  have db : 53∣component n 10078762476934897715454516788797 := by rw [simple_at h only mb (by decide) (by omega)]; decide
  have eq := only 53 OMA.FermatPathPrimes.p53 (by decide) (collision h ma mb (by decide) OMA.FermatPathPrimes.p53 (by decide) da db)
  simp only [Finset.mem_insert,Finset.mem_singleton] at possible
  omega

end OMA.FermatPaths.DeepTable
#print axioms OMA.FermatPaths.DeepTable.only160
