import DayLowClass5
import DayLowClass6
import DayLowClass7
import DayLowExtra8
import DayLowNine9
import DayLowClass10
import DayLowClass11
import DayLowClass12
import DayLowClass13
import DayLowExtra14
import DayLowClass15
import DayLowClass16
import DayLowClass17
import DayLowClass18
import DayLowClass19
import DaySeventyTwoClassification

/-! Fifteen consecutive low levels force at least two distinct odd repeated
primes. The disjoint union with the higher table gives 56 double-repeat
levels among 87 classified levels. -/
namespace OMA.FermatPaths.Classification
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

theorem two14 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^14)=2^14) : Double n := by
  apply two_of_no_single
  intro z only
  have forced := LowExtra.Level14.restriction h level only
  simp only [Finset.mem_singleton] at forced
  subst z
  have pair := singleton_fermat_factor h only OMA.LowExtraPrimes.p116928085873074369829035993834596371340386703423373313 (by decide) (by decide : 4≤14) level
  exact (by decide : 116928085873074369829035993834596371340386703423373313%3≠2) pair.2

theorem fifteen_consecutive {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (low : 5≤t) (high : t≤19)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Double n := by
  interval_cases t
  · exact LowClass.Level5.two_repeats h level
  · exact LowClass.Level6.two_repeats h level
  · exact LowClass.Level7.two_repeats h level
  · exact LowExtra.Level8.two_repeats h level
  · exact LowNine.Level9.two_repeats h level
  · exact LowClass.Level10.two_repeats h level
  · exact LowClass.Level11.two_repeats h level
  · exact LowClass.Level12.two_repeats h level
  · exact LowClass.Level13.two_repeats h level
  · exact two14 h level
  · exact LowClass.Level15.two_repeats h level
  · exact LowClass.Level16.two_repeats h level
  · exact LowClass.Level17.two_repeats h level
  · exact LowClass.Level18.two_repeats h level
  · exact LowClass.Level19.two_repeats h level

def all87 := allLevels ∪ Finset.Icc 5 19
def double56 := doubleLevels ∪ Finset.Icc 5 19

theorem fifty_six_double {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈double56)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Double n := by
  rcases Finset.mem_union.mp idx with old|low
  · exact forty_one_double h old level
  · exact fifteen_consecutive h (Finset.mem_Icc.mp low).1 (Finset.mem_Icc.mp low).2 level

theorem eighty_seven {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈all87)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    Double n ∨ ∃z : ℕ,(t,z)∈survivors ∧ z.Prime ∧ 167772161≤z ∧ z^2∣n ∧ Only n z ∧
      z∣Nat.fermatNumber t ∧ Even (n.factorization z) ∧
      Squarefree (component n z/2) ∧ (∀q∈(component n z/2).primeFactors,12∣q-1) := by
  rcases Finset.mem_union.mp idx with old|low
  · exact classification h old level
  · exact Or.inl (fifteen_consecutive h (Finset.mem_Icc.mp low).1 (Finset.mem_Icc.mp low).2 level)

theorem totals : all87.card=87 ∧ double56.card=56 ∧ survivors.card=31 := by decide +kernel
end OMA.FermatPaths.Classification
#print axioms OMA.FermatPaths.Classification.fifteen_consecutive
#print axioms OMA.FermatPaths.Classification.fifty_six_double
#print axioms OMA.FermatPaths.Classification.eighty_seven
#print axioms OMA.FermatPaths.Classification.totals
