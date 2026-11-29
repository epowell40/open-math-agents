import DayHigherDouble66
import DayHigherDouble150
import DayHigherDouble166
import DayHigherDouble251
import DayHigherDouble268
import DayHigherDouble284
import DayHigherDouble286
import DayHigherDouble287
import DayHigherDouble299
import DayHigherDouble334
import DayHigherDouble416
import DayHigherDouble417
import DayHigherDouble425
import DayHigherDouble517
import DayHigherDouble544
import DayHigherDouble569
import DayHigherDouble667
import DayHigherDouble692
import DayDeepCompleteTable
import Day160Unique
import DaySevenTerminalBounds
import DayWidePowerTable
import DayEvenOddComponent

/-! Classification of all possible single repeated odd primes at 72 exact binary levels. -/
namespace OMA.FermatPaths.Classification
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

def further : Finset ℕ := {66,150,166,251,268,284,286,287,299,334,416,417,425,517,544,569,667,692}
def allLevels : Finset ℕ := {21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48,52,55,58,61,62,63,65,66,71,73,75,77,81,83,86,88,90,93,99,103,107,116,117,122,125,132,144,147,150,160,164,166,178,184,195,201,205,215,251,268,284,286,287,299,334,416,417,425,517,544,569,667,692}
def doubleLevels : Finset ℕ := {25,27,30,31,32,36,37,38,39,42,43,48,52,63,66,86,90,99,122,132,150,164,166,195,201,205,251,268,284,286,287,299,334,416,417,425,517,544,569,667,692}
def survivors : Finset (ℕ×ℕ) := {(21,4485296422913),(22,64658705994591851009055774868504577),(23,167772161),(26,76861124116481),(28,1766730974551267606529),(29,2405286912458753),(40,326895348124320718380574179329),(55,4179340454199820289),(58,219055085875300925441),(61,4057181540151185357230047233),(62,12857380619375557476353),(65,357393347081793620781479724788482049),(71,6450752615599935361908737),(73,188894659314785808547841),(75,520961043404985083798310879233),(77,256896736668108699625062401),(81,5241902353849032101525979137),(83,246947940268608417020015902258307792897),(88,148481934042154969241780501829489000449),(93,7316007754729683197725441917976577),(103,308096120572890968848095925369777111595921440769),(107,3346902437331832346018436558958369334886401),(116,4563438810603420826872624280490561141381005313),(117,9304595970494411110326649421962412033),(125,850705917302346158658436518579420528641),(144,3032901347000164747248857685080177164813336577),(147,2230074519853062314153571827264836150598041600001),(160,1014636747094880794614972066871046493126084253283324393917775873),(178,479744144560996421795040836675707785358665797968769873751310337),(184,22953190542224652377639611826608942557783370967811443134226759681),(215,6763365995538079644113691573900682504384080816814065022974359599316993)}

def Double (n : ℕ) := ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n

theorem further_double {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈further)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Double n := by
  simp only [further,mem_insert,mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Higher.Level66.two_repeats h level
  · exact Higher.Level150.two_repeats h level
  · exact Higher.Level166.two_repeats h level
  · exact Higher.Level251.two_repeats h level
  · exact Higher.Level268.two_repeats h level
  · exact Higher.Level284.two_repeats h level
  · exact Higher.Level286.two_repeats h level
  · exact Higher.Level287.two_repeats h level
  · exact Higher.Level299.two_repeats h level
  · exact Higher.Level334.two_repeats h level
  · exact Higher.Level416.two_repeats h level
  · exact Higher.Level417.two_repeats h level
  · exact Higher.Level425.two_repeats h level
  · exact Higher.Level517.two_repeats h level
  · exact Higher.Level544.two_repeats h level
  · exact Higher.Level569.two_repeats h level
  · exact Higher.Level667.two_repeats h level
  · exact Higher.Level692.two_repeats h level

theorem surviving_pair {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈allLevels)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : (t,z)∈survivors := by
  have cover : allLevels=listed∪DeepTable.levels∪further := by decide +kernel
  rw [cover,mem_union,mem_union] at idx
  rcases idx with (first|second)|last
  · exact (show possibilities⊆survivors by decide +kernel) (seven_possibilities h first level only)
  · by_cases eq : t=160
    · subst t
      rw [DeepTable.only160 h level only]
      decide
    · have allowed := DeepTable.restricted h second level only
      exact (show ∀v∈DeepTable.levels,v≠160 → ∀p∈DeepTable.candidates v,(v,p)∈survivors by decide +kernel) t second eq z allowed
  · obtain ⟨p,q,pp,qp,pg,qg,ne,pd,qd⟩ := further_double h last level
    exact False.elim (ne ((only p pp pg pd).trans (only q qp qg qd).symm))

theorem forty_one_double {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈doubleLevels)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Double n := by
  have sub : doubleLevels⊆allLevels := by decide +kernel
  apply two_of_no_single
  intro z only
  have mem := surviving_pair h (sub idx) level only
  exact (show ∀a∈survivors,a.1∉doubleLevels by decide +kernel) (t,z) mem idx

theorem classification {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈allLevels)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    Double n ∨ ∃z : ℕ,(t,z)∈survivors ∧ z.Prime ∧ 167772161≤z ∧ z^2∣n ∧ Only n z ∧
      z∣Nat.fermatNumber t ∧ Even (n.factorization z) ∧
      Squarefree (component n z/2) ∧ (∀q∈(component n z/2).primeFactors,12∣q-1) := by
  by_cases two : Double n
  · exact Or.inl two
  right
  have any : ∃p : ℕ,p.Prime ∧ 2<p ∧ p^2∣n := by
    by_contra! no
    have only : Only n 0 := fun p pp pg d => False.elim (no p pp pg d)
    have zero := surviving_pair h idx level only
    exact (show ∀a∈survivors,a.2≠0 by decide +kernel) (t,0) zero rfl
  obtain ⟨z,zp,zg,zd⟩ := any
  have only : Only n z := by
    intro p pp pg pd
    by_contra ne
    exact two ⟨p,z,pp,zp,pg,zg,ne,pd,zd⟩
  have mem := surviving_pair h idx level only
  have large : 167772161≤z := (show ∀a∈survivors,167772161≤a.2 by decide +kernel) (t,z) mem
  have tl : 4≤t := (show ∀v∈allLevels,4≤v by decide +kernel) t idx
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have floor := Nat.pow_le_pow_right (n:=2) (by decide) tl
  have even := sparse_even_multiplicity h only zp (by omega) (by omega)
  have zm : z∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zd,h.2.ne'⟩
  obtain ⟨square,support⟩ := even_component_half (j:=1) h only zm (by omega) (by decide) (even_iff_two_dvd.mp even)
  exact ⟨z,mem,zp,large,zd,only,(singleton_fermat_factor h only zp (by omega) tl level).1,even,square,support⟩

theorem unique_entry {t z w : ℕ} (left : (t,z)∈survivors) (right : (t,w)∈survivors) : z=w :=
  (show ∀a∈survivors,∀b∈survivors,a.1=b.1 → a.2=b.2 by decide +kernel) (t,z) left (t,w) right rfl

theorem counts : allLevels.card=72 ∧ doubleLevels.card=41 ∧ survivors.card=31 := by decide +kernel

end OMA.FermatPaths.Classification
#print axioms OMA.FermatPaths.Classification.surviving_pair
#print axioms OMA.FermatPaths.Classification.forty_one_double
#print axioms OMA.FermatPaths.Classification.classification
#print axioms OMA.FermatPaths.Classification.unique_entry
#print axioms OMA.FermatPaths.Classification.counts
