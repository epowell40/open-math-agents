import DayPathsLevel52
import DayDeepLevel55
import DayPathsLevel58
import DayPathsLevel61
import DayDeepLevel62
import DayPathsLevel63
import DayPathsLevel65
import DayDeepLevel71
import DayUnknownLevel73
import DayPathsLevel75
import DayPathsLevel77
import DayPathsLevel81
import DayDeepLevel83
import DayUnknownLevel86
import DayPathsLevel88
import DayUnknownLevel90
import DayPathsLevel93
import DayPathsLevel99
import DayPathsLevel103
import DayDeepLevel107
import DayUnknownLevel116
import DayDeepLevel117
import DayDeepLevel122
import DayDeepLevel125
import DayPathsLevel132
import DayDeepLevel144
import DayPathsLevel147
import DayUnknownLevel160
import DayDeepLevel164
import DayDeepLevel178
import DayPathsLevel184
import DayDeepLevel195
import DayDeepLevel201
import DayDeepLevel205
import DayDeepLevel215

/-! All candidate lists and forced pairs across the extended Fermat table. -/
namespace OMA.FermatPaths.DeepTable
open Finset
set_option maxRecDepth 64000

def candidates : ℕ → Finset ℕ
  | 52 => (∅ : Finset ℕ)
  | 55 => ({4179340454199820289} : Finset ℕ)
  | 58 => ({219055085875300925441} : Finset ℕ)
  | 61 => ({4057181540151185357230047233} : Finset ℕ)
  | 62 => ({12857380619375557476353} : Finset ℕ)
  | 63 => (∅ : Finset ℕ)
  | 65 => ({357393347081793620781479724788482049} : Finset ℕ)
  | 71 => ({6450752615599935361908737} : Finset ℕ)
  | 73 => ({188894659314785808547841} : Finset ℕ)
  | 75 => ({520961043404985083798310879233} : Finset ℕ)
  | 77 => ({256896736668108699625062401} : Finset ℕ)
  | 81 => ({5241902353849032101525979137} : Finset ℕ)
  | 83 => ({246947940268608417020015902258307792897} : Finset ℕ)
  | 86 => (∅ : Finset ℕ)
  | 88 => ({148481934042154969241780501829489000449} : Finset ℕ)
  | 90 => (∅ : Finset ℕ)
  | 93 => ({7316007754729683197725441917976577} : Finset ℕ)
  | 99 => (∅ : Finset ℕ)
  | 103 => ({308096120572890968848095925369777111595921440769} : Finset ℕ)
  | 107 => ({3346902437331832346018436558958369334886401} : Finset ℕ)
  | 116 => ({4563438810603420826872624280490561141381005313} : Finset ℕ)
  | 117 => ({9304595970494411110326649421962412033} : Finset ℕ)
  | 122 => (∅ : Finset ℕ)
  | 125 => ({850705917302346158658436518579420528641} : Finset ℕ)
  | 132 => (∅ : Finset ℕ)
  | 144 => ({3032901347000164747248857685080177164813336577} : Finset ℕ)
  | 147 => ({2230074519853062314153571827264836150598041600001} : Finset ℕ)
  | 160 => ({3,5,79,1014636747094880794614972066871046493126084253283324393917775873} : Finset ℕ)
  | 164 => (∅ : Finset ℕ)
  | 178 => ({479744144560996421795040836675707785358665797968769873751310337} : Finset ℕ)
  | 184 => ({22953190542224652377639611826608942557783370967811443134226759681} : Finset ℕ)
  | 195 => (∅ : Finset ℕ)
  | 201 => (∅ : Finset ℕ)
  | 205 => (∅ : Finset ℕ)
  | 215 => ({6763365995538079644113691573900682504384080816814065022974359599316993} : Finset ℕ)
  | _ => ∅

def levels : Finset ℕ := ({52,55,58,61,62,63,65,71,73,75,77,81,83,86,88,90,93,99,103,107,116,117,122,125,132,144,147,160,164,178,184,195,201,205,215} : Finset ℕ)

theorem restricted {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈levels)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : z∈candidates t := by
  simp only [levels,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OMA.FermatPaths.Level52.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level55.candidates h level only
  · exact OMA.FermatPaths.Level58.restriction h level only
  · exact OMA.FermatPaths.Level61.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level62.candidates h level only
  · exact OMA.FermatPaths.Level63.refined h level only
  · exact OMA.FermatPaths.Level65.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level71.candidates h level only
  · exact OMA.FermatPaths.UnknownPrime.Level73.refined h level only
  · exact OMA.FermatPaths.Level75.restriction h level only
  · exact OMA.FermatPaths.Level77.restriction h level only
  · exact OMA.FermatPaths.Level81.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level83.candidates h level only
  · exact OMA.FermatPaths.UnknownPrime.Level86.refined h level only
  · exact OMA.FermatPaths.Level88.restriction h level only
  · exact OMA.FermatPaths.UnknownPrime.Level90.refined h level only
  · exact OMA.FermatPaths.Level93.restriction h level only
  · exact OMA.FermatPaths.Level99.refined h level only
  · exact OMA.FermatPaths.Level103.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level107.candidates h level only
  · exact OMA.FermatPaths.UnknownPrime.Level116.refined h level only
  · exact OMA.FermatPaths.DeepTable.Level117.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level122.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level125.candidates h level only
  · exact OMA.FermatPaths.Level132.refined h level only
  · exact OMA.FermatPaths.DeepTable.Level144.candidates h level only
  · exact OMA.FermatPaths.Level147.refined h level only
  · exact OMA.FermatPaths.Level160.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level164.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level178.candidates h level only
  · exact OMA.FermatPaths.Level184.restriction h level only
  · exact OMA.FermatPaths.DeepTable.Level195.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level201.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level205.candidates h level only
  · exact OMA.FermatPaths.DeepTable.Level215.candidates h level only

def doubleLevels : Finset ℕ := ({52,63,86,90,99,122,132,164,195,201,205} : Finset ℕ)

theorem two_repeated {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈doubleLevels)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  have sub : doubleLevels⊆levels := by decide
  apply two_of_no_single
  intro z only
  have mem := restricted h (sub idx) level only
  have empty : candidates t=∅ := by
    simp only [doubleLevels,Finset.mem_insert,Finset.mem_singleton] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [empty] at mem
  exact Finset.notMem_empty z mem

end OMA.FermatPaths.DeepTable
#print axioms OMA.FermatPaths.DeepTable.restricted
#print axioms OMA.FermatPaths.DeepTable.two_repeated
