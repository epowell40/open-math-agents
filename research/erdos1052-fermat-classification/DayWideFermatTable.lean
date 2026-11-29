import DayPathsLevel52
import DayPathsLevel55
import DayPathsLevel58
import DayPathsLevel61
import DayPathsLevel62
import DayPathsLevel63
import DayPathsLevel65
import DayPathsLevel71
import DayPathsLevel73
import DayPathsLevel75
import DayPathsLevel77
import DayPathsLevel81
import DayPathsLevel83
import DayPathsLevel86
import DayPathsLevel88
import DayPathsLevel90
import DayPathsLevel93
import DayPathsLevel99
import DayPathsLevel103
import DayPathsLevel107
import DayPathsLevel116
import DayPathsLevel117
import DayPathsLevel122
import DayPathsLevel125
import DayPathsLevel132
import DayPathsLevel144
import DayPathsLevel147
import DayPathsLevel160
import DayPathsLevel164
import DayPathsLevel178
import DayPathsLevel184
import DayPathsLevel195
import DayPathsLevel201
import DayPathsLevel205
import DayPathsLevel215
import DayFiveResidue

/-! Additional exact Fermat levels for unitary perfect numbers. -/
namespace OMA.FermatPaths.Wide
def levels : Finset ℕ := {52,55,58,61,62,63,65,71,73,75,77,81,83,86,88,90,93,99,103,107,116,117,122,125,132,144,147,160,164,178,184,195,201,205,215}

def candidates : ℕ → Finset ℕ
  | 52 => ∅
  | 55 => {3,4179340454199820289}
  | 58 => {219055085875300925441}
  | 61 => {4057181540151185357230047233}
  | 62 => {3,11,12857380619375557476353}
  | 63 => ∅
  | 65 => {357393347081793620781479724788482049}
  | 71 => {3,6450752615599935361908737}
  | 73 => {7,188894659314785808547841}
  | 75 => {520961043404985083798310879233}
  | 77 => {256896736668108699625062401}
  | 81 => {5241902353849032101525979137}
  | 83 => {3,246947940268608417020015902258307792897}
  | 86 => {5,1109}
  | 88 => {148481934042154969241780501829489000449}
  | 90 => {23}
  | 93 => {7316007754729683197725441917976577}
  | 99 => ∅
  | 103 => {308096120572890968848095925369777111595921440769}
  | 107 => {3,1877,3346902437331832346018436558958369334886401}
  | 116 => {29,4563438810603420826872624280490561141381005313}
  | 117 => {3,9304595970494411110326649421962412033}
  | 122 => {3,197}
  | 125 => {3,850705917302346158658436518579420528641}
  | 132 => ∅
  | 144 => {3,3032901347000164747248857685080177164813336577}
  | 147 => {2230074519853062314153571827264836150598041600001}
  | 160 => {3,5,79,1014636747094880794614972066871046493126084253283324393917775873}
  | 164 => {3,17}
  | 178 => {3,479744144560996421795040836675707785358665797968769873751310337}
  | 184 => {22953190542224652377639611826608942557783370967811443134226759681}
  | 195 => {3,17}
  | 201 => {3,683}
  | 205 => {3}
  | 215 => {3,6763365995538079644113691573900682504384080816814065022974359599316993}
  | _ => ∅

theorem allowed {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈levels)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : z∈candidates t := by
  simp only [levels,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Level52.restriction h level only
  · exact Level55.restriction h level only
  · exact Level58.restriction h level only
  · exact Level61.restriction h level only
  · exact Level62.restriction h level only
  · exact Level63.refined h level only
  · exact Level65.restriction h level only
  · exact Level71.restriction h level only
  · exact Level73.restriction h level only
  · exact Level75.restriction h level only
  · exact Level77.restriction h level only
  · exact Level81.restriction h level only
  · exact Level83.restriction h level only
  · exact Level86.refined h level only
  · exact Level88.restriction h level only
  · exact Level90.refined h level only
  · exact Level93.restriction h level only
  · exact Level99.refined h level only
  · exact Level103.restriction h level only
  · exact Level107.restriction h level only
  · exact Level116.restriction h level only
  · exact Level117.restriction h level only
  · exact Level122.refined h level only
  · exact Level125.restriction h level only
  · exact Level132.refined h level only
  · exact Level144.restriction h level only
  · exact Level147.refined h level only
  · exact Level160.restriction h level only
  · exact Level164.refined h level only
  · exact Level178.restriction h level only
  · exact Level184.restriction h level only
  · exact Level195.refined h level only
  · exact Level201.refined h level only
  · exact Level205.refined h level only
  · exact Level215.restriction h level only

theorem some_repeat {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈levels)
    (level : padicValNat 2 n%(2*2^t)=2^t) : ∃p : ℕ,p.Prime ∧ 2<p ∧ p^2∣n := by
  by_contra! no
  have only : Only n 0 := fun p hp gt sq => False.elim (no p hp gt sq)
  have zero := allowed h idx level only
  exact (show ∀t∈levels,0∉candidates t by decide +kernel) t idx zero

theorem four_two_repeats {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (idx : t∈({52,63,99,132} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl
  · exact Level52.two_repeats h level
  · exact Level63.two_repeats h level
  · exact Level99.two_repeats h level
  · exact Level132.two_repeats h level

theorem sixteen_two_repeats {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (idx : t∈({25,27,30,31,32,36,37,38,39,42,43,48,52,63,99,132} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  have union : ({25,27,30,31,32,36,37,38,39,42,43,48,52,63,99,132} : Finset ℕ)={25,27,30,31,32,36,37,38,39,42,43,48}∪{52,63,99,132} := by decide
  rw [union,Finset.mem_union] at idx
  exact idx.elim (fun old => twelve_two_repeated h old level) (fun new => four_two_repeats h new level)

end OMA.FermatPaths.Wide
#print axioms OMA.FermatPaths.Wide.allowed
#print axioms OMA.FermatPaths.Wide.some_repeat
#print axioms OMA.FermatPaths.Wide.four_two_repeats
#print axioms OMA.FermatPaths.Wide.sixteen_two_repeats
