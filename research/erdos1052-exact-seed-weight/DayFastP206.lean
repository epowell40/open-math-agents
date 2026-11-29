import DayFastP201
import DayFastP202
import DayFastP203
import DayFastP204
import DayFastP205

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate618 : State := ⟨253951,[43, 127, 8191, 9343, 131071, 210943, 253951],1,8292093598485649164481854517896347081433415680,4147954890110761249453548826463194839972680605⟩
private def qstop618 (s : State) := decide (s ∈ [qstate604,qstate606,qstate607,qstate609,qstate610,qstate614,qstate615,qstate617])
private theorem qsaved618 (s : State) (h : qstop618 s=true) : QuickCertified s := by
  simp only [qstop618, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst s; exact qchecked604
  · subst s; exact qchecked606
  · subst s; exact qchecked607
  · subst s; exact qchecked609
  · subst s; exact qchecked610
  · subst s; exact qchecked614
  · subst s; exact qchecked615
  · subst s; exact qchecked617
theorem qchecked618 : QuickCertified qstate618 := quickReplay qstop618 qsaved618 44 qstate618 (by decide +kernel)

def qstate619 : State := ⟨2096893,[9343, 131071, 210943, 338581, 524287, 2096893],1,12742942234883634430554662680460995229827123760806634181655265280,6374388387688886285000726781023461739172884835881768178436937635⟩
theorem qchecked619 : QuickCertified qstate619 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate619 (by decide +kernel)

def qstate620 : State := ⟨1048447,[9343, 131071, 210943, 338581, 524287, 1048447],1,6077055986084005405401828933871237759193895237816806277120,3039920676776967773272516423595987844478895602151262929695⟩
private def qstop620 (s : State) := decide (s ∈ [qstate619])
private theorem qsaved620 (s : State) (h : qstop620 s=true) : QuickCertified s := by
  simp only [qstop620, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked619
theorem qchecked620 : QuickCertified qstate620 := quickReplay qstop620 qsaved620 44 qstate620 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked620
