import DayFastP215

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate648 : State := ⟨524287,[43, 127, 9343, 131071, 408703, 524221, 524287],1,4557496399378733121266934809575638620159057048501307310080,2279793735342282261572592222708169518807088849395575926135⟩
private def qstop648 (s : State) := decide (s ∈ [qstate646,qstate647])
private theorem qsaved648 (s : State) (h : qstop648 s=true) : QuickCertified s := by
  simp only [qstop648, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked646
  · subst s; exact qchecked647
theorem qchecked648 : QuickCertified qstate648 := quickReplay qstop648 qsaved648 44 qstate648 (by decide +kernel)

def qstate649 : State := ⟨524287,[31, 103, 9343, 131071, 262111, 262127, 524287],0,5575908223999525394969674508205728741822225165844480,2789234786153548743473157404138493990668606513564915⟩
theorem qchecked649 : QuickCertified qstate649 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate649 (by decide +kernel)

def qstate650 : State := ⟨524221,[31, 103, 9343, 131071, 262127, 524221],0,5575206300738294985965333385545012536040364305285120,2788883662635540221009183991887812320889679841665945⟩
theorem qchecked650 : QuickCertified qstate650 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate650 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked650
