import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate540 : State := ⟨12855967,[103, 127, 131071, 253951, 524221, 524287, 12855967],1,36406075570036947813621954715333905199427723386847226244072734720,18211361136343156483057355137359723202139371027525813395295548265⟩
theorem qchecked540 : QuickCertified qstate540 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate540 (by decide +kernel)

def qstate541 : State := ⟨54001663,[43, 127, 9343, 131071, 524221, 524287, 32505727, 54001663],1,4970912548088869521073171800828433023601936962643161721715198183268679680,2486592821480529704245248323039247350918180805494228096079357239676594295⟩
theorem qchecked541 : QuickCertified qstate541 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate541 (by decide +kernel)

def qstate542 : State := ⟨32505727,[43, 103, 127, 9343, 131071, 524221, 524287, 32505727],1,92051099538134038259879765942553789149940582620623722293357445120,46046597147953197371815166563282455781374377405640787323148867465⟩
private def qstop542 (s : State) := decide (s ∈ [qstate541])
private theorem qsaved542 (s : State) (h : qstop542 s=true) : QuickCertified s := by
  simp only [qstop542, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked541
theorem qchecked542 : QuickCertified qstate542 := quickReplay qstop542 qsaved542 44 qstate542 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked542
