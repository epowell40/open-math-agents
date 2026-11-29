import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate933 : State := ⟨1048573,[43, 6143, 18541, 63487, 131071, 210943, 1048573],0,1696126412733217333322756055774071530076166491875615703040,848451569439168311594634092865516618578049375553408112885⟩
theorem qchecked933 : QuickCertified qstate933 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate933 (by decide +kernel)

def qstate934 : State := ⟨63487,[43, 103, 6143, 18541, 63487],0,111586617051535331631246683343421440,55819708766446109906116510151632295⟩
private def qstop934 (s : State) := decide (s ∈ [qstate933])
private theorem qsaved934 (s : State) (h : qstop934 s=true) : QuickCertified s := by
  simp only [qstop934, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked933
theorem qchecked934 : QuickCertified qstate934 := quickReplay qstop934 qsaved934 44 qstate934 (by decide +kernel)

def qstate935 : State := ⟨52321,[31, 43, 73, 6143, 52321],0,129753525349446785116945660206120960,64908262467465095125771049665624685⟩
theorem qchecked935 : QuickCertified qstate935 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate935 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked935
