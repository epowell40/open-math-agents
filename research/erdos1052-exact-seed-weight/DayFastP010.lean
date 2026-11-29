import DayFastP009

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate30 : State := ⟨20983,[103, 127, 751, 8191, 19423, 20983],0,24926919000661743911571963751006218485760,12469287691692311768088709514501256756395⟩
private def qstop30 (s : State) := decide (s ∈ [qstate29])
private theorem qsaved30 (s : State) (h : qstop30 s=true) : QuickCertified s := by
  simp only [qstop30, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked29
theorem qchecked30 : QuickCertified qstate30 := quickReplay qstop30 qsaved30 44 qstate30 (by decide +kernel)

def qstate31 : State := ⟨6152191,[43, 26161, 131071, 155383, 499711, 524287, 2096893, 6152191],0,2242902727914929984186727069526783772748143736976746056258233310833256426750607360,1121964409035391653884386207566875265114680797724911751068123959134234906628274865⟩
theorem qchecked31 : QuickCertified qstate31 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate31 (by decide +kernel)

def qstate32 : State := ⟨2096893,[43, 751, 26161, 131071, 155383, 499711, 524287, 2096893],0,364569689618745641258713490984478991024360705416337145566691239615612846080,182368266693181608614619768399075266862599161457261608273885508290336712015⟩
private def qstop32 (s : State) := decide (s ∈ [qstate31])
private theorem qsaved32 (s : State) (h : qstop32 s=true) : QuickCertified s := by
  simp only [qstop32, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked31
theorem qchecked32 : QuickCertified qstate32 := quickReplay qstop32 qsaved32 44 qstate32 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked32
