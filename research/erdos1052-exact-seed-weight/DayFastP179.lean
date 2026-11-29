import DayFastP176
import DayFastP177
import DayFastP178

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate537 : State := ⟨536866807,[43, 103, 127, 9343, 507901, 524221, 536866807],1,98837605887013604827041589894649082748477197869097116133959389395088834560,49441399699111356757420899245434692340972285424224460235608116713085151245⟩
theorem qchecked537 : QuickCertified qstate537 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate537 (by decide +kernel)

def qstate538 : State := ⟨67108351,[43, 103, 127, 9343, 507901, 524221, 67108351],1,184100794487957252941294873075202449000119966196712828135874232320,92092487474479599848721694663150766072547087874301121089067659035⟩
private def qstop538 (s : State) := decide (s ∈ [qstate536,qstate537])
private theorem qsaved538 (s : State) (h : qstop538 s=true) : QuickCertified s := by
  simp only [qstop538, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked536
  · subst s; exact qchecked537
theorem qchecked538 : QuickCertified qstate538 := quickReplay qstop538 qsaved538 44 qstate538 (by decide +kernel)

def qstate539 : State := ⟨507901,[43, 103, 127, 9343, 131071, 262111, 507901],1,5233157983787978544942291807584694263292810787553280,2617780460592242759940647591641643148622295925760585⟩
private def qstop539 (s : State) := decide (s ∈ [qstate530,qstate531,qstate532,qstate534,qstate538])
private theorem qsaved539 (s : State) (h : qstop539 s=true) : QuickCertified s := by
  simp only [qstop539, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked530
  · subst s; exact qchecked531
  · subst s; exact qchecked532
  · subst s; exact qchecked534
  · subst s; exact qchecked538
theorem qchecked539 : QuickCertified qstate539 := quickReplay qstop539 qsaved539 44 qstate539 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked539
