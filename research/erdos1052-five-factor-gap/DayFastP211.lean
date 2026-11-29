import DayFastP210

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate633 : State := ⟨12484543,[43, 103, 8191, 9343, 524287, 4194271, 8126431, 12484543],0,1710767747313352169970043525575798873114620016566793933600585999628369920,855775197603048691101873019995250448642455385304959736586733557556653085⟩
theorem qchecked633 : QuickCertified qstate633 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate633 (by decide +kernel)

def qstate634 : State := ⟨4194271,[43, 103, 8191, 9343, 195071, 253951, 524287, 4194271],0,16862364159020963249136423000959994428832154351596459786240,8435040919200875671296534605227951011731339214498985725245⟩
private def qstop634 (s : State) := decide (s ∈ [qstate631,qstate632,qstate633])
private theorem qsaved634 (s : State) (h : qstop634 s=true) : QuickCertified s := by
  simp only [qstop634, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked631
  · subst s; exact qchecked632
  · subst s; exact qchecked633
theorem qchecked634 : QuickCertified qstate634 := quickReplay qstop634 qsaved634 44 qstate634 (by decide +kernel)

def qstate635 : State := ⟨524287,[43, 103, 8191, 9343, 131071, 195071, 253951, 524287],0,4020331575782630036663435991027762250238457198673920,2011086293470516252120221751343189558264437184554595⟩
private def qstop635 (s : State) := decide (s ∈ [qstate634])
private theorem qsaved635 (s : State) (h : qstop635 s=true) : QuickCertified s := by
  simp only [qstop635, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked634
theorem qchecked635 : QuickCertified qstate635 := quickReplay qstop635 qsaved635 44 qstate635 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked635
