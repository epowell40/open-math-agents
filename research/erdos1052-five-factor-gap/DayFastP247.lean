import DayFastP246

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate741 : State := ⟨67631071,[127, 13183, 524221, 8126431, 16777183, 33554167, 38273023, 67631071],0,13850667712290578825717592088643216731011525623888813908859220053815782959634434655093196020044451671871408046080,6928500506104818532768851811785151599192825041345438529258701867349795851091401282201176950559230455090659401455⟩
theorem qchecked741 : QuickCertified qstate741 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate741 (by decide +kernel)

def qstate742 : State := ⟨16252861,[73, 127, 13183, 524221, 524287, 2113471, 4194271, 16252861],0,154488432579882200325745547038981919217068516132408533486672157870182617113598474175119360,77279541982105776539534572806646856168571561594093402720290984937541949116563188412732635⟩
theorem qchecked742 : QuickCertified qstate742 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate742 (by decide +kernel)

def qstate743 : State := ⟨8126431,[73, 127, 13183, 524221, 524287, 2113471, 4194271, 8126431],0,9505306362650602726199579313414580103926835540251835860457817082934846620465889280,4754826979822554105368560821792966553308464374001192941986705290689556079791932535⟩
private def qstop743 (s : State) := decide (s ∈ [qstate739,qstate740,qstate741,qstate742])
private theorem qsaved743 (s : State) (h : qstop743 s=true) : QuickCertified s := by
  simp only [qstop743, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked739
  · subst s; exact qchecked740
  · subst s; exact qchecked741
  · subst s; exact qchecked742
theorem qchecked743 : QuickCertified qstate743 := quickReplay qstop743 qsaved743 44 qstate743 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked743
