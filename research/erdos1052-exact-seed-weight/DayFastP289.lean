import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate867 : State := ⟨260046847,[16381, 18541, 524287, 566911, 67108351, 260046847],1,26100557583221282324198952802433007758059210103714172618289824399360,13056246097200234380489839786121530852619816595931946131124541148555⟩
theorem qchecked867 : QuickCertified qstate867 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate867 (by decide +kernel)

def qstate868 : State := ⟨151887871,[31, 16381, 524287, 566911, 67108351, 151887871],1,15244784467946881160942943041516834577941526415478971601427407831040,7625877590262813918115322129804921912647680420315077147400265887115⟩
theorem qchecked868 : QuickCertified qstate868 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate868 (by decide +kernel)

def qstate869 : State := ⟨67108351,[31, 16381, 18541, 524287, 566911, 67108351],1,100368675044356939578052308491864541876928306793836519096320,50207284755889520092854037896185416363151738563213366440565⟩
private def qstop869 (s : State) := decide (s ∈ [qstate867,qstate868])
private theorem qsaved869 (s : State) (h : qstop869 s=true) : QuickCertified s := by
  simp only [qstop869, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked867
  · subst s; exact qchecked868
theorem qchecked869 : QuickCertified qstate869 := quickReplay qstop869 qsaved869 44 qstate869 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked869
