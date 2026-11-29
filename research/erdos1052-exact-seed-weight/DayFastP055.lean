import DayFastP054

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate165 : State := ⟨3405823,[37, 43, 127, 751, 63463, 131071, 262111, 1048573, 3405823],0,126773739617487902685067517226742066183067396553025729254801894832865280,63415865468372696206311414252294415772690912694007487278460013944279645⟩
private def qstop165 (s : State) := decide (s ∈ [qstate164])
private theorem qsaved165 (s : State) (h : qstop165 s=true) : QuickCertified s := by
  simp only [qstop165, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked164
theorem qchecked165 : QuickCertified qstate165 := quickReplay qstop165 qsaved165 44 qstate165 (by decide +kernel)

def qstate166 : State := ⟨6152191,[43, 127, 1663, 131071, 262111, 1048573, 4696261, 6152191],0,1075447708162575424179254340320641986919988858354901247645297550522953110650880,537969786185266279134259357621124354480240673447823321210775223417196300222865⟩
theorem qchecked166 : QuickCertified qstate166 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate166 (by decide +kernel)

def qstate167 : State := ⟨4696261,[43, 127, 751, 1663, 131071, 262111, 1048573, 4696261],0,174807240762735529739522814034516800990604463962584595481626313112944640,87443609306873970449594194591995657234998177632622804007673887793340015⟩
private def qstop167 (s : State) := decide (s ∈ [qstate166])
private theorem qsaved167 (s : State) (h : qstop167 s=true) : QuickCertified s := by
  simp only [qstop167, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked166
theorem qchecked167 : QuickCertified qstate167 := quickReplay qstop167 qsaved167 44 qstate167 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked167
