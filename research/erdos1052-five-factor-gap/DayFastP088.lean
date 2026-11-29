import DayFastP087

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate264 : State := ⟨262111,[751, 3181, 3301, 7933, 131071, 262111],0,6736504099838280418368347609803489259422902952919040,3369802405724773723079969970031976970210689420677385⟩
private def qstop264 (s : State) := decide (s ∈ [qstate263])
private theorem qsaved264 (s : State) (h : qstop264 s=true) : QuickCertified s := by
  simp only [qstop264, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked263
theorem qchecked264 : QuickCertified qstate264 := quickReplay qstop264 qsaved264 44 qstate264 (by decide +kernel)

def qstate265 : State := ⟨8191,[751, 3181, 3301, 7933, 8191],0,196082008984897221925373249993642984079360,98087253855969281926320583462553443652585⟩
private def qstop265 (s : State) := decide (s ∈ [qstate264])
private theorem qsaved265 (s : State) (h : qstop265 s=true) : QuickCertified s := by
  simp only [qstop265, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked264
theorem qchecked265 : QuickCertified qstate265 := quickReplay qstop265 qsaved265 44 qstate265 (by decide +kernel)

def qstate266 : State := ⟨3967,[751, 3181, 3301, 3967],0,3016863134914823753568460336005120,1509517650685393631656586853836195⟩
private def qstop266 (s : State) := decide (s ∈ [qstate262,qstate265])
private theorem qsaved266 (s : State) (h : qstop266 s=true) : QuickCertified s := by
  simp only [qstop266, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked262
  · subst s; exact qchecked265
theorem qchecked266 : QuickCertified qstate266 := quickReplay qstop266 qsaved266 44 qstate266 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked266
