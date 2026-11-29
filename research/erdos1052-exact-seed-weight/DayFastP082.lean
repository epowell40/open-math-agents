import DayFastP081

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate246 : State := ⟨8126431,[751, 1117, 16381, 75181, 524287, 4194271, 8126431],0,18251671940813187841655920876055461290677075838513274496962557428304445440,9130010088093415795740118022587982202926280629963796734075671240377211415⟩
theorem qchecked246 : QuickCertified qstate246 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate246 (by decide +kernel)

def qstate247 : State := ⟨4194271,[751, 1117, 16381, 75181, 253951, 524287, 4194271],0,2245963781006619859940490596125761132398213119670880713326901329920,1123495675788475383072854248388743127570551036483764734368097291465⟩
private def qstop247 (s : State) := decide (s ∈ [qstate246])
private theorem qsaved247 (s : State) (h : qstop247 s=true) : QuickCertified s := by
  simp only [qstop247, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked246
theorem qchecked247 : QuickCertified qstate247 := quickReplay qstop247 qsaved247 44 qstate247 (by decide +kernel)

def qstate248 : State := ⟨524287,[751, 1117, 16381, 75181, 131071, 253951, 524287],0,535483578796658838516073968527973658455677914944686637711360,267864350154883979378741680828144659124446426204640743139415⟩
private def qstop248 (s : State) := decide (s ∈ [qstate244,qstate245,qstate247])
private theorem qsaved248 (s : State) (h : qstop248 s=true) : QuickCertified s := by
  simp only [qstop248, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked244
  · subst s; exact qchecked245
  · subst s; exact qchecked247
theorem qchecked248 : QuickCertified qstate248 := quickReplay qstop248 qsaved248 44 qstate248 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked248
