import DayFastP314
import DayFastP315

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate948 : State := ⟨18541,[31, 103, 5503, 18541],1,1574518194125930379278895022080,787629108901267018208206368985⟩
private def qstop948 (s : State) := decide (s ∈ [qstate942,qstate944,qstate945,qstate946,qstate947])
private theorem qsaved948 (s : State) (h : qstop948 s=true) : QuickCertified s := by
  simp only [qstop948, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked942
  · subst s; exact qchecked944
  · subst s; exact qchecked945
  · subst s; exact qchecked946
  · subst s; exact qchecked947
theorem qchecked948 : QuickCertified qstate948 := quickReplay qstop948 qsaved948 44 qstate948 (by decide +kernel)

def qstate949 : State := ⟨131071,[31, 73, 5503, 26161, 131071],1,291186994798202965853463874224783360,145663103240220466857077701324379635⟩
theorem qchecked949 : QuickCertified qstate949 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate949 (by decide +kernel)

def qstate950 : State := ⟨131071,[31, 73, 5503, 52321, 131071],1,15235485941831575579384936827189114961920,7621239224631575046429162410992866882835⟩
theorem qchecked950 : QuickCertified qstate950 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate950 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked950
