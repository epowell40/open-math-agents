import DayFastP237

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate714 : State := ⟨1048447,[31, 50221, 52321, 131071, 1048447],1,29984031893598016277320027943694287193937703821922795520,14998880764197279379933970529819114404499055861802759215⟩
private def qstop714 (s : State) := decide (s ∈ [qstate713])
private theorem qsaved714 (s : State) (h : qstop714 s=true) : QuickCertified s := by
  simp only [qstop714, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked713
theorem qchecked714 : QuickCertified qstate714 := quickReplay qstop714 qsaved714 44 qstate714 (by decide +kernel)

def qstate715 : State := ⟨1048447,[50221, 52321, 253951, 524287, 1048447],1,30458019469772013718631902945428206485899471043939751071580160,15236010257110938601004272978627891815545847082330824559537105⟩
theorem qchecked715 : QuickCertified qstate715 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate715 (by decide +kernel)

def qstate716 : State := ⟨253951,[8191, 50221, 52321, 253951],1,55409578533075704791565775451818002836816228515840,27717604000780122036363801418074224094666266116945⟩
private def qstop716 (s : State) := decide (s ∈ [qstate715])
private theorem qsaved716 (s : State) (h : qstop716 s=true) : QuickCertified s := by
  simp only [qstop716, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked715
theorem qchecked716 : QuickCertified qstate716 := quickReplay qstop716 qsaved716 44 qstate716 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked716
