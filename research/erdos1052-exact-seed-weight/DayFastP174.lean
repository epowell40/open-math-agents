import DayFastP171
import DayFastP172
import DayFastP173

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate522 : State := ⟨54001663,[43, 127, 9343, 131071, 262111, 507901, 524287, 54001663],1,148163389868965030591559128361541991739721463504582794888043560960,74115568689219961332948266516298547532788344727314231332163789385⟩
private def qstop522 (s : State) := decide (s ∈ [qstate514,qstate515,qstate516,qstate519,qstate521])
private theorem qsaved522 (s : State) (h : qstop522 s=true) : QuickCertified s := by
  simp only [qstop522, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked514
  · subst s; exact qchecked515
  · subst s; exact qchecked516
  · subst s; exact qchecked519
  · subst s; exact qchecked521
theorem qchecked522 : QuickCertified qstate522 := quickReplay qstop522 qsaved522 44 qstate522 (by decide +kernel)

def qstate523 : State := ⟨306151423,[43, 103, 127, 262111, 507901, 524287, 67108351, 306151423],1,56369816506920924068957434151581573138895232448476796708798505027339550720,28197795774488536087229924621969151083967934619946091005653353990010129335⟩
theorem qchecked523 : QuickCertified qstate523 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate523 (by decide +kernel)

def qstate524 : State := ⟨205695487,[103, 127, 262111, 507901, 524287, 67108351, 205695487],1,37873470465587495858830776070593869452695234301320347788723995565243760640,18945394005762833270841383043609878733744648327288588507243967316652082615⟩
theorem qchecked524 : QuickCertified qstate524 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate524 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked524
