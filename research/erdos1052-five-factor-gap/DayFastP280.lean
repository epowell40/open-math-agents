import DayFastP278
import DayFastP279

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate840 : State := ⟨18541,[31, 43, 103, 8191, 18541],1,2343468940094408006368587939840,1172355084682950780691153619545⟩
private def qstop840 (s : State) := decide (s ∈ [qstate836,qstate839])
private theorem qsaved840 (s : State) (h : qstop840 s=true) : QuickCertified s := by
  simp only [qstop840, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked836
  · subst s; exact qchecked839
theorem qchecked840 : QuickCertified qstate840 := quickReplay qstop840 qsaved840 44 qstate840 (by decide +kernel)

def qstate841 : State := ⟨262111,[33023, 52321, 63487, 131071, 149503, 262111],0,1863068691233714829031842735222720129120369062303032840028160,931964762483910027808939848311511816501267604840523881966835⟩
theorem qchecked841 : QuickCertified qstate841 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate841 (by decide +kernel)

def qstate842 : State := ⟨52321,[31, 73, 8191, 33023, 52321],0,5713307228186840842269351310195918110720,2858070377996785082117421686981443148435⟩
private def qstop842 (s : State) := decide (s ∈ [qstate841])
private theorem qsaved842 (s : State) (h : qstop842 s=true) : QuickCertified s := by
  simp only [qstop842, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked841
theorem qchecked842 : QuickCertified qstate842 := quickReplay qstop842 qsaved842 44 qstate842 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked842
