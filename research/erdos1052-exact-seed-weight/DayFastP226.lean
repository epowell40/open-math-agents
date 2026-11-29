import DayFastP225

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate678 : State := ⟨1048447,[43, 103, 127, 9343, 63487, 524287, 1048447],1,41213919092958708923708052400539428970886594560,20616395757316258821653162706669010541510591005⟩
private def qstop678 (s : State) := decide (s ∈ [qstate677])
private theorem qsaved678 (s : State) (h : qstop678 s=true) : QuickCertified s := by
  simp only [qstop678, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked677
theorem qchecked678 : QuickCertified qstate678 := quickReplay qstop678 qsaved678 44 qstate678 (by decide +kernel)

def qstate679 : State := ⟨1048573,[43, 103, 127, 8191, 9343, 63487, 1048573],1,41218872084242695156048032270406573519829729280,20618873389342886632702770649179256930053102295⟩
theorem qchecked679 : QuickCertified qstate679 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate679 (by decide +kernel)

def qstate680 : State := ⟨524287,[43, 103, 127, 8191, 9343, 63487, 524287],1,39309454634811367777618014818607531294720,19663746243077865473078908811479274146915⟩
private def qstop680 (s : State) := decide (s ∈ [qstate678,qstate679])
private theorem qsaved680 (s : State) (h : qstop680 s=true) : QuickCertified s := by
  simp only [qstop680, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked678
  · subst s; exact qchecked679
theorem qchecked680 : QuickCertified qstate680 := quickReplay qstop680 qsaved680 44 qstate680 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked680
