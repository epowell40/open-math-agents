import DayFastP283

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate852 : State := ⟨16777183,[103, 127, 16381, 25111, 63487, 131071, 16777183],1,3805760085926182227541267733559826311843620700526120796160,1903750301737674324659052506198218405603880280910466368015⟩
private def qstop852 (s : State) := decide (s ∈ [qstate851])
private theorem qsaved852 (s : State) (h : qstop852 s=true) : QuickCertified s := by
  simp only [qstop852, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked851
theorem qchecked852 : QuickCertified qstate852 := quickReplay qstop852 qsaved852 44 qstate852 (by decide +kernel)

def qstate853 : State := ⟨524287,[103, 127, 16381, 25111, 63487, 131071, 524287],1,226841410687644733916089120412569017055759816458240,113472583671387164618699844079796852999927358538705⟩
private def qstop853 (s : State) := decide (s ∈ [qstate849,qstate850,qstate852])
private theorem qsaved853 (s : State) (h : qstop853 s=true) : QuickCertified s := by
  simp only [qstop853, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked849
  · subst s; exact qchecked850
  · subst s; exact qchecked852
theorem qchecked853 : QuickCertified qstate853 := quickReplay qstop853 qsaved853 44 qstate853 (by decide +kernel)

def qstate854 : State := ⟨50221,[31, 103, 127, 16381, 50221],1,2611228355275629926348449088741006376960,1306218384436011135383752428966809008195⟩
theorem qchecked854 : QuickCertified qstate854 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate854 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked854
