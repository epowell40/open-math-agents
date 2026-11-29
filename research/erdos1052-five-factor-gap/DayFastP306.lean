import DayFastP146
import DayFastP155
import DayFastP236
import DayFastP241
import DayFastP271
import DayFastP278
import DayFastP280
import DayFastP281
import DayFastP282
import DayFastP285
import DayFastP286
import DayFastP297
import DayFastP305

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate918 : State := ⟨16381,[31, 43, 73, 103, 127, 16381],1,2070472881923556895714065776640,1035777392923327584191887570345⟩
private def qstop918 (s : State) := decide (s ∈ [qstate845,qstate846,qstate847,qstate855,qstate856,qstate857,qstate858,qstate859,qstate893,qstate917])
private theorem qsaved918 (s : State) (h : qstop918 s=true) : QuickCertified s := by
  simp only [qstop918, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked845
  · subst s; exact qchecked846
  · subst s; exact qchecked847
  · subst s; exact qchecked855
  · subst s; exact qchecked856
  · subst s; exact qchecked857
  · subst s; exact qchecked858
  · subst s; exact qchecked859
  · subst s; exact qchecked893
  · subst s; exact qchecked917
theorem qchecked918 : QuickCertified qstate918 := quickReplay qstop918 qsaved918 44 qstate918 (by decide +kernel)

def qstate919 : State := ⟨8191,[31, 43, 73, 103, 127, 8191],1,126387063967986625303019520,63230412851677405786697245⟩
private def qstop919 (s : State) := decide (s ∈ [qstate439,qstate466,qstate708,qstate709,qstate725,qstate814,qstate834,qstate835,qstate840,qstate844,qstate918])
private theorem qsaved919 (s : State) (h : qstop919 s=true) : QuickCertified s := by
  simp only [qstop919, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked439
  · subst s; exact qchecked466
  · subst s; exact qchecked708
  · subst s; exact qchecked709
  · subst s; exact qchecked725
  · subst s; exact qchecked814
  · subst s; exact qchecked834
  · subst s; exact qchecked835
  · subst s; exact qchecked840
  · subst s; exact qchecked844
  · subst s; exact qchecked918
theorem qchecked919 : QuickCertified qstate919 := quickReplay qstop919 qsaved919 44 qstate919 (by decide +kernel)

def qstate920 : State := ⟨50221,[31, 103, 127, 6143, 50221],0,119547141158388624390265951444008960,59802449230131021744906882362991935⟩
theorem qchecked920 : QuickCertified qstate920 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate920 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked920
