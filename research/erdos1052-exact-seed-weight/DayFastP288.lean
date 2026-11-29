import DayFastP287

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate864 : State := ⟨4194271,[31, 43, 103, 16381, 18541, 524287, 786431, 4194271],0,8702093298043139489268928981909230995877279252389528862720,4353037374065708145388954829298046338769761717733129142165⟩
private def qstop864 (s : State) := decide (s ∈ [qstate863])
private theorem qsaved864 (s : State) (h : qstop864 s=true) : QuickCertified s := by
  simp only [qstop864, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked863
theorem qchecked864 : QuickCertified qstate864 := quickReplay qstop864 qsaved864 44 qstate864 (by decide +kernel)

def qstate865 : State := ⟨786431,[31, 43, 103, 16381, 18541, 131071, 524287, 786431],0,2074756548464939681849181212355619996957107038453760,1037853151135372069517910223087169698564961996431115⟩
private def qstop865 (s : State) := decide (s ∈ [qstate861,qstate862,qstate864])
private theorem qsaved865 (s : State) (h : qstop865 s=true) : QuickCertified s := by
  simp only [qstop865, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked861
  · subst s; exact qchecked862
  · subst s; exact qchecked864
theorem qchecked865 : QuickCertified qstate865 := quickReplay qstop865 qsaved865 44 qstate865 (by decide +kernel)

def qstate866 : State := ⟨4194271,[43, 16381, 524287, 1226111, 2373247, 4194271],0,32198513706373999545051183295354869543708256646065233442331688960,16106623269211122929179977124559359255221242046990438580345986155⟩
theorem qchecked866 : QuickCertified qstate866 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate866 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked866
