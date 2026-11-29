import DayFastP022
import DayFastP023
import DayFastP026

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate81 : State := ⟨751,[43, 61, 103, 127, 607, 751],0,7465376440595534313506734080,3735259924873740168741040205⟩
private def qstop81 (s : State) := decide (s ∈ [qstate67,qstate68,qstate69,qstate80])
private theorem qsaved81 (s : State) (h : qstop81 s=true) : QuickCertified s := by
  simp only [qstop81, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked67
  · subst s; exact qchecked68
  · subst s; exact qchecked69
  · subst s; exact qchecked80
theorem qchecked81 : QuickCertified qstate81 := quickReplay qstop81 qsaved81 44 qstate81 (by decide +kernel)

def qstate82 : State := ⟨8191,[43, 47, 61, 127, 607, 823, 8191],0,67011760335531250648015511224320,33528772381810097349315471428315⟩
theorem qchecked82 : QuickCertified qstate82 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate82 (by decide +kernel)

def qstate83 : State := ⟨4194271,[127, 607, 823, 5503, 8191, 31231, 770047, 1048573, 4194271],0,2680912039546555356681708300090888645704823741992884763589249482096640,1341069080021343555772414371226127094262332347497517768407323546027215⟩
theorem qchecked83 : QuickCertified qstate83 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate83 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked83
