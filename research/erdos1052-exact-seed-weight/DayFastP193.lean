import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate579 : State := ⟨1048447,[31, 131071, 210943, 524287, 699007, 896927, 1048447],0,11253020225004087329561293671224281890845444269139721126244515840,5629091272627067801082277754619356079432060420066476244368941955⟩
theorem qchecked579 : QuickCertified qstate579 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate579 (by decide +kernel)

def qstate580 : State := ⟨699007,[31, 8191, 9343, 131071, 210943, 524287, 699007],1,11966430476573433086278466400713682127893902508687360,5985972420019441853177057859672265411341150276820195⟩
private def qstop580 (s : State) := decide (s ∈ [qstate579])
private theorem qsaved580 (s : State) (h : qstop580 s=true) : QuickCertified s := by
  simp only [qstop580, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked579
theorem qchecked580 : QuickCertified qstate580 := quickReplay qstop580 qsaved580 44 qstate580 (by decide +kernel)

def qstate581 : State := ⟨1048447,[31, 43, 127, 9343, 131071, 210943, 524287, 1048447],1,17948550088557588428805515159905835984174868238172160,8978414845419464687246231842885418391696213320154595⟩
theorem qchecked581 : QuickCertified qstate581 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate581 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked581
