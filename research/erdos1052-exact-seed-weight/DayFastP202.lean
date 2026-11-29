import DayFastP201

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate606 : State := ⟨786431,[43, 127, 8191, 9343, 131071, 210943, 253951, 786431],0,6521167752844266043721793812218260027945843960053760,3262080312184696080169003857144276781194555180870755⟩
private def qstop606 (s : State) := decide (s ∈ [qstate605])
private theorem qsaved606 (s : State) (h : qstop606 s=true) : QuickCertified s := by
  simp only [qstop606, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked605
theorem qchecked606 : QuickCertified qstate606 := quickReplay qstop606 qsaved606 44 qstate606 (by decide +kernel)

def qstate607 : State := ⟨1048447,[43, 9343, 131071, 210943, 253951, 780287, 1048447],0,6783690403070517661843902065716730521890859800353644216320,3393398608741139545515558998786062339528163356807810914845⟩
theorem qchecked607 : QuickCertified qstate607 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate607 (by decide +kernel)

def qstate608 : State := ⟨1048447,[9343, 131071, 210943, 253951, 699007, 1048447],1,6077055986084005405401828933871237759193895237816806277120,3039919133985722856195469550389086423029683800386469958045⟩
theorem qchecked608 : QuickCertified qstate608 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate608 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked608
