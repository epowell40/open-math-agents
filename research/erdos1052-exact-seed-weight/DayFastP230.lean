import DayFastP229

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate690 : State := ⟨699007,[9343, 210943, 253951, 524221, 524287, 699007],1,3185726443136929481630557567371848000600142149358801820204400640,1593594007115619121449369524842343354557804853617853112238251145⟩
theorem qchecked690 : QuickCertified qstate690 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate690 (by decide +kernel)

def qstate691 : State := ⟨524287,[43, 127, 9343, 210943, 253951, 524221, 524287],1,4557496399378733121266934809575638620159057048501307310080,2279796922084641672328559692309724158066807419121486783735⟩
private def qstop691 (s : State) := decide (s ∈ [qstate690])
private theorem qsaved691 (s : State) (h : qstop691 s=true) : QuickCertified s := by
  simp only [qstop691, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked690
theorem qchecked691 : QuickCertified qstate691 := quickReplay qstop691 qsaved691 44 qstate691 (by decide +kernel)

def qstate692 : State := ⟨262111,[43, 127, 9343, 210943, 253951, 262111],1,16582162760057605543523161708029535875005153280,8294928734821751126149332319529830875632895805⟩
private def qstop692 (s : State) := decide (s ∈ [qstate689,qstate691])
private theorem qsaved692 (s : State) (h : qstop692 s=true) : QuickCertified s := by
  simp only [qstop692, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked689
  · subst s; exact qchecked691
theorem qchecked692 : QuickCertified qstate692 := quickReplay qstop692 qsaved692 44 qstate692 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked692
