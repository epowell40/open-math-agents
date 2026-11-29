import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate600 : State := ⟨290257567,[127, 8191, 9343, 1048573, 67108351, 195034351, 290257567],0,211103581054414766222599018246722975405331830617840846848030137817360129341636735884328960,105600054234211948835618822220706938190069023018141447782371092988582572987637503587107895⟩
theorem qchecked600 : QuickCertified qstate600 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate600 (by decide +kernel)

def qstate601 : State := ⟨195034351,[43, 127, 8191, 9343, 210943, 1048573, 67108351, 195034351],0,727297422454854876419963038644087913688203404976647660907949651866993281434910720,363814991373547718174109900882297887483047162102552343733974360050301713538574185⟩
private def qstop601 (s : State) := decide (s ∈ [qstate600])
private theorem qsaved601 (s : State) (h : qstop601 s=true) : QuickCertified s := by
  simp only [qstop601, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked600
theorem qchecked601 : QuickCertified qstate601 := quickReplay qstop601 qsaved601 44 qstate601 (by decide +kernel)

def qstate602 : State := ⟨12189647,[43, 127, 8191, 9343, 131071, 210943, 1048573, 12189647],0,55567948422976200770393544122804206472264251734297170520236359680,27796679125880576590696306504438222605972070554673833484902612185⟩
private def qstop602 (s : State) := decide (s ∈ [qstate601])
private theorem qsaved602 (s : State) (h : qstop602 s=true) : QuickCertified s := by
  simp only [qstop602, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked601
theorem qchecked602 : QuickCertified qstate602 := quickReplay qstop602 qsaved602 44 qstate602 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked602
