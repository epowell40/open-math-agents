import DayFastP220
import DayFastP221

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate666 : State := ⟨260045791,[43, 103, 127, 9343, 524287, 3145327, 33554167, 260045791],0,3789953198315202803034638449115861596470048690619783049736913638132682243469380713185280,1895843079612381465041836614093618881534466947263911185731772814713905641203256036446765⟩
private def qstop666 (s : State) := decide (s ∈ [qstate663,qstate664,qstate665])
private theorem qsaved666 (s : State) (h : qstop666 s=true) : QuickCertified s := by
  simp only [qstop666, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked663
  · subst s; exact qchecked664
  · subst s; exact qchecked665
theorem qchecked666 : QuickCertified qstate666 := quickReplay qstop666 qsaved666 44 qstate666 (by decide +kernel)

def qstate667 : State := ⟨33554167,[43, 103, 127, 9343, 524287, 3145327, 8126431, 33554167],0,14574176221683305696539163568222098346702140408485375720815023371470984016035840,7290420169163135830342420785782373541798517120640153663289911947522756256428915⟩
private def qstop667 (s : State) := decide (s ∈ [qstate662,qstate666])
private theorem qsaved667 (s : State) (h : qstop667 s=true) : QuickCertified s := by
  simp only [qstop667, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked662
  · subst s; exact qchecked666
theorem qchecked667 : QuickCertified qstate667 := quickReplay qstop667 qsaved667 44 qstate667 (by decide +kernel)

def qstate668 : State := ⟨8126431,[43, 103, 127, 9343, 524287, 3145327, 4194271, 8126431],0,434347715660340786770190921384851454123438268786321142601867624060026880,217273168163081975193793986475133581525016464293098191449363411331974245⟩
private def qstop668 (s : State) := decide (s ∈ [qstate667])
private theorem qsaved668 (s : State) (h : qstop668 s=true) : QuickCertified s := by
  simp only [qstop668, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked667
theorem qchecked668 : QuickCertified qstate668 := quickReplay qstop668 qsaved668 44 qstate668 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked668
