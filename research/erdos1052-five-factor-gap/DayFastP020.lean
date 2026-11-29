import DayFastP014
import DayFastP015
import DayFastP019

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate60 : State := ⟨524287,[43, 61, 607, 751, 16381, 26161, 131071, 524287],0,1801189316368254598960966272442036795187835583856640,901007088186614952416119364587311621643507076769335⟩
private def qstop60 (s : State) := decide (s ∈ [qstate42,qstate43,qstate45,qstate59])
private theorem qsaved60 (s : State) (h : qstop60 s=true) : QuickCertified s := by
  simp only [qstop60, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked42
  · subst s; exact qchecked43
  · subst s; exact qchecked45
  · subst s; exact qchecked59
theorem qchecked60 : QuickCertified qstate60 := quickReplay qstop60 qsaved60 44 qstate60 (by decide +kernel)

def qstate61 : State := ⟨6152191,[16381, 26161, 131071, 499711, 3340927, 6152191],0,35286307974951496163536970661797673290025495392462563263758991360,17651223914135284758727878986181591670848024258160366204921828535⟩
theorem qchecked61 : QuickCertified qstate61 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate61 (by decide +kernel)

def qstate62 : State := ⟨13363711,[16381, 26161, 499711, 4194271, 6152191, 13363711],0,592001494090863046867322148046397802982007258442938960581651808837959680,296136132789425185295161653270886897252378841733376619573866319109200105⟩
theorem qchecked62 : QuickCertified qstate62 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate62 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked62
