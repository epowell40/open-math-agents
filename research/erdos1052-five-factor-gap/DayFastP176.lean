import DayFastP174
import DayFastP175

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate528 : State := ⟨306151423,[103, 127, 131071, 507901, 524287, 90166183, 306151423],1,75737983361732222437106557107517526501784533252614061686034555329566474240,37886307383698938992604323514679660315177483038945401769004789738121169055⟩
theorem qchecked528 : QuickCertified qstate528 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate528 (by decide +kernel)

def qstate529 : State := ⟨90166183,[103, 127, 9343, 131071, 507901, 524287, 90166183],1,247387330008735227823426870970613308340465315792926253663398133760,123750224684400500051258371954977522071414585712852955672869074785⟩
private def qstop529 (s : State) := decide (s ∈ [qstate528])
private theorem qsaved529 (s : State) (h : qstop529 s=true) : QuickCertified s := by
  simp only [qstop529, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked528
theorem qchecked529 : QuickCertified qstate529 := quickReplay qstop529 qsaved529 44 qstate529 (by decide +kernel)

def qstate530 : State := ⟨524287,[43, 103, 127, 9343, 131071, 262111, 507901, 524287],1,2743681933004231695370704287214964185913261182184734064640,1372468264342525179881002303879022161461737664029239827895⟩
private def qstop530 (s : State) := decide (s ∈ [qstate522,qstate526,qstate527,qstate529])
private theorem qsaved530 (s : State) (h : qstop530 s=true) : QuickCertified s := by
  simp only [qstop530, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked522
  · subst s; exact qchecked526
  · subst s; exact qchecked527
  · subst s; exact qchecked529
theorem qchecked530 : QuickCertified qstate530 := quickReplay qstop530 qsaved530 44 qstate530 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked530
