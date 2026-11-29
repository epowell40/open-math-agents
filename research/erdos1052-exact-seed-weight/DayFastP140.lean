import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate420 : State := ⟨1048447,[1663, 12553, 131071, 249727, 524287, 1048447],1,2711324853925742770977702109699694677439074701266293075476480,1356287522482168981991563708225581940645341121565428812882205⟩
theorem qchecked420 : QuickCertified qstate420 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate420 (by decide +kernel)

def qstate421 : State := ⟨524287,[1663, 8191, 12553, 131071, 249727, 524287],1,2586036554913303064126882887563040491697322805962997760,1293615721616990636619269937560584312459610377601756515⟩
private def qstop421 (s : State) := decide (s ∈ [qstate420])
private theorem qsaved421 (s : State) (h : qstop421 s=true) : QuickCertified s := by
  simp only [qstop421, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked420
theorem qchecked421 : QuickCertified qstate421 := quickReplay qstop421 qsaved421 44 qstate421 (by decide +kernel)

def qstate422 : State := ⟨33554167,[1663, 249727, 262111, 1606783, 16777183, 33554167],1,2571586846426447756666817602234534129312430280816263167641107327190925456876231584645120,1286381399017075187709154973594954536153032269497344389181150550582216023791323902979045⟩
theorem qchecked422 : QuickCertified qstate422 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate422 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked422
