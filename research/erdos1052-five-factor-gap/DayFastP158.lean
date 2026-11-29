import DayFastP157

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate474 : State := ⟨699007,[103, 8191, 9343, 131071, 253951, 524287, 699007],1,14406188146554424298043978967849481396687804961914880,7206419184501771938657206072359032883174584859174115⟩
private def qstop474 (s : State) := decide (s ∈ [qstate472,qstate473])
private theorem qsaved474 (s : State) (h : qstop474 s=true) : QuickCertified s := by
  simp only [qstop474, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked472
  · subst s; exact qchecked473
theorem qchecked474 : QuickCertified qstate474 := quickReplay qstop474 qsaved474 44 qstate474 (by decide +kernel)

def qstate475 : State := ⟨524287,[43, 103, 127, 8191, 9343, 131071, 253951, 524287],1,20609475351575982389391793753218105367446159360,10309509324658797320566469394954604007076588445⟩
private def qstop475 (s : State) := decide (s ∈ [qstate471,qstate474])
private theorem qsaved475 (s : State) (h : qstop475 s=true) : QuickCertified s := by
  simp only [qstop475, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked471
  · subst s; exact qchecked474
theorem qchecked475 : QuickCertified qstate475 := quickReplay qstop475 qsaved475 44 qstate475 (by decide +kernel)

def qstate476 : State := ⟨4194271,[103, 9343, 253951, 262127, 524287, 2096893, 4194271],0,49815020563936171945921273304949902339042302164336431685306028256133120,24918907144723734981296615473994852983659030886832680677607112166152615⟩
theorem qchecked476 : QuickCertified qstate476 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate476 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked476
