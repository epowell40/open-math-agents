import DayFastP220
import DayFastP223

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate672 : State := ⟨507901,[43, 103, 127, 9343, 131071, 196583, 507901],0,3924868487840983908706718855688520697469608090664960,1963332848619878061116902096850911007495361888565505⟩
theorem qchecked672 : QuickCertified qstate672 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate672 (by decide +kernel)

def qstate673 : State := ⟨253951,[43, 103, 127, 9343, 131071, 196583, 253951],0,7727609829929757923195259825101142932041236480,3865581774046276855365321385173313317940626005⟩
private def qstop673 (s : State) := decide (s ∈ [qstate661,qstate671,qstate672])
private theorem qsaved673 (s : State) (h : qstop673 s=true) : QuickCertified s := by
  simp only [qstop673, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked661
  · subst s; exact qchecked671
  · subst s; exact qchecked672
theorem qchecked673 : QuickCertified qstate673 := quickReplay qstop673 qsaved673 44 qstate673 (by decide +kernel)

def qstate674 : State := ⟨1048573,[103, 9343, 131071, 196583, 338581, 1048573],0,5664041377882325893332902369087085253173513620704890716160,2833317740963218585272119718475172422950477867389191616405⟩
theorem qchecked674 : QuickCertified qstate674 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate674 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked674
