import DayFastP302

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate909 : State := ⟨528383,[73, 16381, 52321, 253951, 524287, 528383],0,199386632195389001394674950259280835736340867112910192640,99738919136070819707862480929483667264511144856992737095⟩
private def qstop909 (s : State) := decide (s ∈ [qstate908])
private theorem qsaved909 (s : State) (h : qstop909 s=true) : QuickCertified s := by
  simp only [qstop909, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked908
theorem qchecked909 : QuickCertified qstate909 := quickReplay qstop909 qsaved909 44 qstate909 (by decide +kernel)

def qstate910 : State := ⟨602687,[16381, 52321, 253951, 524287, 602687],0,227425377347865579715801115139492203261763801550663188480,113764731184313488733120700408506183909486922100874520455⟩
theorem qchecked910 : QuickCertified qstate910 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate910 (by decide +kernel)

def qstate911 : State := ⟨1674271,[43, 73, 16381, 253951, 1048573, 1674271],1,662478027874624633194287617027023780256309890901198456624250880,331390646886106951787589811849600574196788830711125624929595595⟩
theorem qchecked911 : QuickCertified qstate911 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate911 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked911
