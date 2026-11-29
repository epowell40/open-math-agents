import DayFastP255
import DayFastP256
import DayFastP258

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate777 : State := ⟨524287,[43, 127, 8191, 13183, 28031, 131071, 253951, 524287],0,815145969105533255465224226527282503493230495006720,407759877775831123497181345359121003145833527111395⟩
private def qstop777 (s : State) := decide (s ∈ [qstate765,qstate770,qstate776])
private theorem qsaved777 (s : State) (h : qstop777 s=true) : QuickCertified s := by
  simp only [qstop777, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked765
  · subst s; exact qchecked770
  · subst s; exact qchecked776
theorem qchecked777 : QuickCertified qstate777 := quickReplay qstop777 qsaved777 44 qstate777 (by decide +kernel)

def qstate778 : State := ⟨1048447,[13183, 28031, 131071, 253951, 699007, 1048447],0,1139447997390751013512842925100857079848855357090651176960,569984974610996179573086524085942025401452379619599879965⟩
theorem qchecked778 : QuickCertified qstate778 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate778 (by decide +kernel)

def qstate779 : State := ⟨1048447,[43, 127, 13183, 28031, 131071, 253951, 1048447],0,1630092927964702855350500888546135494656506588037120,815420982352102596358958528435254618911473532624995⟩
theorem qchecked779 : QuickCertified qstate779 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate779 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked779
