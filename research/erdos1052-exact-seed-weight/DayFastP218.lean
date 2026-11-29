import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate654 : State := ⟨67108351,[31, 127, 9343, 524221, 566911, 786431, 1048573, 67108351],0,349840376242191757964569882038355854199191855274361145065911342758902775152640,175000172500170545548878400945119324066755742273862650045690974765962494017435⟩
theorem qchecked654 : QuickCertified qstate654 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate654 (by decide +kernel)

def qstate655 : State := ⟨566911,[31, 127, 9343, 131071, 524221, 524287, 566911],1,6321688553976952394015425703604918086027079131792135946240,3162296695391588951366590970870561483709308585206605637495⟩
private def qstop655 (s : State) := decide (s ∈ [qstate654])
private theorem qsaved655 (s : State) (h : qstop655 s=true) : QuickCertified s := by
  simp only [qstop655, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked654
theorem qchecked655 : QuickCertified qstate655 := quickReplay qstop655 qsaved655 44 qstate655 (by decide +kernel)

def qstate656 : State := ⟨896927,[31, 103, 131071, 524221, 524287, 699007, 896927],0,6991287697673425966224780618216843690011069864107254636588564480,3497247375394291966651218501930042211158466970184508401312790505⟩
theorem qchecked656 : QuickCertified qstate656 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate656 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked656
