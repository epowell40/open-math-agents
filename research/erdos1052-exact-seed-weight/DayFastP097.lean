import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate291 : State := ⟨67108351,[43, 3967, 15241, 16381, 770047, 1048573, 67108351],0,18010466413622907129076734130233320224310846388996642066570240149422080,9009350920927636994064816318615604915931301026537537879898433618922135⟩
theorem qchecked291 : QuickCertified qstate291 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate291 (by decide +kernel)

def qstate292 : State := ⟨524287,[43, 47, 3967, 15241, 16381, 131071, 524287],0,332377413420885072255623054141965395033637540331520,166265074766749458276864771158830413031582634860835⟩
private def qstop292 (s : State) := decide (s ∈ [qstate291])
private theorem qsaved292 (s : State) (h : qstop292 s=true) : QuickCertified s := by
  simp only [qstop292, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked291
theorem qchecked292 : QuickCertified qstate292 := quickReplay qstop292 qsaved292 44 qstate292 (by decide +kernel)

def qstate293 : State := ⟨770047,[43, 7621, 7933, 8191, 131071, 524287, 770047],0,8132660038193363117949250418010771377023187744194560,4068195790575289204696006876014200866313927139464885⟩
theorem qchecked293 : QuickCertified qstate293 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate293 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked293
