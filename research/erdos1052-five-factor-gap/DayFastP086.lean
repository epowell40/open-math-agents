import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate258 : State := ⟨8191,[13, 127, 3967, 6007, 6361, 8191],0,286083013331394974787547749539737679953920,143124052527442641048510320627608991420615⟩
theorem qchecked258 : QuickCertified qstate258 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate258 (by decide +kernel)

def qstate259 : State := ⟨3967,[13, 127, 751, 3181, 3967],0,913647224383653468676093378560,457291018081003826615142942695⟩
private def qstop259 (s : State) := decide (s ∈ [qstate258])
private theorem qsaved259 (s : State) (h : qstop259 s=true) : QuickCertified s := by
  simp only [qstop259, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked258
theorem qchecked259 : QuickCertified qstate259 := quickReplay qstop259 qsaved259 44 qstate259 (by decide +kernel)

def qstate260 : State := ⟨524287,[751, 50893, 52813, 126943, 131071, 524221, 524287],0,53511180961413890449816537487164884750874448852385350430862965487136758755502325760,26767868396326791012453775343115287998024050117953750586156630709801762425952687745⟩
theorem qchecked260 : QuickCertified qstate260 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate260 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked260
