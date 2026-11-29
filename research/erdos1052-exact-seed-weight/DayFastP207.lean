import DayFastP206

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate621 : State := ⟨524287,[8191, 9343, 131071, 210943, 338581, 524287],1,5796239762090256651166132162845689780698609027645440,2899450975373068713318380827639344520494498627161185⟩
private def qstop621 (s : State) := decide (s ∈ [qstate620])
private theorem qsaved621 (s : State) (h : qstop621 s=true) : QuickCertified s := by
  simp only [qstop621, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked620
theorem qchecked621 : QuickCertified qstate621 := quickReplay qstop621 qsaved621 44 qstate621 (by decide +kernel)

def qstate622 : State := ⟨4194271,[31, 43, 127, 9343, 262111, 524287, 1265657, 4194271],0,23820031956739368724200332054397546852059730958827193933800407040,11915463676271727182840522619014420106726680092757464142287661045⟩
theorem qchecked622 : QuickCertified qstate622 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate622 (by decide +kernel)

def qstate623 : State := ⟨6291437,[31, 43, 127, 9343, 131071, 210943, 262111, 6291437],0,29601818133153639013492707263261733266538381986932280342851092480,14807677827400583102248731505371861164834848781994892669903504235⟩
theorem qchecked623 : QuickCertified qstate623 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate623 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked623
