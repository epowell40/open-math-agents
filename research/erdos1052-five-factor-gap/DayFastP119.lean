import DayFastP118

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate357 : State := ⟨131071,[37, 61, 823, 5503, 16381, 97927, 131071],0,106508157395654642094953934154097361564467830001719095286824960,53278828184715970605667609810945079686925938796529046569275555⟩
theorem qchecked357 : QuickCertified qstate357 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate357 (by decide +kernel)

def qstate358 : State := ⟨16381,[37, 61, 823, 5503, 12241, 16381],0,8297859177844148444907662654766185412752275207618560,4150931833340202059066735535122632239017874683729915⟩
private def qstop358 (s : State) := decide (s ∈ [qstate356,qstate357])
private theorem qsaved358 (s : State) (h : qstop358 s=true) : QuickCertified s := by
  simp only [qstop358, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked356
  · subst s; exact qchecked357
theorem qchecked358 : QuickCertified qstate358 := quickReplay qstop358 qsaved358 44 qstate358 (by decide +kernel)

def qstate359 : State := ⟨33554167,[5503, 24481, 31231, 1048447, 1048573, 3897721, 33554167],0,30480227485267063443391772988958438609107861391837665465265530184196402347378021206295621282465347979647563857920,15247082300912878962780505808118204438621967016996763738931465595221695412225206362352374632903725424932849682385⟩
theorem qchecked359 : QuickCertified qstate359 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate359 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked359
