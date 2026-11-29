import DayFastP080

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate243 : State := ⟨9623167,[1117, 16381, 131071, 524287, 6152191, 8126431, 9623167],0,257628563071172559654074618442392461845963904371308178845854761097009730546565120,128873197014281540404183958577839634420384041138287783142232911051517091335864905⟩
private def qstop243 (s : State) := decide (s ∈ [qstate242])
private theorem qsaved243 (s : State) (h : qstop243 s=true) : QuickCertified s := by
  simp only [qstop243, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked242
theorem qchecked243 : QuickCertified qstate243 := quickReplay qstop243 qsaved243 44 qstate243 (by decide +kernel)

def qstate244 : State := ⟨8126431,[1117, 16381, 75181, 131071, 524287, 6152191, 8126431],0,26771699618168628008372566959486986182301286267818267211572609051095203840,13391973454714185091476013933649871650401997714295905198593447567886652215⟩
private def qstop244 (s : State) := decide (s ∈ [qstate243])
private theorem qsaved244 (s : State) (h : qstop244 s=true) : QuickCertified s := by
  simp only [qstop244, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked243
theorem qchecked244 : QuickCertified qstate244 := quickReplay qstop244 qsaved244 44 qstate244 (by decide +kernel)

def qstate245 : State := ⟨2405791,[751, 1117, 16381, 131071, 253951, 524287, 2405791],0,1288262110000371460431262624892850803723402282350607555512888197120,644425642823468483633562327061222967619661092145288858078116352265⟩
theorem qchecked245 : QuickCertified qstate245 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate245 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked245
