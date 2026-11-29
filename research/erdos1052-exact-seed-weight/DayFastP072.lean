import DayFastP069
import DayFastP070
import DayFastP071

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate216 : State := ⟨4194271,[43, 1663, 6007, 16381, 253951, 524287, 1202743, 4194271],0,226959751439231211102404808139243403325290313523544171156941095032245096116387840,113531800878860592637824184813799537110736008275397565711704472304734774205053555⟩
private def qstop216 (s : State) := decide (s ∈ [qstate214,qstate215])
private theorem qsaved216 (s : State) (h : qstop216 s=true) : QuickCertified s := by
  simp only [qstop216, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked214
  · subst s; exact qchecked215
theorem qchecked216 : QuickCertified qstate216 := quickReplay qstop216 qsaved216 44 qstate216 (by decide +kernel)

def qstate217 : State := ⟨9621943,[43, 1663, 6007, 16381, 131071, 524287, 8126431, 9621943],0,4231116530872945423711573920085214529077916711831887142351062325125875603513401944309760,2116526308852813953998897289659899836905193112465383743099057592104177228463541444307765⟩
theorem qchecked217 : QuickCertified qstate217 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate217 (by decide +kernel)

def qstate218 : State := ⟨1202743,[43, 1663, 6007, 16381, 131071, 253951, 524287, 1202743],0,54111834291917932623922532477446241761452360152976290320928422151030046720,27068303616733537875312345056816676154386783370792580095970067815058868205⟩
private def qstop218 (s : State) := decide (s ∈ [qstate208,qstate210,qstate216,qstate217])
private theorem qsaved218 (s : State) (h : qstop218 s=true) : QuickCertified s := by
  simp only [qstop218, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked208
  · subst s; exact qchecked210
  · subst s; exact qchecked216
  · subst s; exact qchecked217
theorem qchecked218 : QuickCertified qstate218 := quickReplay qstop218 qsaved218 44 qstate218 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked218
