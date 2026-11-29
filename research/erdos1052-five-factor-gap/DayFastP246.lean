import DayFastP245

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate738 : State := ⟨67631071,[73, 524221, 524287, 13393927, 33554167, 65011447, 67631071],0,18782641281248716660575266145242405941982851792891952140053884252901273034699373211683535645173571251948193054720,9395614837166559364150163094508432512200673020519904200134621701919174717383944247030956951947978061692289560655⟩
private def qstop738 (s : State) := decide (s ∈ [qstate737])
private theorem qsaved738 (s : State) (h : qstop738 s=true) : QuickCertified s := by
  simp only [qstop738, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked737
theorem qchecked738 : QuickCertified qstate738 := quickReplay qstop738 qsaved738 44 qstate738 (by decide +kernel)

def qstate739 : State := ⟨13393927,[73, 524221, 524287, 2113471, 4194271, 8126431, 13393927],0,127313389039284062071320878954164320062228552493974191382790049045999364325563447472291840,63685805465373762640856811742155003128455180307472676177885165634009693795139319562714945⟩
private def qstop739 (s : State) := decide (s ∈ [qstate738])
private theorem qsaved739 (s : State) (h : qstop739 s=true) : QuickCertified s := by
  simp only [qstop739, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked738
theorem qchecked739 : QuickCertified qstate739 := quickReplay qstop739 qsaved739 44 qstate739 (by decide +kernel)

def qstate740 : State := ⟨30795487,[127, 524221, 2113471, 4194271, 8126431, 16777183, 30795487],0,4911026494835357210947147092147061183183612311587076053727894969877296798098583052596509681909760,2456636139359152119793864467970362500205505637659390987312537852178752531491652649193758380391735⟩
theorem qchecked740 : QuickCertified qstate740 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate740 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked740
