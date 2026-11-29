import DayFastP013

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate42 : State := ⟨6152191,[61, 16381, 26161, 131071, 524287, 3340927, 6152191],0,37021700170440914007645346268115591648551339428157443424271728640,18519318630709041906820469211260484864919719786512852261566887095⟩
private def qstop42 (s : State) := decide (s ∈ [qstate41])
private theorem qsaved42 (s : State) (h : qstop42 s=true) : QuickCertified s := by
  simp only [qstop42, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked41
theorem qchecked42 : QuickCertified qstate42 := quickReplay qstop42 qsaved42 44 qstate42 (by decide +kernel)

def qstate43 : State := ⟨4194271,[61, 751, 16381, 26161, 524287, 3340927, 4194271],0,25239634981690355775091977263170869637188293786347496395757322240,12625589984534394967185153422444577080729726698780490945091660695⟩
theorem qchecked43 : QuickCertified qstate43 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate43 (by decide +kernel)

def qstate44 : State := ⟨7995391,[43, 607, 16381, 26161, 131071, 524287, 6152191, 7995391],0,88599037563557766084577560602719141670246767021969524004969512960,44319793131099062410048234561093127549514055022335651259803502135⟩
theorem qchecked44 : QuickCertified qstate44 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate44 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked44
