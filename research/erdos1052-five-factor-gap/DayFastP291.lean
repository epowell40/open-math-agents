import DayFastP290

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate873 : State := ⟨6291437,[103, 16381, 18541, 2729983, 4194271, 6291437],0,199283648779698581187623470376884392327027658514377740415354428645703680,99687392629058233483831127433896829428056031133103907624556129005772845⟩
theorem qchecked873 : QuickCertified qstate873 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate873 (by decide +kernel)

def qstate874 : State := ⟨4194271,[103, 16381, 18541, 1048573, 2729983, 4194271],1,31675373544124345052374905447194169651998105761254857858466447360,15844932187838522977156272475413300558847848453875308236346661185⟩
private def qstop874 (s : State) := decide (s ∈ [qstate872,qstate873])
private theorem qsaved874 (s : State) (h : qstop874 s=true) : QuickCertified s := by
  simp only [qstop874, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked872
  · subst s; exact qchecked873
theorem qchecked874 : QuickCertified qstate874 := quickReplay qstop874 qsaved874 44 qstate874 (by decide +kernel)

def qstate875 : State := ⟨1226111,[43, 16381, 18541, 131071, 1048573, 1226111],0,3391838732103950971007493860557963843470185482166300835840,1696694856490761524671856430147180498595103426224923494495⟩
theorem qchecked875 : QuickCertified qstate875 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate875 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked875
