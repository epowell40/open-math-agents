import DayFastP158

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate477 : State := ⟨1048447,[103, 9343, 131071, 253951, 262127, 524287, 1048447],0,5664052181204509892413355122831444901772950901266149539840,2833323959916171662324702928134268023493586859799992884205⟩
private def qstop477 (s : State) := decide (s ∈ [qstate476])
private theorem qsaved477 (s : State) (h : qstop477 s=true) : QuickCertified s := by
  simp only [qstop477, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked476
theorem qchecked477 : QuickCertified qstate477 := quickReplay qstop477 qsaved477 44 qstate477 (by decide +kernel)

def qstate478 : State := ⟨4194271,[103, 8191, 9343, 253951, 524287, 2097013, 4194271],0,49820722302473328564314675779897806302042500930835753437941910858629120,24921759320497270404475746278842035881317756590597384567735073124219915⟩
theorem qchecked478 : QuickCertified qstate478 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate478 (by decide +kernel)

def qstate479 : State := ⟨1048507,[103, 8191, 9343, 131071, 253951, 524287, 1048507],0,5664376320437807366960061112358221515104376376877792624640,2833486103961216352518617815749653499422660637693952235105⟩
private def qstop479 (s : State) := decide (s ∈ [qstate478])
private theorem qsaved479 (s : State) (h : qstop479 s=true) : QuickCertified s := by
  simp only [qstop479, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked478
theorem qchecked479 : QuickCertified qstate479 := quickReplay qstop479 qsaved479 44 qstate479 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked479
