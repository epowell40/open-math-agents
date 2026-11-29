import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate186 : State := ⟨2405791,[1663, 5503, 6007, 131071, 262111, 507901, 524287, 2405791],0,515257126142345119308149236884784923691927808742616357691709522194019461093130240,257746596508168260256807216502910375603043363090354407629225310945773660178130085⟩
theorem qchecked186 : QuickCertified qstate186 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate186 (by decide +kernel)

def qstate187 : State := ⟨507901,[1663, 5503, 6007, 75181, 131071, 262111, 507901],0,408503717318246887334786483146468905369587497983066821465646500413440,204345912068161363195339889304456519870390006741813681305415550200005⟩
private def qstop187 (s : State) := decide (s ∈ [qstate186])
private theorem qsaved187 (s : State) (h : qstop187 s=true) : QuickCertified s := by
  simp only [qstop187, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked186
theorem qchecked187 : QuickCertified qstate187 := quickReplay qstop187 qsaved187 44 qstate187 (by decide +kernel)

def qstate188 : State := ⟨8126431,[5503, 6007, 524221, 524287, 3405823, 4194271, 4811581, 8126431],0,297047510380237765232868545068972063814199382801565357514340201691580560103895795203899349116409320916910080,148591682758473657109734893886858922520613769678921913256179846264080861493146146985835497053978351800481455⟩
theorem qchecked188 : QuickCertified qstate188 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate188 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked188
