import DayFastP158
import DayFastP159
import DayFastP160
import DayFastP185
import DayFastP187
import DayFastP188
import DayFastP190
import DayFastP191

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate576 : State := ⟨524287,[43, 103, 127, 8191, 9343, 131071, 507901, 524287],1,10467593750016144607536870830846982152336639231262720,5236210095503527817913030372166838329798206347803945⟩
private def qstop576 (s : State) := decide (s ∈ [qstate557,qstate561,qstate564,qstate565,qstate566,qstate571,qstate572,qstate573,qstate574,qstate575])
private theorem qsaved576 (s : State) (h : qstop576 s=true) : QuickCertified s := by
  simp only [qstop576, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked557
  · subst s; exact qchecked561
  · subst s; exact qchecked564
  · subst s; exact qchecked565
  · subst s; exact qchecked566
  · subst s; exact qchecked571
  · subst s; exact qchecked572
  · subst s; exact qchecked573
  · subst s; exact qchecked574
  · subst s; exact qchecked575
theorem qchecked576 : QuickCertified qstate576 := quickReplay qstop576 qsaved576 44 qstate576 (by decide +kernel)

def qstate577 : State := ⟨507901,[43, 103, 127, 8191, 9343, 131071, 507901],1,19965350627929963316987744962400402359650877440,9987297216035354334387521285415885440223019735⟩
private def qstop577 (s : State) := decide (s ∈ [qstate576])
private theorem qsaved577 (s : State) (h : qstop577 s=true) : QuickCertified s := by
  simp only [qstop577, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked576
theorem qchecked577 : QuickCertified qstate577 := quickReplay qstop577 qsaved577 44 qstate577 (by decide +kernel)

def qstate578 : State := ⟨253951,[43, 103, 127, 8191, 9343, 131071, 253951],1,39309454634811367777618014818607531294720,19663866021203648613386312067540495963235⟩
private def qstop578 (s : State) := decide (s ∈ [qstate475,qstate477,qstate479,qstate480,qstate556,qstate577])
private theorem qsaved578 (s : State) (h : qstop578 s=true) : QuickCertified s := by
  simp only [qstop578, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked475
  · subst s; exact qchecked477
  · subst s; exact qchecked479
  · subst s; exact qchecked480
  · subst s; exact qchecked556
  · subst s; exact qchecked577
theorem qchecked578 : QuickCertified qstate578 := quickReplay qstop578 qsaved578 44 qstate578 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked578
