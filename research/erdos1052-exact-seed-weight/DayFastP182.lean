import DayFastP180
import DayFastP181

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate546 : State := ⟨67108351,[43, 103, 127, 9343, 253951, 524221, 16777183, 67108351],1,3188340713522834965832929491463998962853419788110910657810280850621726720,1594899297463466215846422395272123251163573901624825052151758641692555735⟩
private def qstop546 (s : State) := decide (s ∈ [qstate545])
private theorem qsaved546 (s : State) (h : qstop546 s=true) : QuickCertified s := by
  simp only [qstop546, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked545
theorem qchecked546 : QuickCertified qstate546 := quickReplay qstop546 qsaved546 44 qstate546 (by decide +kernel)

def qstate547 : State := ⟨16777183,[43, 103, 127, 9343, 131071, 253951, 524221, 16777183],1,47510341388249780978572227365440280262781893200281697542062735360,23766033194042664166288669427626425378319516473066445220085330985⟩
private def qstop547 (s : State) := decide (s ∈ [qstate544,qstate546])
private theorem qsaved547 (s : State) (h : qstop547 s=true) : QuickCertified s := by
  simp only [qstop547, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked544
  · subst s; exact qchecked546
theorem qchecked547 : QuickCertified qstate547 := quickReplay qstop547 qsaved547 44 qstate547 (by decide +kernel)

def qstate548 : State := ⟨524287,[43, 103, 127, 9343, 131071, 253951, 524221, 524287],1,2831842422914940968554211920513018171749317001010521047040,1416568752575606057720695388947383203623606923347408514295⟩
private def qstop548 (s : State) := decide (s ∈ [qstate540,qstate542,qstate547])
private theorem qsaved548 (s : State) (h : qstop548 s=true) : QuickCertified s := by
  simp only [qstop548, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked540
  · subst s; exact qchecked542
  · subst s; exact qchecked547
theorem qchecked548 : QuickCertified qstate548 := quickReplay qstop548 qsaved548 44 qstate548 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked548
