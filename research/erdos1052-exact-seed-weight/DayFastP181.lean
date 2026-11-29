import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate543 : State := ⟨2147483647,[43, 127, 9343, 253951, 524221, 16777183, 54001663, 402650111, 2147483647],0,2218467052624825427366737218531461479746244318851992789653419719043355328695421568590807040,1109740720443939922306013738954097532000528120690055932198277935261745077395338749054590935⟩
theorem qchecked543 : QuickCertified qstate543 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate543 (by decide +kernel)

def qstate544 : State := ⟨54001663,[43, 127, 9343, 131071, 253951, 524221, 16777183, 54001663],1,2565637492173558220478448621920111226816579501885496936016097701831639040,1283405315391505557930096687149085113174658034901482751383008875095428055⟩
private def qstop544 (s : State) := decide (s ∈ [qstate543])
private theorem qsaved544 (s : State) (h : qstop544 s=true) : QuickCertified s := by
  simp only [qstop544, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked543
theorem qchecked544 : QuickCertified qstate544 := quickReplay qstop544 qsaved544 44 qstate544 (by decide +kernel)

def qstate545 : State := ⟨536866807,[43, 103, 127, 253951, 524221, 16777183, 306151423, 536866807],1,524043770942165151127346627543054191095544762142034425970470887781570557107248604370698240,262141694670224169239221687734895555411696950203707125412750551685482912093848468911880335⟩
theorem qchecked545 : QuickCertified qstate545 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate545 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked545
