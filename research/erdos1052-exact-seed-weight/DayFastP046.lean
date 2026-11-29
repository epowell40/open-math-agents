import DayFastP045

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate138 : State := ⟨2096893,[11, 127, 6007, 7933, 9343, 13183, 1048573, 2096893],0,2919948619145062824218561853540020100919846039033498532957668642620702720,1460641903616416658503230516505795180351808439896085305203614818884763915⟩
theorem qchecked138 : QuickCertified qstate138 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate138 (by decide +kernel)

def qstate139 : State := ⟨524287,[11, 127, 6007, 7933, 8191, 9343, 13183, 524287],0,1266638696800780529020828851325581020461767675284029440,633610453447245108051347911001602713035690553334773005⟩
private def qstop139 (s : State) := decide (s ∈ [qstate137,qstate138])
private theorem qsaved139 (s : State) (h : qstop139 s=true) : QuickCertified s := by
  simp only [qstop139, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked137
  · subst s; exact qchecked138
theorem qchecked139 : QuickCertified qstate139 := quickReplay qstop139 qsaved139 44 qstate139 (by decide +kernel)

def qstate140 : State := ⟨13183,[11, 127, 6007, 7933, 8191, 9343, 13183],0,2415921586610375459710748388911401787684951162880,1208518337184109291383055294145387379499569040115⟩
private def qstop140 (s : State) := decide (s ∈ [qstate139])
private theorem qsaved140 (s : State) (h : qstop140 s=true) : QuickCertified s := by
  simp only [qstop140, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked139
theorem qchecked140 : QuickCertified qstate140 := quickReplay qstop140 qsaved140 44 qstate140 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked140
