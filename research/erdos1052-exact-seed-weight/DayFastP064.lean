import DayFastP063

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate192 : State := ⟨2405791,[1663, 5503, 6007, 131071, 253951, 524221, 524287, 2405791],0,531813462401393267075058986296993755227641906814054349582918258135611338276208640,266028573615937896479990659286695989984274484284513473928580809506782648414237285⟩
private def qstop192 (s : State) := decide (s ∈ [qstate189,qstate190,qstate191])
private theorem qsaved192 (s : State) (h : qstop192 s=true) : QuickCertified s := by
  simp only [qstop192, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked189
  · subst s; exact qchecked190
  · subst s; exact qchecked191
theorem qchecked192 : QuickCertified qstate192 := quickReplay qstop192 qsaved192 44 qstate192 (by decide +kernel)

def qstate193 : State := ⟨65011447,[1663, 5503, 75181, 524221, 1048573, 33554167, 49209343, 65011447],0,848087616252483402844798076747321324542459608770556701324911944880417496527533983225162593190877857796890085682053120,424237701912603017973808203341333843587659879372660004674051943443419029925299634661281573192033891185991491843177985⟩
theorem qchecked193 : QuickCertified qstate193 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate193 (by decide +kernel)

def qstate194 : State := ⟨33554167,[1663, 5503, 6007, 75181, 524221, 1048573, 8126431, 33554167],0,265096080675088797449367572871596659679558398209528837623028473979600305583341848292652098569119989760,132608652586996125297426427224878257493460250774856608479168916152167928112091224681104878427500841785⟩
private def qstop194 (s : State) := decide (s ∈ [qstate193])
private theorem qsaved194 (s : State) (h : qstop194 s=true) : QuickCertified s := by
  simp only [qstop194, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked193
theorem qchecked194 : QuickCertified qstate194 := quickReplay qstop194 qsaved194 44 qstate194 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked194
