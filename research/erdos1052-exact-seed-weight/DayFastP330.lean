import DayFastP329

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate990 : State := ⟨131071,[61, 127, 823, 4201, 9343, 16381, 131071],0,2375394815378251994109692914675231014094488207360,1188246798751689760182531711594723314625478895135⟩
theorem qchecked990 : QuickCertified qstate990 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate990 (by decide +kernel)

def qstate991 : State := ⟨823,[11, 61, 73, 127, 191, 823],0,3439379789060636033459159040,1721407431102819354531281645⟩
private def qstop991 (s : State) := decide (s ∈ [qstate987,qstate988,qstate989,qstate990])
private theorem qsaved991 (s : State) (h : qstop991 s=true) : QuickCertified s := by
  simp only [qstop991, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked987
  · subst s; exact qchecked988
  · subst s; exact qchecked989
  · subst s; exact qchecked990
theorem qchecked991 : QuickCertified qstate991 := quickReplay qstop991 qsaved991 44 qstate991 (by decide +kernel)

def qstate992 : State := ⟨50145301,[11, 73, 127, 487, 524287, 1685503, 50145301],0,5716284087049227004631920746828652135996655340782937943572480,2859448961773883809952377150781335715831420769684694726597295⟩
theorem qchecked992 : QuickCertified qstate992 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate992 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked992
