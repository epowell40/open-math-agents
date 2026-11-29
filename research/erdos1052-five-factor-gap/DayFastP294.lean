import DayFastP291
import DayFastP292
import DayFastP293

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate882 : State := ⟨2373247,[31, 43, 103, 16381, 131071, 1048573, 2373247],1,6565203250019767716196883147364569122223688174636745359360,3284103949872507722500580499871141908643942857521073547615⟩
private def qstop882 (s : State) := decide (s ∈ [qstate876,qstate877,qstate881])
private theorem qsaved882 (s : State) (h : qstop882 s=true) : QuickCertified s := by
  simp only [qstop882, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked876
  · subst s; exact qchecked877
  · subst s; exact qchecked881
theorem qchecked882 : QuickCertified qstate882 := quickReplay qstop882 qsaved882 44 qstate882 (by decide +kernel)

def qstate883 : State := ⟨4194271,[31, 43, 103, 16381, 18541, 1048573, 4194271],1,11602768933489846479823656639450696286863991056817497047040,5804040606787120277729301785180823675036748746741392981695⟩
theorem qchecked883 : QuickCertified qstate883 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate883 (by decide +kernel)

def qstate884 : State := ⟨1048573,[31, 43, 103, 16381, 18541, 131071, 1048573],1,2766336788241164731286777929388150383872097722040320,1383802002013489418716459137995809921446837542624545⟩
private def qstop884 (s : State) := decide (s ∈ [qstate874,qstate875,qstate882,qstate883])
private theorem qsaved884 (s : State) (h : qstop884 s=true) : QuickCertified s := by
  simp only [qstop884, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked874
  · subst s; exact qchecked875
  · subst s; exact qchecked882
  · subst s; exact qchecked883
theorem qchecked884 : QuickCertified qstate884 := quickReplay qstop884 qsaved884 44 qstate884 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked884
