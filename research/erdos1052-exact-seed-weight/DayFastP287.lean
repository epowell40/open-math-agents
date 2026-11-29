import DayFastP286

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate861 : State := ⟨2729983,[103, 16381, 18541, 131071, 524287, 786431, 2729983],0,5664052181204509892413355122831444901772950901266149539840,2833321459095996448458713104554180795197470645903004621045⟩
private def qstop861 (s : State) := decide (s ∈ [qstate860])
private theorem qsaved861 (s : State) (h : qstop861 s=true) : QuickCertified s := by
  simp only [qstop861, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked860
theorem qchecked861 : QuickCertified qstate861 := quickReplay qstop861 qsaved861 44 qstate861 (by decide +kernel)

def qstate862 : State := ⟨2373247,[31, 43, 103, 16381, 131071, 524287, 786431, 2373247],0,4923911829131321170069205613860550446538460364796309012480,2463081877372568357867171883210956225610200363144154380405⟩
theorem qchecked862 : QuickCertified qstate862 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate862 (by decide +kernel)

def qstate863 : State := ⟨6378103,[31, 103, 16381, 524287, 786431, 4194271, 6378103],0,55502856072622140149064113015231193851728858308782663597429882880,27764120734640615319229728963610357247446433521158824181030012995⟩
theorem qchecked863 : QuickCertified qstate863 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate863 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked863
