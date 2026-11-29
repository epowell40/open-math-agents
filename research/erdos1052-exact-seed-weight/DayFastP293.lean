import DayFastP292

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate879 : State := ⟨2147477503,[43, 131071, 33548287, 52314103, 607551103, 2147477503],1,466606274347125422392861151736279761105524223094580538267701087924327219908966945702841494881777819320320,233409814574788414735171353981386308066471148943067683225574198318919959148758490153007358581433831448965⟩
theorem qchecked879 : QuickCertified qstate879 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate879 (by decide +kernel)

def qstate880 : State := ⟨6291437,[31, 43, 103, 16381, 131071, 4746493, 6291437],0,196051889903632498041090703918604186629225270584261312506094103214161920,98070771536862718089026934744680001956783249139973233193571863327698215⟩
theorem qchecked880 : QuickCertified qstate880 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate880 (by decide +kernel)

def qstate881 : State := ⟨4746493,[31, 43, 103, 16381, 131071, 1048573, 4746493],1,31161697834999327346322208677667043151220002578784264027730083840,15587976409342208797294947838574875971385114265623772946239764195⟩
private def qstop881 (s : State) := decide (s ∈ [qstate878,qstate879,qstate880])
private theorem qsaved881 (s : State) (h : qstop881 s=true) : QuickCertified s := by
  simp only [qstop881, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked878
  · subst s; exact qchecked879
  · subst s; exact qchecked880
theorem qchecked881 : QuickCertified qstate881 := quickReplay qstop881 qsaved881 44 qstate881 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked881
