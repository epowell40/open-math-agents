import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate51 : State := ⟨33554167,[607, 524287, 6152191, 7995391, 8999383, 33548287, 33554167],0,3764568605009454378736460708833793708745364420657335104940160376470204128041172711349388574720,1883144988089386721201296595888783946663371876739380941080860412172564412600054306032668813095⟩
theorem qchecked51 : QuickCertified qstate51 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate51 (by decide +kernel)

def qstate52 : State := ⟨49217527,[607, 16381, 524287, 7995391, 8999383, 33554167, 49217527],0,5522867835311708339638206264293638149475729379809371164715626670827817289442072366663671480320,2762696625798034616914010770301455716414702940107229720281475370689845285882474804410405222495⟩
theorem qchecked52 : QuickCertified qstate52 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate52 (by decide +kernel)

def qstate53 : State := ⟨8999383,[607, 16381, 524287, 4194271, 6152191, 7995391, 8999383],0,3344247251505119484447698254909325376523763957760156800068160780718624032686080,1672888313851286551489617483993703270801378585060531183066194721128585348283055⟩
private def qstop53 (s : State) := decide (s ∈ [qstate51,qstate52])
private theorem qsaved53 (s : State) (h : qstop53 s=true) : QuickCertified s := by
  simp only [qstop53, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked51
  · subst s; exact qchecked52
theorem qchecked53 : QuickCertified qstate53 := quickReplay qstop53 qsaved53 44 qstate53 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked53
