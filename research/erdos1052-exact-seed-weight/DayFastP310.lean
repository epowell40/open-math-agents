import DayFastP309

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate930 : State := ⟨131071,[31, 43, 73, 127, 6143, 13183, 131071],0,163802682296297291906581399307550720,81938964600383567220042962637979805⟩
private def qstop930 (s : State) := decide (s ∈ [qstate928,qstate929])
private theorem qsaved930 (s : State) (h : qstop930 s=true) : QuickCertified s := by
  simp only [qstop930, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked928
  · subst s; exact qchecked929
theorem qchecked930 : QuickCertified qstate930 := quickReplay qstop930 qsaved930 44 qstate930 (by decide +kernel)

def qstate931 : State := ⟨253951,[43, 73, 127, 6143, 13183, 253951],0,317367696949076003069001461158379520,158757329990859971153780244332290205⟩
theorem qchecked931 : QuickCertified qstate931 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate931 (by decide +kernel)

def qstate932 : State := ⟨149503,[31, 43, 127, 6143, 13183, 149503],0,186837434494214098580944408585175040,93461719408955027810103554892126365⟩
theorem qchecked932 : QuickCertified qstate932 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate932 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked932
