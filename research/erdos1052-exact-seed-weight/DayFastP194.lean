import DayFastP193

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate582 : State := ⟨524287,[31, 43, 127, 8191, 9343, 131071, 210943, 524287],1,17119160977518759565381893198237619781023825920,8563537160599882194566088550861815992316457885⟩
private def qstop582 (s : State) := decide (s ∈ [qstate580,qstate581])
private theorem qsaved582 (s : State) (h : qstop582 s=true) : QuickCertified s := by
  simp only [qstop582, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked580
  · subst s; exact qchecked581
theorem qchecked582 : QuickCertified qstate582 := quickReplay qstop582 qsaved582 44 qstate582 (by decide +kernel)

def qstate583 : State := ⟨8126431,[8191, 9343, 210943, 524287, 2097023, 4194271, 8126431],0,310737745860772201333763512763053994044205527356678556296609763310960640,155439949897642997053237897727133583934945456111154532835208675194592605⟩
theorem qchecked583 : QuickCertified qstate583 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate583 (by decide +kernel)

def qstate584 : State := ⟨11184127,[9343, 131071, 210943, 253951, 524287, 1048447, 11184127],1,50978040461312176415797025409303736036675983143111963670699048960,25500675529160989002475618169654828244458711135127571796989945315⟩
theorem qchecked584 : QuickCertified qstate584 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate584 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked584
