import DayFiveP002
import DayFiveP004

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state15 : State := ⟨131071,[61, 127, 751, 8191, 13183, 52201, 131071],0,5516783214872751116257192206155809313846722560,2759671839922519609412364730645932543074423915⟩
private def stop15 (s : State) := decide (s ∈ [state8,state13,state14])
private theorem saved15 (s : State) (h : stop15 s=true) : Certified s := by
  simp only [stop15, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact checked8
  · subst s; exact checked13
  · subst s; exact checked14
theorem checked15 : Certified state15 := replay stop15 saved15 44 state15 (by decide +kernel)

def state16 : State := ⟨52201,[61, 127, 751, 8191, 13183, 52201],0,42089715689641961031014955186125254164480,21054785878817737023539644396135930473365⟩
private def stop16 (s : State) := decide (s ∈ [state15])
private theorem saved16 (s : State) (h : stop16 s=true) : Certified s := by
  simp only [stop16, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked15
theorem checked16 : Certified state16 := replay stop16 saved16 44 state16 (by decide +kernel)

def state17 : State := ⟨131071,[43, 127, 607, 8191, 13183, 91621, 131071],0,9682746096185418236345666149044242767581020160,4843659961409573937931653971887722180207693215⟩
theorem checked17 : Certified state17 := replay (fun _ => false) (by intro s h; contradiction) 44 state17 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked17
