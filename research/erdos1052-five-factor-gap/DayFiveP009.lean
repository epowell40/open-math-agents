import DayFiveP008

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state27 : State := ⟨131071,[43, 103, 127, 751, 8191, 19423, 31231, 131071],0,4862840747541932796989857388311645870683586560,2432576840384960461346292400970980833039043565⟩
private def stop27 (s : State) := decide (s ∈ [state26])
private theorem saved27 (s : State) (h : stop27 s=true) : Certified s := by
  simp only [stop27, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked26
theorem checked27 : Certified state27 := replay stop27 saved27 44 state27 (by decide +kernel)

def state28 : State := ⟨155383,[43, 103, 127, 751, 8191, 31231, 155383],0,5764828847626157270259643557933172469866168320,2883788841082591201450900291750836682256988245⟩
theorem checked28 : Certified state28 := replay (fun _ => false) (by intro s h; contradiction) 44 state28 (by decide +kernel)

def state29 : State := ⟨4194271,[103, 127, 751, 8191, 19423, 20983, 524287, 4194271],0,7184640424989413334390689419222323467230600254520735825920,3593964929588798446629428844280483284031036936642528062965⟩
theorem checked29 : Certified state29 := replay (fun _ => false) (by intro s h; contradiction) 44 state29 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked29
