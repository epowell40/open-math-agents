import DayFiveP003

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state12 : State := ⟨1048573,[61, 127, 751, 13183, 52201, 131071, 262111, 1048573],0,794953682051717930977461304009005020809034316399098345438576640,397658664240863622044511032659844333886536436348416632461318815⟩
private def stop12 (s : State) := decide (s ∈ [state11])
private theorem saved12 (s : State) (h : stop12 s=true) : Certified s := by
  simp only [stop12, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked11
theorem checked12 : Certified state12 := replay stop12 saved12 44 state12 (by decide +kernel)

def state13 : State := ⟨524287,[61, 127, 751, 13183, 52201, 131071, 262111, 524287],0,758128355320385524509916614382013115725770729008251535360,379237939791377063918783940326371491433153854188899230155⟩
private def stop13 (s : State) := decide (s ∈ [state9,state10,state12])
private theorem saved13 (s : State) (h : stop13 s=true) : Certified s := by
  simp only [stop13, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact checked9
  · subst s; exact checked10
  · subst s; exact checked12
theorem checked13 : Certified state13 := replay stop13 saved13 44 state13 (by decide +kernel)

def state14 : State := ⟨524221,[61, 127, 751, 13183, 52201, 131071, 524221],0,758032918324972420558238043641219481567373243526770851840,379190199328565224437319323160465145255517200687331448865⟩
theorem checked14 : Certified state14 := replay (fun _ => false) (by intro s h; contradiction) 44 state14 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked14
