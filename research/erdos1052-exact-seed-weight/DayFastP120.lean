import DayFastP119

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate360 : State := ⟨1048447,[5503, 24481, 31231, 131071, 524287, 974431, 1048447],0,27190932718807936763273562228814823679186304949214820962677897383151537561272320,13601709989775602685330320409450319325027018420570252451093390524648635137274985⟩
private def qstop360 (s : State) := decide (s ∈ [qstate359])
private theorem qsaved360 (s : State) (h : qstop360 s=true) : QuickCertified s := by
  simp only [qstop360, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked359
theorem qchecked360 : QuickCertified qstate360 := quickReplay qstop360 qsaved360 44 qstate360 (by decide +kernel)

def qstate361 : State := ⟨1948861,[5503, 24481, 31231, 131071, 262111, 1948861],0,25268256912346588733838482395349748089345159833877894597514330124818550011985920,12639912053659619968122243522103113185301285608465837689807204299568560045773915⟩
theorem qchecked361 : QuickCertified qstate361 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate361 (by decide +kernel)

def qstate362 : State := ⟨131071,[37, 823, 5503, 8191, 24481, 31231, 131071],0,50763990535055026582676127327261152429212844381236887803658240,25393750500388454209742442857292503093317165263658908706207415⟩
private def qstop362 (s : State) := decide (s ∈ [qstate360,qstate361])
private theorem qsaved362 (s : State) (h : qstop362 s=true) : QuickCertified s := by
  simp only [qstop362, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked360
  · subst s; exact qchecked361
theorem qchecked362 : QuickCertified qstate362 := quickReplay qstop362 qsaved362 44 qstate362 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked362
