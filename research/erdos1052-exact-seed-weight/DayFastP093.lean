import DayFastP092

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate279 : State := ⟨1048447,[37, 3967, 5503, 13183, 131071, 524287, 770047, 1048447],0,10231610357141018479053108574987564158196892606318939996160,5118146071151354009459226919377212062767090471871384651835⟩
private def qstop279 (s : State) := decide (s ∈ [qstate278])
private theorem qsaved279 (s : State) (h : qstop279 s=true) : QuickCertified s := by
  simp only [qstop279, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked278
theorem qchecked279 : QuickCertified qstate279 := quickReplay qstop279 qsaved279 44 qstate279 (by decide +kernel)

def qstate280 : State := ⟨2031103,[37, 47, 5503, 13183, 131071, 524287, 1048447, 2031103],0,26987232903443098607981171354372119026307894261480874311680,13499801751781032304099183781805284031133717498658374073915⟩
theorem qchecked280 : QuickCertified qstate280 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate280 (by decide +kernel)

def qstate281 : State := ⟨33554167,[37, 3967, 5503, 1048447, 1048573, 2478403, 33554167],0,4859599153476083124084214822945617030750239087068520798921985074357638759710720,2430910611256654785884279651559603134630336505898338171911752168980849875018315⟩
theorem qchecked281 : QuickCertified qstate281 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate281 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked281
