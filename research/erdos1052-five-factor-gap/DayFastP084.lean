import DayFastP083

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate252 : State := ⟨4194271,[751, 16381, 75181, 253951, 571903, 4194271],0,2449942913461322640188992183469214047742972709640989996861473423360,1225532098775015281716911850219950830150243758510461832697202000585⟩
private def qstop252 (s : State) := decide (s ∈ [qstate251])
private theorem qsaved252 (s : State) (h : qstop252 s=true) : QuickCertified s := by
  simp only [qstop252, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked251
theorem qchecked252 : QuickCertified qstate252 := quickReplay qstop252 qsaved252 44 qstate252 (by decide +kernel)

def qstate253 : State := ⟨571903,[751, 16381, 75181, 131071, 253951, 571903],0,584116364761589768185990842622799391108390850579311498362880,292191920544718088487108212659589909700695009576267683394135⟩
private def qstop253 (s : State) := decide (s ∈ [qstate249,qstate250,qstate252])
private theorem qsaved253 (s : State) (h : qstop253 s=true) : QuickCertified s := by
  simp only [qstop253, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked249
  · subst s; exact qchecked250
  · subst s; exact qchecked252
theorem qchecked253 : QuickCertified qstate253 := quickReplay qstop253 qsaved253 44 qstate253 (by decide +kernel)

def qstate254 : State := ⟨507901,[751, 1117, 16381, 75181, 131071, 507901],0,518747674251519427108747483755674127725516747200462785085440,259492551423200895712543470340282136528209672022696038775045⟩
theorem qchecked254 : QuickCertified qstate254 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate254 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked254
