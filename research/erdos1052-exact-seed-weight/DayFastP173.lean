import DayFastP172

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate519 : State := ⟨805304831,[43, 127, 9343, 131071, 262111, 507901, 54001663, 805304831],0,119316693786977385974410384483258008918901780894352178867406378667574558720,59685625517741172483056438498650760566437584909399528146843065275007018935⟩
private def qstop519 (s : State) := decide (s ∈ [qstate517,qstate518])
private theorem qsaved519 (s : State) (h : qstop519 s=true) : QuickCertified s := by
  simp only [qstop519, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked517
  · subst s; exact qchecked518
theorem qchecked519 : QuickCertified qstate519 := quickReplay qstop519 qsaved519 44 qstate519 (by decide +kernel)

def qstate520 : State := ⟨68718952447,[43, 127, 9343, 262111, 507901, 524287, 1296039911, 2147483647, 68718952447],0,28337770441852245613603350140558864014236806032082888641983651883802843574033364687689697198080,14175363906770823767954487775950167841685895025490215127101050855943253208113945570996351739615⟩
theorem qchecked520 : QuickCertified qstate520 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate520 (by decide +kernel)

def qstate521 : State := ⟨1296039911,[43, 127, 9343, 131071, 262111, 507901, 524287, 1296039911],0,192025666767395129778961600664489587158653332464990697083414026598765035520,96056735047691025345377712703387849593824275882225655644770969031958144735⟩
private def qstop521 (s : State) := decide (s ∈ [qstate520])
private theorem qsaved521 (s : State) (h : qstop521 s=true) : QuickCertified s := by
  simp only [qstop521, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked520
theorem qchecked521 : QuickCertified qstate521 := quickReplay qstop521 qsaved521 44 qstate521 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked521
