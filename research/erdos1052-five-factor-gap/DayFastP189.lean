import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate567 : State := ⟨4194271,[103, 9343, 507901, 699007, 1048447, 1048573, 4194271],1,33738951122082265774510716698368804188772928139774635154668677857623345725440,16877193446724769970433576290683204334944364077311473235673154654798669265115⟩
theorem qchecked567 : QuickCertified qstate567 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate567 (by decide +kernel)

def qstate568 : State := ⟨536866807,[103, 9343, 507901, 699007, 1048573, 2096893, 536866807],1,607707492904940112417856494547644131024147475849651580620879132039585899849180459724523438080,303992683762809090399551614977451868963545538489722933612678957363926605007159694884988835065⟩
theorem qchecked568 : QuickCertified qstate568 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate568 (by decide +kernel)

def qstate569 : State := ⟨67108351,[103, 9343, 507901, 699007, 1048573, 2096893, 67108351],1,1131952066787001129743629996488149684649805126059593500928221161401331966585612533760,566234827333642719318930840470924977419111587000615095976084357481848575166539761295⟩
private def qstop569 (s : State) := decide (s ∈ [qstate568])
private theorem qsaved569 (s : State) (h : qstop569 s=true) : QuickCertified s := by
  simp only [qstop569, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked568
theorem qchecked569 : QuickCertified qstate569 := quickReplay qstop569 qsaved569 44 qstate569 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked569
