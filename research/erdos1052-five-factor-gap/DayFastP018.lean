import DayFastP015
import DayFastP016
import DayFastP017

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate54 : State := ⟨7995391,[43, 607, 16381, 26161, 524287, 4194271, 6152191, 7995391],0,371608462479778558671093294264288019771549248010770159387371489061765120,185889223055767995593655418820790633180227865072586774345107294703268585⟩
private def qstop54 (s : State) := decide (s ∈ [qstate47,qstate50,qstate53])
private theorem qsaved54 (s : State) (h : qstop54 s=true) : QuickCertified s := by
  simp only [qstop54, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked47
  · subst s; exact qchecked50
  · subst s; exact qchecked53
theorem qchecked54 : QuickCertified qstate54 := quickReplay qstop54 qsaved54 44 qstate54 (by decide +kernel)

def qstate55 : State := ⟨13394431,[61, 16381, 524287, 4194271, 6152191, 13363711, 13394431],0,8319500334686916094507183773483444686680019353936127777218744237279527819018240,4161652846516734170087216564635940270544129550208977407821113665970178284845335⟩
theorem qchecked55 : QuickCertified qstate55 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate55 (by decide +kernel)

def qstate56 : State := ⟨13394431,[43, 61, 607, 16381, 524287, 4194271, 6152191, 13394431],0,622544120577195624577002540423158227794793793366403569398887392760299520,311414460138859196377953441572923888472605367641441618111998505951690985⟩
theorem qchecked56 : QuickCertified qstate56 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate56 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked56
