import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate903 : State := ⟨6697087,[31, 43, 73, 16381, 131071, 6697087],1,2487830319943550365027987398965523309500425631170560,1244484117028410523355283852669295196719954591710265⟩
theorem qchecked903 : QuickCertified qstate903 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate903 (by decide +kernel)

def qstate904 : State := ⟨33554167,[31, 43, 73, 16381, 52321, 33554167],1,52280269372515362972161997852454647343990925256545554923520,26152087869637650457625207654801366398720826607911789496415⟩
theorem qchecked904 : QuickCertified qstate904 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate904 (by decide +kernel)

def qstate905 : State := ⟨4194271,[31, 43, 73, 16381, 52321, 4194271],1,1558085701082362196319753714425422419771842510192640,779399109196710216576832548243601648603609399926745⟩
private def qstop905 (s : State) := decide (s ∈ [qstate904])
private theorem qsaved905 (s : State) (h : qstop905 s=true) : QuickCertified s := by
  simp only [qstop905, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked904
theorem qchecked905 : QuickCertified qstate905 := quickReplay qstop905 qsaved905 44 qstate905 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked905
