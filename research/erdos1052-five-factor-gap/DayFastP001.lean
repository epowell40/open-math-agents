import DayFiveP001
import DayFastExec

namespace OMA.FiveFactorGap.Search
abbrev qstate3 := state3
theorem qchecked3 : QuickCertified qstate3 := fromOld checked3
abbrev qstate4 := state4
theorem qchecked4 : QuickCertified qstate4 := fromOld checked4
abbrev qstate5 := state5
theorem qchecked5 : QuickCertified qstate5 := fromOld checked5

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked5
