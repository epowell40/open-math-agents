import DayFiveP000
import DayFastExec

namespace OMA.FiveFactorGap.Search
abbrev qstate0 := state0
theorem qchecked0 : QuickCertified qstate0 := fromOld checked0
abbrev qstate1 := state1
theorem qchecked1 : QuickCertified qstate1 := fromOld checked1
abbrev qstate2 := state2
theorem qchecked2 : QuickCertified qstate2 := fromOld checked2

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked2
