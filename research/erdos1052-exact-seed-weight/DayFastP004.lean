import DayFastP003
import DayFiveP004
import DayFastExec

namespace OMA.FiveFactorGap.Search
abbrev qstate12 := state12
theorem qchecked12 : QuickCertified qstate12 := fromOld checked12
abbrev qstate13 := state13
theorem qchecked13 : QuickCertified qstate13 := fromOld checked13
abbrev qstate14 := state14
theorem qchecked14 : QuickCertified qstate14 := fromOld checked14

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked14
