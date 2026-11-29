import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate720 : State := ⟨253951,[8191, 25111, 52321, 131071, 253951],1,144610813537638859034688170921522226670128165027840,72339739829677851405353135454658541771609529205195⟩
theorem qchecked720 : QuickCertified qstate720 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate720 (by decide +kernel)

def qstate721 : State := ⟨1048447,[25111, 52321, 63487, 131071, 524287, 1048447],1,19872732706492958176339655842375681377283936664565683626967040,9940938597674230786300493126664716484803709345386798624546635⟩
theorem qchecked721 : QuickCertified qstate721 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate721 (by decide +kernel)

def qstate722 : State := ⟨262111,[25111, 52321, 63487, 131071, 262111],1,9476057389494399154825046464145508469240158397944299520,4740204388493982859604666000253880835753334496278449365⟩
theorem qchecked722 : QuickCertified qstate722 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate722 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked722
