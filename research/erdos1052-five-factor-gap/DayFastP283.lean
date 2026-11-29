import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate849 : State := ⟨9642623,[103, 127, 16381, 63487, 131071, 524287, 9642623],0,2187346430890539614732894938629127905518278944415820021760,1094173345179142315457061346620262970064718545774563223215⟩
theorem qchecked849 : QuickCertified qstate849 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate849 (by decide +kernel)

def qstate850 : State := ⟨12189503,[103, 127, 16381, 25111, 131071, 524287, 12189503],0,2765084282942688234649103997625491683677252505756982312960,1383174399080124857281135605510215979033173536689620213615⟩
theorem qchecked850 : QuickCertified qstate850 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate850 (by decide +kernel)

def qstate851 : State := ⟨33548287,[103, 127, 25111, 63487, 131071, 16777183, 33548287],1,127676735421556308110035981810572318339707598224012051992364974080,63867561499032096956193070626007109959881383977624947018014840305⟩
theorem qchecked851 : QuickCertified qstate851 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate851 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked851
