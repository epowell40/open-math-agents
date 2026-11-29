import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate858 : State := ⟨26573,[31, 73, 127, 16381, 26573],0,55020746364236600946705583948431360,27523712662151583894731028406777685⟩
theorem qchecked858 : QuickCertified qstate858 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate858 (by decide +kernel)

def qstate859 : State := ⟨48767,[31, 43, 73, 103, 16381, 48767],0,100972821505648022690183559795179520,50511756120691916298285781143014615⟩
theorem qchecked859 : QuickCertified qstate859 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate859 (by decide +kernel)

def qstate860 : State := ⟨21839863,[103, 16381, 18541, 131071, 786431, 16777183, 21839863],0,2075373384900974150392328236782831206265196845783820122731579478732963840,1038161220841130606076882355319358315919346130261988736013746273458975805⟩
theorem qchecked860 : QuickCertified qstate860 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate860 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked860
