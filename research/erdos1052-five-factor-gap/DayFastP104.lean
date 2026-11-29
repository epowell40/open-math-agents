import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate312 : State := ⟨191,[13, 37, 43, 61, 127, 191],0,23863851653908597309440,11961680799475065313655⟩
theorem qchecked312 : QuickCertified qstate312 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate312 (by decide +kernel)

def qstate313 : State := ⟨6121,[37, 127, 487, 1117, 6121],0,747806849563927216427770258393304924160,374283472265225280895400253603447870035⟩
theorem qchecked313 : QuickCertified qstate313 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate313 (by decide +kernel)

def qstate314 : State := ⟨1615693,[1663, 15583, 16381, 24481, 131071, 524287, 1615693],0,1568082206892317523284680627946466186449339958596168818908794964397651429777389649920,784400379105908906333395562523037334587818514695575818203989457926720696020469838845⟩
theorem qchecked314 : QuickCertified qstate314 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate314 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked314
