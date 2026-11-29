import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece29_0 : OMA.FermatEngine.blocks 29 19327352832 9 64 17179869185=true := by decide +kernel

theorem test_piece29_32768 : OMA.FermatEngine.blocks 29 19327352832 9 64 633335877468161=true := by decide +kernel

theorem test_piece29_65536 : OMA.FermatEngine.blocks 29 19327352832 9 64 1266654575067137=true := by decide +kernel

theorem test_piece29_98304 : OMA.FermatEngine.blocks 29 19327352832 7 142 1899973272666113=true := by decide +kernel

theorem test_piece29_116480 : OMA.FermatEngine.scan 29 19327352832 28 2251267237740545=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece29_116480
