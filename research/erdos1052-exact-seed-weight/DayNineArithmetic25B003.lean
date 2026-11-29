import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece25_1572864 : OMA.FermatEngine.blocks 25 1207959552 9 64 1899956361232385=true := by decide +kernel

theorem test_piece25_1605632 : OMA.FermatEngine.blocks 25 1207959552 9 64 1939538779832321=true := by decide +kernel

theorem test_piece25_1638400 : OMA.FermatEngine.blocks 25 1207959552 9 64 1979121198432257=true := by decide +kernel

theorem test_piece25_1671168 : OMA.FermatEngine.blocks 25 1207959552 9 64 2018703617032193=true := by decide +kernel

theorem test_piece25_1703936 : OMA.FermatEngine.blocks 25 1207959552 9 64 2058286035632129=true := by decide +kernel

theorem test_piece25_1736704 : OMA.FermatEngine.blocks 25 1207959552 9 64 2097868454232065=true := by decide +kernel

theorem test_piece25_1769472 : OMA.FermatEngine.blocks 25 1207959552 9 64 2137450872832001=true := by decide +kernel

theorem test_piece25_1802240 : OMA.FermatEngine.blocks 25 1207959552 9 64 2177033291431937=true := by decide +kernel

theorem test_piece25_1835008 : OMA.FermatEngine.blocks 25 1207959552 7 227 2216615710031873=true := by decide +kernel

theorem test_piece25_1864064 : OMA.FermatEngine.scan 25 1207959552 71 2251714182774785=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece25_1864064
