import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece23_7340032 : OMA.FermatEngine.blocks 23 301989888 9 64 2216615710031873=true := by decide +kernel

theorem test_piece23_7372800 : OMA.FermatEngine.blocks 23 301989888 9 64 2226511314681857=true := by decide +kernel

theorem test_piece23_7405568 : OMA.FermatEngine.blocks 23 301989888 9 64 2236406919331841=true := by decide +kernel

theorem test_piece23_7438336 : OMA.FermatEngine.blocks 23 301989888 7 142 2246302523981825=true := by decide +kernel

theorem test_piece23_7456512 : OMA.FermatEngine.scan 23 301989888 28 2251791492186113=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece23_7456512
