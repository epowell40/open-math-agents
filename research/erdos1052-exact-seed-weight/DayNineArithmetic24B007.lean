import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece24_3670016 : OMA.FermatEngine.blocks 24 603979776 9 64 2216615710031873=true := by decide +kernel

theorem test_piece24_3702784 : OMA.FermatEngine.blocks 24 603979776 7 199 2236406919331841=true := by decide +kernel

theorem test_piece24_3728256 : OMA.FermatEngine.scan 24 603979776 14 2251791492186113=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece24_3728256
