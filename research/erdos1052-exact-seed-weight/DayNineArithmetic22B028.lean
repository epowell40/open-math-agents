import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece22_14680064 : OMA.FermatEngine.blocks 22 150994944 9 64 2216615559036929=true := by decide +kernel

theorem test_piece22_14712832 : OMA.FermatEngine.blocks 22 150994944 9 64 2221563361361921=true := by decide +kernel

theorem test_piece22_14745600 : OMA.FermatEngine.blocks 22 150994944 9 64 2226511163686913=true := by decide +kernel

theorem test_piece22_14778368 : OMA.FermatEngine.blocks 22 150994944 9 64 2231458966011905=true := by decide +kernel

theorem test_piece22_14811136 : OMA.FermatEngine.blocks 22 150994944 9 64 2236406768336897=true := by decide +kernel

theorem test_piece22_14843904 : OMA.FermatEngine.blocks 22 150994944 9 64 2241354570661889=true := by decide +kernel

theorem test_piece22_14876672 : OMA.FermatEngine.blocks 22 150994944 9 64 2246302372986881=true := by decide +kernel

theorem test_piece22_14909440 : OMA.FermatEngine.blocks 22 150994944 9 7 2251250175311873=true := by decide +kernel

theorem test_piece22_14913024 : OMA.FermatEngine.scan 22 150994944 57 2251791341191169=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece22_14913024
