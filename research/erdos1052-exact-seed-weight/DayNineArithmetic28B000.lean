import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece28_0 : OMA.FermatEngine.blocks 28 9663676416 9 64 7516192769=true := by decide +kernel

theorem test_piece28_32768 : OMA.FermatEngine.blocks 28 9663676416 9 64 316666864992257=true := by decide +kernel

theorem test_piece28_65536 : OMA.FermatEngine.blocks 28 9663676416 9 64 633326213791745=true := by decide +kernel

theorem test_piece28_98304 : OMA.FermatEngine.blocks 28 9663676416 9 64 949985562591233=true := by decide +kernel

theorem test_piece28_131072 : OMA.FermatEngine.blocks 28 9663676416 9 64 1266644911390721=true := by decide +kernel

theorem test_piece28_163840 : OMA.FermatEngine.blocks 28 9663676416 9 64 1583304260190209=true := by decide +kernel

theorem test_piece28_196608 : OMA.FermatEngine.blocks 28 9663676416 9 64 1899963608989697=true := by decide +kernel

theorem test_piece28_229376 : OMA.FermatEngine.blocks 28 9663676416 9 7 2216622957789185=true := by decide +kernel

theorem test_piece28_232960 : OMA.FermatEngine.scan 28 9663676416 57 2251257574064129=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece28_232960
