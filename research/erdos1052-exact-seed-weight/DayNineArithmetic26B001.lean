import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece26_524288 : OMA.FermatEngine.blocks 26 2415919104 9 64 1266637663633409=true := by decide +kernel

theorem test_piece26_557056 : OMA.FermatEngine.blocks 26 2415919104 9 64 1345802500833281=true := by decide +kernel

theorem test_piece26_589824 : OMA.FermatEngine.blocks 26 2415919104 9 64 1424967338033153=true := by decide +kernel

theorem test_piece26_622592 : OMA.FermatEngine.blocks 26 2415919104 9 64 1504132175233025=true := by decide +kernel

theorem test_piece26_655360 : OMA.FermatEngine.blocks 26 2415919104 9 64 1583297012432897=true := by decide +kernel

theorem test_piece26_688128 : OMA.FermatEngine.blocks 26 2415919104 9 64 1662461849632769=true := by decide +kernel

theorem test_piece26_720896 : OMA.FermatEngine.blocks 26 2415919104 9 64 1741626686832641=true := by decide +kernel

theorem test_piece26_753664 : OMA.FermatEngine.blocks 26 2415919104 9 64 1820791524032513=true := by decide +kernel

theorem test_piece26_786432 : OMA.FermatEngine.blocks 26 2415919104 9 64 1899956361232385=true := by decide +kernel

theorem test_piece26_819200 : OMA.FermatEngine.blocks 26 2415919104 9 64 1979121198432257=true := by decide +kernel

theorem test_piece26_851968 : OMA.FermatEngine.blocks 26 2415919104 9 64 2058286035632129=true := by decide +kernel

theorem test_piece26_884736 : OMA.FermatEngine.blocks 26 2415919104 9 64 2137450872832001=true := by decide +kernel

theorem test_piece26_917504 : OMA.FermatEngine.blocks 26 2415919104 7 113 2216615710031873=true := by decide +kernel

theorem test_piece26_931968 : OMA.FermatEngine.scan 26 2415919104 100 2251559563952129=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece26_931968
