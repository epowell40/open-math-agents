import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece23_0 : OMA.FermatEngine.blocks 23 301989888 9 64 268435457=true := by decide +kernel

theorem test_piece23_32768 : OMA.FermatEngine.blocks 23 301989888 9 64 9895873085441=true := by decide +kernel

theorem test_piece23_65536 : OMA.FermatEngine.blocks 23 301989888 9 64 19791477735425=true := by decide +kernel

theorem test_piece23_98304 : OMA.FermatEngine.blocks 23 301989888 9 64 29687082385409=true := by decide +kernel

theorem test_piece23_131072 : OMA.FermatEngine.blocks 23 301989888 9 64 39582687035393=true := by decide +kernel

theorem test_piece23_163840 : OMA.FermatEngine.blocks 23 301989888 9 64 49478291685377=true := by decide +kernel

theorem test_piece23_196608 : OMA.FermatEngine.blocks 23 301989888 9 64 59373896335361=true := by decide +kernel

theorem test_piece23_229376 : OMA.FermatEngine.blocks 23 301989888 9 64 69269500985345=true := by decide +kernel

theorem test_piece23_262144 : OMA.FermatEngine.blocks 23 301989888 9 64 79165105635329=true := by decide +kernel

theorem test_piece23_294912 : OMA.FermatEngine.blocks 23 301989888 9 64 89060710285313=true := by decide +kernel

theorem test_piece23_327680 : OMA.FermatEngine.blocks 23 301989888 9 64 98956314935297=true := by decide +kernel

theorem test_piece23_360448 : OMA.FermatEngine.blocks 23 301989888 9 64 108851919585281=true := by decide +kernel

theorem test_piece23_393216 : OMA.FermatEngine.blocks 23 301989888 9 64 118747524235265=true := by decide +kernel

theorem test_piece23_425984 : OMA.FermatEngine.blocks 23 301989888 9 64 128643128885249=true := by decide +kernel

theorem test_piece23_458752 : OMA.FermatEngine.blocks 23 301989888 9 64 138538733535233=true := by decide +kernel

theorem test_piece23_491520 : OMA.FermatEngine.blocks 23 301989888 9 64 148434338185217=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece23_491520
