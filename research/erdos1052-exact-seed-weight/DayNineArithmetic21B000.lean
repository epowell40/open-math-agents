import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece21_0 : OMA.FermatEngine.blocks 21 75497472 9 64 41943041=true := by decide +kernel

theorem test_piece21_32768 : OMA.FermatEngine.blocks 21 75497472 9 64 2473943105537=true := by decide +kernel

theorem test_piece21_65536 : OMA.FermatEngine.blocks 21 75497472 9 64 4947844268033=true := by decide +kernel

theorem test_piece21_98304 : OMA.FermatEngine.blocks 21 75497472 9 64 7421745430529=true := by decide +kernel

theorem test_piece21_131072 : OMA.FermatEngine.blocks 21 75497472 9 64 9895646593025=true := by decide +kernel

theorem test_piece21_163840 : OMA.FermatEngine.blocks 21 75497472 9 64 12369547755521=true := by decide +kernel

theorem test_piece21_196608 : OMA.FermatEngine.blocks 21 75497472 9 64 14843448918017=true := by decide +kernel

theorem test_piece21_229376 : OMA.FermatEngine.blocks 21 75497472 9 64 17317350080513=true := by decide +kernel

theorem test_piece21_262144 : OMA.FermatEngine.blocks 21 75497472 9 64 19791251243009=true := by decide +kernel

theorem test_piece21_294912 : OMA.FermatEngine.blocks 21 75497472 9 64 22265152405505=true := by decide +kernel

theorem test_piece21_327680 : OMA.FermatEngine.blocks 21 75497472 9 64 24739053568001=true := by decide +kernel

theorem test_piece21_360448 : OMA.FermatEngine.blocks 21 75497472 9 64 27212954730497=true := by decide +kernel

theorem test_piece21_393216 : OMA.FermatEngine.blocks 21 75497472 9 64 29686855892993=true := by decide +kernel

theorem test_piece21_425984 : OMA.FermatEngine.blocks 21 75497472 9 64 32160757055489=true := by decide +kernel

theorem test_piece21_458752 : OMA.FermatEngine.blocks 21 75497472 9 64 34634658217985=true := by decide +kernel

theorem test_piece21_491520 : OMA.FermatEngine.blocks 21 75497472 9 64 37108559380481=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece21_491520
