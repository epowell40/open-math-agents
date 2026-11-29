import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece22_0 : OMA.FermatEngine.blocks 22 150994944 9 64 117440513=true := by decide +kernel

theorem test_piece22_32768 : OMA.FermatEngine.blocks 22 150994944 9 64 4947919765505=true := by decide +kernel

theorem test_piece22_65536 : OMA.FermatEngine.blocks 22 150994944 9 64 9895722090497=true := by decide +kernel

theorem test_piece22_98304 : OMA.FermatEngine.blocks 22 150994944 9 64 14843524415489=true := by decide +kernel

theorem test_piece22_131072 : OMA.FermatEngine.blocks 22 150994944 9 64 19791326740481=true := by decide +kernel

theorem test_piece22_163840 : OMA.FermatEngine.blocks 22 150994944 9 64 24739129065473=true := by decide +kernel

theorem test_piece22_196608 : OMA.FermatEngine.blocks 22 150994944 9 64 29686931390465=true := by decide +kernel

theorem test_piece22_229376 : OMA.FermatEngine.blocks 22 150994944 9 64 34634733715457=true := by decide +kernel

theorem test_piece22_262144 : OMA.FermatEngine.blocks 22 150994944 9 64 39582536040449=true := by decide +kernel

theorem test_piece22_294912 : OMA.FermatEngine.blocks 22 150994944 9 64 44530338365441=true := by decide +kernel

theorem test_piece22_327680 : OMA.FermatEngine.blocks 22 150994944 9 64 49478140690433=true := by decide +kernel

theorem test_piece22_360448 : OMA.FermatEngine.blocks 22 150994944 9 64 54425943015425=true := by decide +kernel

theorem test_piece22_393216 : OMA.FermatEngine.blocks 22 150994944 9 64 59373745340417=true := by decide +kernel

theorem test_piece22_425984 : OMA.FermatEngine.blocks 22 150994944 9 64 64321547665409=true := by decide +kernel

theorem test_piece22_458752 : OMA.FermatEngine.blocks 22 150994944 9 64 69269349990401=true := by decide +kernel

theorem test_piece22_491520 : OMA.FermatEngine.blocks 22 150994944 9 64 74217152315393=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece22_491520
