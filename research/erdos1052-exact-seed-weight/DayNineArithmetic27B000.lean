import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece27_0 : OMA.FermatEngine.blocks 27 4831838208 9 64 2684354561=true := by decide +kernel

theorem test_piece27_32768 : OMA.FermatEngine.blocks 27 4831838208 9 64 158332358754305=true := by decide +kernel

theorem test_piece27_65536 : OMA.FermatEngine.blocks 27 4831838208 9 64 316662033154049=true := by decide +kernel

theorem test_piece27_98304 : OMA.FermatEngine.blocks 27 4831838208 9 64 474991707553793=true := by decide +kernel

theorem test_piece27_131072 : OMA.FermatEngine.blocks 27 4831838208 9 64 633321381953537=true := by decide +kernel

theorem test_piece27_163840 : OMA.FermatEngine.blocks 27 4831838208 9 64 791651056353281=true := by decide +kernel

theorem test_piece27_196608 : OMA.FermatEngine.blocks 27 4831838208 9 64 949980730753025=true := by decide +kernel

theorem test_piece27_229376 : OMA.FermatEngine.blocks 27 4831838208 9 64 1108310405152769=true := by decide +kernel

theorem test_piece27_262144 : OMA.FermatEngine.blocks 27 4831838208 9 64 1266640079552513=true := by decide +kernel

theorem test_piece27_294912 : OMA.FermatEngine.blocks 27 4831838208 9 64 1424969753952257=true := by decide +kernel

theorem test_piece27_327680 : OMA.FermatEngine.blocks 27 4831838208 9 64 1583299428352001=true := by decide +kernel

theorem test_piece27_360448 : OMA.FermatEngine.blocks 27 4831838208 9 64 1741629102751745=true := by decide +kernel

theorem test_piece27_393216 : OMA.FermatEngine.blocks 27 4831838208 9 64 1899958777151489=true := by decide +kernel

theorem test_piece27_425984 : OMA.FermatEngine.blocks 27 4831838208 9 64 2058288451551233=true := by decide +kernel

theorem test_piece27_458752 : OMA.FermatEngine.blocks 27 4831838208 9 14 2216618125950977=true := by decide +kernel

theorem test_piece27_465920 : OMA.FermatEngine.scan 27 4831838208 114 2251252742225921=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece27_465920
