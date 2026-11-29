import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece24_0 : OMA.FermatEngine.blocks 24 603979776 9 64 268435457=true := by decide +kernel

theorem test_piece24_32768 : OMA.FermatEngine.blocks 24 603979776 9 64 19791477735425=true := by decide +kernel

theorem test_piece24_65536 : OMA.FermatEngine.blocks 24 603979776 9 64 39582687035393=true := by decide +kernel

theorem test_piece24_98304 : OMA.FermatEngine.blocks 24 603979776 9 64 59373896335361=true := by decide +kernel

theorem test_piece24_131072 : OMA.FermatEngine.blocks 24 603979776 9 64 79165105635329=true := by decide +kernel

theorem test_piece24_163840 : OMA.FermatEngine.blocks 24 603979776 9 64 98956314935297=true := by decide +kernel

theorem test_piece24_196608 : OMA.FermatEngine.blocks 24 603979776 9 64 118747524235265=true := by decide +kernel

theorem test_piece24_229376 : OMA.FermatEngine.blocks 24 603979776 9 64 138538733535233=true := by decide +kernel

theorem test_piece24_262144 : OMA.FermatEngine.blocks 24 603979776 9 64 158329942835201=true := by decide +kernel

theorem test_piece24_294912 : OMA.FermatEngine.blocks 24 603979776 9 64 178121152135169=true := by decide +kernel

theorem test_piece24_327680 : OMA.FermatEngine.blocks 24 603979776 9 64 197912361435137=true := by decide +kernel

theorem test_piece24_360448 : OMA.FermatEngine.blocks 24 603979776 9 64 217703570735105=true := by decide +kernel

theorem test_piece24_393216 : OMA.FermatEngine.blocks 24 603979776 9 64 237494780035073=true := by decide +kernel

theorem test_piece24_425984 : OMA.FermatEngine.blocks 24 603979776 9 64 257285989335041=true := by decide +kernel

theorem test_piece24_458752 : OMA.FermatEngine.blocks 24 603979776 9 64 277077198635009=true := by decide +kernel

theorem test_piece24_491520 : OMA.FermatEngine.blocks 24 603979776 9 64 296868407934977=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece24_491520
