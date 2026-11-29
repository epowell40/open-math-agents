import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece25_0 : OMA.FermatEngine.blocks 25 1207959552 9 64 268435457=true := by decide +kernel

theorem test_piece25_32768 : OMA.FermatEngine.blocks 25 1207959552 9 64 39582687035393=true := by decide +kernel

theorem test_piece25_65536 : OMA.FermatEngine.blocks 25 1207959552 9 64 79165105635329=true := by decide +kernel

theorem test_piece25_98304 : OMA.FermatEngine.blocks 25 1207959552 9 64 118747524235265=true := by decide +kernel

theorem test_piece25_131072 : OMA.FermatEngine.blocks 25 1207959552 9 64 158329942835201=true := by decide +kernel

theorem test_piece25_163840 : OMA.FermatEngine.blocks 25 1207959552 9 64 197912361435137=true := by decide +kernel

theorem test_piece25_196608 : OMA.FermatEngine.blocks 25 1207959552 9 64 237494780035073=true := by decide +kernel

theorem test_piece25_229376 : OMA.FermatEngine.blocks 25 1207959552 9 64 277077198635009=true := by decide +kernel

theorem test_piece25_262144 : OMA.FermatEngine.blocks 25 1207959552 9 64 316659617234945=true := by decide +kernel

theorem test_piece25_294912 : OMA.FermatEngine.blocks 25 1207959552 9 64 356242035834881=true := by decide +kernel

theorem test_piece25_327680 : OMA.FermatEngine.blocks 25 1207959552 9 64 395824454434817=true := by decide +kernel

theorem test_piece25_360448 : OMA.FermatEngine.blocks 25 1207959552 9 64 435406873034753=true := by decide +kernel

theorem test_piece25_393216 : OMA.FermatEngine.blocks 25 1207959552 9 64 474989291634689=true := by decide +kernel

theorem test_piece25_425984 : OMA.FermatEngine.blocks 25 1207959552 9 64 514571710234625=true := by decide +kernel

theorem test_piece25_458752 : OMA.FermatEngine.blocks 25 1207959552 9 64 554154128834561=true := by decide +kernel

theorem test_piece25_491520 : OMA.FermatEngine.blocks 25 1207959552 9 64 593736547434497=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece25_491520
