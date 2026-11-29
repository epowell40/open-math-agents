import DayFermatEngine

namespace OMA.FermatBudgetScreen.Nine
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem test_piece26_0 : OMA.FermatEngine.blocks 26 2415919104 9 64 268435457=true := by decide +kernel

theorem test_piece26_32768 : OMA.FermatEngine.blocks 26 2415919104 9 64 79165105635329=true := by decide +kernel

theorem test_piece26_65536 : OMA.FermatEngine.blocks 26 2415919104 9 64 158329942835201=true := by decide +kernel

theorem test_piece26_98304 : OMA.FermatEngine.blocks 26 2415919104 9 64 237494780035073=true := by decide +kernel

theorem test_piece26_131072 : OMA.FermatEngine.blocks 26 2415919104 9 64 316659617234945=true := by decide +kernel

theorem test_piece26_163840 : OMA.FermatEngine.blocks 26 2415919104 9 64 395824454434817=true := by decide +kernel

theorem test_piece26_196608 : OMA.FermatEngine.blocks 26 2415919104 9 64 474989291634689=true := by decide +kernel

theorem test_piece26_229376 : OMA.FermatEngine.blocks 26 2415919104 9 64 554154128834561=true := by decide +kernel

theorem test_piece26_262144 : OMA.FermatEngine.blocks 26 2415919104 9 64 633318966034433=true := by decide +kernel

theorem test_piece26_294912 : OMA.FermatEngine.blocks 26 2415919104 9 64 712483803234305=true := by decide +kernel

theorem test_piece26_327680 : OMA.FermatEngine.blocks 26 2415919104 9 64 791648640434177=true := by decide +kernel

theorem test_piece26_360448 : OMA.FermatEngine.blocks 26 2415919104 9 64 870813477634049=true := by decide +kernel

theorem test_piece26_393216 : OMA.FermatEngine.blocks 26 2415919104 9 64 949978314833921=true := by decide +kernel

theorem test_piece26_425984 : OMA.FermatEngine.blocks 26 2415919104 9 64 1029143152033793=true := by decide +kernel

theorem test_piece26_458752 : OMA.FermatEngine.blocks 26 2415919104 9 64 1108307989233665=true := by decide +kernel

theorem test_piece26_491520 : OMA.FermatEngine.blocks 26 2415919104 9 64 1187472826433537=true := by decide +kernel

end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.test_piece26_491520
