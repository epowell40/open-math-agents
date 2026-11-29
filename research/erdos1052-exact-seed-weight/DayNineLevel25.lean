import DayFermatLevels
import DayFermatEngineSound
import DayNinePack25N00

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem merge25_0_1048576 : Clear 25 268435457 1207959552 1048576 :=
  @combine 25 268435457 1207959552 524288 524288 block25_0 block25_1

private theorem merge25_1048576_815559 : Clear 25 1266637663633409 1207959552 815559 :=
  @combine 25 1266637663633409 1207959552 524288 291271 block25_2 block25_3

private theorem merge25_0_1864135 : Clear 25 268435457 1207959552 1864135 :=
  @combine 25 268435457 1207959552 1048576 815559 merge25_0_1048576 merge25_1048576_815559

theorem level25 {k q : ℕ} (size : q≤2^51) (form : q=k*2^(25+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^25)+1 :=
  @level_sound 25 (2^51) 9 2 1864135 (by decide) (by decide +kernel) (by decide) merge25_0_1864135 k q size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.level25
