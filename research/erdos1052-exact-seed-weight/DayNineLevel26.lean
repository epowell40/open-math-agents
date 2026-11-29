import DayFermatLevels
import DayFermatEngineSound
import DayNinePack26N00

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem merge26_0_932068 : Clear 26 268435457 2415919104 932068 :=
  @combine 26 268435457 2415919104 524288 407780 block26_0 block26_1

theorem level26 {k q : ℕ} (size : q≤2^51) (form : q=k*2^(26+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^26)+1 :=
  @level_sound 26 (2^51) 9 1 932068 (by decide) (by decide +kernel) (by decide) merge26_0_932068 k q size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.level26
