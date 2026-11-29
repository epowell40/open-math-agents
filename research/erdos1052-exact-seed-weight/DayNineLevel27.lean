import DayFermatLevels
import DayFermatEngineSound
import DayNinePack27N00

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem level27 {k q : ℕ} (size : q≤2^51) (form : q=k*2^(27+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^27)+1 :=
  @level_sound 27 (2^51) 9 5 466034 (by decide) (by decide +kernel) (by decide) block27_0 k q size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.level27
