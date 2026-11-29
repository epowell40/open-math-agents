import DayFermatLevels
import DayFermatEngineSound
import DayNinePack29N00

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem level29 {k q : ℕ} (size : q≤2^51) (form : q=k*2^(29+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^29)+1 :=
  @level_sound 29 (2^51) 9 8 116508 (by decide) (by decide +kernel) (by decide) block29_0 k q size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.level29
