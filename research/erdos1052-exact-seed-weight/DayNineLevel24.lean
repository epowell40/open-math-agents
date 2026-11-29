import DayFermatLevels
import DayFermatEngineSound
import DayNinePack24N00

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem merge24_0_1048576 : Clear 24 268435457 603979776 1048576 :=
  @combine 24 268435457 603979776 524288 524288 block24_0 block24_1

private theorem merge24_1048576_1048576 : Clear 24 633318966034433 603979776 1048576 :=
  @combine 24 633318966034433 603979776 524288 524288 block24_2 block24_3

private theorem merge24_0_2097152 : Clear 24 268435457 603979776 2097152 :=
  @combine 24 268435457 603979776 1048576 1048576 merge24_0_1048576 merge24_1048576_1048576

private theorem merge24_2097152_1048576 : Clear 24 1266637663633409 603979776 1048576 :=
  @combine 24 1266637663633409 603979776 524288 524288 block24_4 block24_5

private theorem merge24_3145728_582542 : Clear 24 1899956361232385 603979776 582542 :=
  @combine 24 1899956361232385 603979776 524288 58254 block24_6 block24_7

private theorem merge24_2097152_1631118 : Clear 24 1266637663633409 603979776 1631118 :=
  @combine 24 1266637663633409 603979776 1048576 582542 merge24_2097152_1048576 merge24_3145728_582542

private theorem merge24_0_3728270 : Clear 24 268435457 603979776 3728270 :=
  @combine 24 268435457 603979776 2097152 1631118 merge24_0_2097152 merge24_2097152_1631118

theorem level24 {k q : ℕ} (size : q≤2^51) (form : q=k*2^(24+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^24)+1 :=
  @level_sound 24 (2^51) 9 4 3728270 (by decide) (by decide +kernel) (by decide) merge24_0_3728270 k q size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.level24
