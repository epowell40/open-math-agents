import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate531 : State := ⟨528383,[103, 127, 9343, 131071, 262111, 507901, 528383],0,2765116948105827255490787914458831093615708535170552299520,1383190693109111006225719196414386331798494588141155184055⟩
theorem qchecked531 : QuickCertified qstate531 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate531 (by decide +kernel)

def qstate532 : State := ⟨699007,[103, 9343, 131071, 262111, 507901, 699007],1,3658019295931667306743021511836161967595781082986043146240,1829846866417201834897832251090650052389025208178129239095⟩
theorem qchecked532 : QuickCertified qstate532 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate532 (by decide +kernel)

def qstate533 : State := ⟨2147483647,[43, 127, 9343, 131071, 507901, 524221, 54001663, 2147483647],1,318138403077687649348682995253019713510523965609162350189772683729195499520,159141935603621340241447271265352700593222752342921442063977712984341382885⟩
theorem qchecked533 : QuickCertified qstate533 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate533 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked533
