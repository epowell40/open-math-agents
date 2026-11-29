import NightCountBlocks
import NightCount000

namespace OMA.PrimeReceipts.NightCountTo2668
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
private theorem part0 : countFrom 0 2669 ≤ 386 := OMA.PrimeReceipts.NightCount000.result
theorem result : countFrom 0 2669 ≤ 386 := part0
end OMA.PrimeReceipts.NightCountTo2668
#print axioms OMA.PrimeReceipts.NightCountTo2668.result
