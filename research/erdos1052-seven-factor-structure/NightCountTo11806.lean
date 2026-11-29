import NightCountBlocks
import NightCount000
import NightCount001
import NightCount002

namespace OMA.PrimeReceipts.NightCountTo11806
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
private theorem part0 : countFrom 0 2669 ≤ 386 := OMA.PrimeReceipts.NightCount000.result
private theorem part1 : countFrom 2669 8192 ≤ 934 := OMA.PrimeReceipts.NightCount001.result
private theorem part2 : countFrom 10861 946 ≤ 94 := OMA.PrimeReceipts.NightCount002.result
theorem result : countFrom 0 11807 ≤ 1414 := (@join 0 2669 9138 386 1028 part0 (@join 2669 8192 946 934 94 part1 part2))
end OMA.PrimeReceipts.NightCountTo11806
#print axioms OMA.PrimeReceipts.NightCountTo11806.result
