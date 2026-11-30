import NightBinaryExec

/-! Individual arithmetic checks for the small exponents of two. -/
namespace OMA.BinarySearch
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem first_eleven : (List.range 11).all (fun i => check (i+1))=true := by decide +kernel
theorem exponent_thirteen : check 13=true := by decide +kernel
theorem exponent_fifteen : check 15=true := by decide +kernel
theorem exponent_seventeen : check 17=true := by decide +kernel

end OMA.BinarySearch
#print axioms OMA.BinarySearch.first_eleven
#print axioms OMA.BinarySearch.exponent_thirteen
#print axioms OMA.BinarySearch.exponent_fifteen
#print axioms OMA.BinarySearch.exponent_seventeen
