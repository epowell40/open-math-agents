import DayLowClassPrime05

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p69290733008201 : Nat.Prime 69290733008201 :=
  OMA.HigherPrimes.verifiedPrime 69290733008201 6 3 46 [5, 5, 11, 73, 1523, 283289] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p73,OMA.SevenMultPrimes.p1523,OMA.LowClassPrimes.p283289,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8962167624028624126082526703 : Nat.Prime 8962167624028624126082526703 :=
  OMA.HigherPrimes.verifiedPrime 8962167624028624126082526703 3 1 93 [3, 67, 389, 1609, 514051, 69290733008201] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p67,OMA.SevenMultPrimes.p389,OMA.LowClassPrimes.p1609,OMA.LowClassPrimes.p514051,OMA.LowClassPrimes.p69290733008201,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p37590055514133754286524446080499713 : Nat.Prime 37590055514133754286524446080499713 :=
  OMA.HigherPrimes.verifiedPrime 37590055514133754286524446080499713 3 22 115 [8962167624028624126082526703] (by decide) (by decide) ⟨OMA.LowClassPrimes.p8962167624028624126082526703,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p37590055514133754286524446080499713
