import DayLowClassPrime00

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p18533742247 : Nat.Prime 18533742247 :=
  OMA.HigherPrimes.verifiedPrime 18533742247 6 1 35 [3, 3, 3, 181, 1896229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p181,OMA.LowClassPrimes.p1896229,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p116503103764643 : Nat.Prime 116503103764643 :=
  OMA.HigherPrimes.verifiedPrime 116503103764643 2 1 47 [7, 449, 18533742247] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p449,OMA.LowClassPrimes.p18533742247,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p59649589127497217 : Nat.Prime 59649589127497217 :=
  OMA.HigherPrimes.verifiedPrime 59649589127497217 3 9 56 [116503103764643] (by decide) (by decide) ⟨OMA.LowClassPrimes.p116503103764643,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p39929 : Nat.Prime 39929 :=
  OMA.HigherPrimes.verifiedPrime 39929 3 3 16 [7, 23, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1677019 : Nat.Prime 1677019 :=
  OMA.HigherPrimes.verifiedPrime 1677019 2 1 21 [3, 7, 39929] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.LowClassPrimes.p39929,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6761 : Nat.Prime 6761 :=
  OMA.HigherPrimes.verifiedPrime 6761 3 3 13 [5, 13, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p933019 : Nat.Prime 933019 :=
  OMA.HigherPrimes.verifiedPrime 933019 3 1 20 [3, 23, 6761] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.LowClassPrimes.p6761,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p324942424281449593 : Nat.Prime 324942424281449593 :=
  OMA.HigherPrimes.verifiedPrime 324942424281449593 5 3 59 [3, 17, 509, 1677019, 933019] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p509,OMA.LowClassPrimes.p1677019,OMA.LowClassPrimes.p933019,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p407477800048937789623 : Nat.Prime 407477800048937789623 :=
  OMA.HigherPrimes.verifiedPrime 407477800048937789623 3 1 69 [3, 11, 19, 324942424281449593] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p19,OMA.LowClassPrimes.p324942424281449593,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p12497 : Nat.Prime 12497 :=
  OMA.HigherPrimes.verifiedPrime 12497 3 4 14 [11, 71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p71,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1783 : Nat.Prime 1783 :=
  OMA.HigherPrimes.verifiedPrime 1783 10 1 11 [3, 3, 3, 3, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6939437 : Nat.Prime 6939437 :=
  OMA.HigherPrimes.verifiedPrime 6939437 2 2 23 [7, 139, 1783] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p139,OMA.LowClassPrimes.p1783,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p55515497 : Nat.Prime 55515497 :=
  OMA.HigherPrimes.verifiedPrime 55515497 3 3 26 [6939437] (by decide) (by decide) ⟨OMA.LowClassPrimes.p6939437,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p733803839347 : Nat.Prime 733803839347 :=
  OMA.HigherPrimes.verifiedPrime 733803839347 2 1 40 [3, 2203, 55515497] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p2203,OMA.LowClassPrimes.p55515497,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  OMA.HigherPrimes.verifiedPrime 5704689200685129054721 21 9 73 [3, 3, 3, 3, 3, 5, 12497, 733803839347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.LowClassPrimes.p12497,OMA.LowClassPrimes.p733803839347,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11621 : Nat.Prime 11621 :=
  OMA.HigherPrimes.verifiedPrime 11621 2 2 14 [5, 7, 83] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p83,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p17209 : Nat.Prime 17209 :=
  OMA.HigherPrimes.verifiedPrime 17209 14 3 15 [3, 3, 239] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p239,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p14341 : Nat.Prime 14341 :=
  OMA.HigherPrimes.verifiedPrime 14341 2 2 14 [3, 5, 239] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p239,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4442124751 : Nat.Prime 4442124751 :=
  OMA.HigherPrimes.verifiedPrime 4442124751 3 1 33 [3, 5, 5, 5, 7, 59, 14341] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p59,OMA.LowClassPrimes.p14341,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p18773 : Nat.Prime 18773 :=
  OMA.HigherPrimes.verifiedPrime 18773 2 2 15 [13, 19, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p19,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p75403 : Nat.Prime 75403 :=
  OMA.HigherPrimes.verifiedPrime 75403 3 1 17 [3, 3, 59, 71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p59,OMA.FermatPathPrimes.p71,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p611065913 : Nat.Prime 611065913 :=
  OMA.HigherPrimes.verifiedPrime 611065913 3 3 30 [1013, 75403] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p1013,OMA.LowClassPrimes.p75403,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p611065913
