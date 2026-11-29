import DayLowClassPrime03

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p14431 : Nat.Prime 14431 :=
  OMA.HigherPrimes.verifiedPrime 14431 3 1 14 [3, 5, 13, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p37,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p55921 : Nat.Prime 55921 :=
  OMA.HigherPrimes.verifiedPrime 55921 21 4 16 [3, 5, 233] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p233,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1230263 : Nat.Prime 1230263 :=
  OMA.HigherPrimes.verifiedPrime 1230263 5 1 21 [11, 55921] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.LowClassPrimes.p55921,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2327042503868417 : Nat.Prime 2327042503868417 :=
  OMA.HigherPrimes.verifiedPrime 2327042503868417 3 17 52 [14431, 1230263] (by decide) (by decide) ⟨OMA.LowClassPrimes.p14431,OMA.LowClassPrimes.p1230263,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p240517 : Nat.Prime 240517 :=
  OMA.HigherPrimes.verifiedPrime 240517 6 2 18 [3, 3, 3, 17, 131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p131,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3653777 : Nat.Prime 3653777 :=
  OMA.HigherPrimes.verifiedPrime 3653777 3 4 22 [7, 17, 19, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p101,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p825753601 : Nat.Prime 825753601 :=
  OMA.HigherPrimes.verifiedPrime 825753601 23 19 30 [3, 3, 5, 5, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2741 : Nat.Prime 2741 :=
  OMA.HigherPrimes.verifiedPrime 2741 2 2 12 [5, 137] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p137,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2851 : Nat.Prime 2851 :=
  OMA.HigherPrimes.verifiedPrime 2851 2 1 12 [3, 5, 5, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p34213 : Nat.Prime 34213 :=
  OMA.HigherPrimes.verifiedPrime 34213 2 2 16 [3, 2851] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p2851,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1277254085461 : Nat.Prime 1277254085461 :=
  OMA.HigherPrimes.verifiedPrime 1277254085461 2 2 41 [3, 5, 227, 2741, 34213] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p227,OMA.LowClassPrimes.p2741,OMA.LowClassPrimes.p34213,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p188981757975021318420037633 : Nat.Prime 188981757975021318420037633 :=
  OMA.HigherPrimes.verifiedPrime 188981757975021318420037633 5 20 88 [3, 3, 31, 37, 13669, 1277254085461] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p37,OMA.SparsePowerPrimes.p13669,OMA.LowClassPrimes.p1277254085461,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1028941 : Nat.Prime 1028941 :=
  OMA.HigherPrimes.verifiedPrime 1028941 6 2 20 [3, 5, 11, 1559] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.ExtraFactorPrimes.p1559,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2273 : Nat.Prime 2273 :=
  OMA.HigherPrimes.verifiedPrime 2273 3 5 12 [71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p71,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4217 : Nat.Prime 4217 :=
  OMA.HigherPrimes.verifiedPrime 4217 3 3 13 [17, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p231828638827 : Nat.Prime 231828638827 :=
  OMA.HigherPrimes.verifiedPrime 231828638827 3 1 38 [3, 29, 139, 2273, 4217] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p139,OMA.LowClassPrimes.p2273,OMA.LowClassPrimes.p4217,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1571 : Nat.Prime 1571 :=
  OMA.HigherPrimes.verifiedPrime 1571 2 1 11 [5, 157] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p157,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2821517 : Nat.Prime 2821517 :=
  OMA.HigherPrimes.verifiedPrime 2821517 2 2 22 [449, 1571] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p449,OMA.LowClassPrimes.p1571,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p31065037602817 : Nat.Prime 31065037602817 :=
  OMA.HigherPrimes.verifiedPrime 31065037602817 5 19 45 [3, 7, 2821517] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.LowClassPrimes.p2821517,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3229 : Nat.Prime 3229 :=
  OMA.HigherPrimes.verifiedPrime 3229 6 2 12 [3, 269] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p269,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p12917 : Nat.Prime 12917 :=
  OMA.HigherPrimes.verifiedPrime 12917 2 2 14 [3229] (by decide) (by decide) ⟨OMA.LowClassPrimes.p3229,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p9920257 : Nat.Prime 9920257 :=
  OMA.HigherPrimes.verifiedPrime 9920257 11 8 24 [3, 12917] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p12917,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p9920257
