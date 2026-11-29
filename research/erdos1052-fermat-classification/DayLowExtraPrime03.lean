import DayLowExtraPrime02

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowExtraPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p553309 : Nat.Prime 553309 :=
  OMA.HigherPrimes.verifiedPrime 553309 6 2 20 [3, 7, 7, 941] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p941,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p9959563 : Nat.Prime 9959563 :=
  OMA.HigherPrimes.verifiedPrime 9959563 2 1 24 [3, 3, 553309] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p553309,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1439 : Nat.Prime 1439 :=
  OMA.HigherPrimes.verifiedPrime 1439 7 1 11 [719] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p719,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3463 : Nat.Prime 3463 :=
  OMA.HigherPrimes.verifiedPrime 3463 3 1 12 [3, 577] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p577,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p518411 : Nat.Prime 518411 :=
  OMA.HigherPrimes.verifiedPrime 518411 2 1 19 [5, 47, 1103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p47,OMA.SparsePowerPrimes.p1103,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2937316727 : Nat.Prime 2937316727 :=
  OMA.HigherPrimes.verifiedPrime 2937316727 5 1 32 [2833, 518411] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p2833,OMA.LowExtraPrimes.p518411,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p761145015334071629 : Nat.Prime 761145015334071629 :=
  OMA.HigherPrimes.verifiedPrime 761145015334071629 2 2 60 [13, 1439, 3463, 2937316727] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.LowExtraPrimes.p1439,OMA.LowExtraPrimes.p3463,OMA.LowExtraPrimes.p2937316727,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p188107 : Nat.Prime 188107 :=
  OMA.HigherPrimes.verifiedPrime 188107 3 1 18 [3, 107, 293] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p107,OMA.SevenMultPrimes.p293,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1567 : Nat.Prime 1567 :=
  OMA.HigherPrimes.verifiedPrime 1567 3 1 11 [3, 3, 3, 29] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p29,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6269 : Nat.Prime 6269 :=
  OMA.HigherPrimes.verifiedPrime 6269 2 2 13 [1567] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p1567,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p50153 : Nat.Prime 50153 :=
  OMA.HigherPrimes.verifiedPrime 50153 3 3 16 [6269] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p6269,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5227 : Nat.Prime 5227 :=
  OMA.HigherPrimes.verifiedPrime 5227 2 1 13 [3, 13, 67] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p67,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5613799 : Nat.Prime 5613799 :=
  OMA.HigherPrimes.verifiedPrime 5613799 15 1 23 [3, 179, 5227] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p179,OMA.LowExtraPrimes.p5227,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p643620696810643 : Nat.Prime 643620696810643 :=
  OMA.HigherPrimes.verifiedPrime 643620696810643 2 1 50 [3, 3, 127, 50153, 5613799] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p127,OMA.LowExtraPrimes.p50153,OMA.LowExtraPrimes.p5613799,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  OMA.HigherPrimes.verifiedPrime 8717008205877092841673 10 3 73 [3, 3, 188107, 643620696810643] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p188107,OMA.LowExtraPrimes.p643620696810643,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  OMA.HigherPrimes.verifiedPrime 116928085873074369829035993834596371340386703423373313 5 16 177 [3, 3, 3, 9959563, 761145015334071629, 8717008205877092841673] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p9959563,OMA.LowExtraPrimes.p761145015334071629,OMA.LowExtraPrimes.p8717008205877092841673,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowExtraPrimes

#print axioms OMA.LowExtraPrimes.p116928085873074369829035993834596371340386703423373313
