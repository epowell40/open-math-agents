import DayLowClassPrime06

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowExtraPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p1471 : Nat.Prime 1471 :=
  OMA.HigherPrimes.verifiedPrime 1471 6 1 11 [3, 5, 7, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p32363 : Nat.Prime 32363 :=
  OMA.HigherPrimes.verifiedPrime 32363 2 1 15 [11, 1471] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.LowExtraPrimes.p1471,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p44987 : Nat.Prime 44987 :=
  OMA.HigherPrimes.verifiedPrime 44987 2 1 16 [83, 271] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p83,OMA.FermatPathPrimes.p271,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p131032285291 : Nat.Prime 131032285291 :=
  OMA.HigherPrimes.verifiedPrime 131032285291 2 1 37 [3, 3, 5, 32363, 44987] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.LowExtraPrimes.p32363,OMA.LowExtraPrimes.p44987,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6813678835133 : Nat.Prime 6813678835133 :=
  OMA.HigherPrimes.verifiedPrime 6813678835133 2 2 43 [13, 131032285291] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.LowExtraPrimes.p131032285291,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5039 : Nat.Prime 5039 :=
  OMA.HigherPrimes.verifiedPrime 5039 11 1 13 [11, 229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p229,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p10079 : Nat.Prime 10079 :=
  OMA.HigherPrimes.verifiedPrime 10079 11 1 14 [5039] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p5039,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p876769 : Nat.Prime 876769 :=
  OMA.HigherPrimes.verifiedPrime 876769 7 5 20 [3, 9133] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p9133,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p31618624099079 : Nat.Prime 31618624099079 :=
  OMA.HigherPrimes.verifiedPrime 31618624099079 17 1 45 [1789, 10079, 876769] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p1789,OMA.LowExtraPrimes.p10079,OMA.LowExtraPrimes.p876769,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8861 : Nat.Prime 8861 :=
  OMA.HigherPrimes.verifiedPrime 8861 2 2 14 [5, 443] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SevenMultPrimes.p443,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1699 : Nat.Prime 1699 :=
  OMA.HigherPrimes.verifiedPrime 1699 3 1 11 [3, 283] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p283,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p10608557 : Nat.Prime 10608557 :=
  OMA.HigherPrimes.verifiedPrime 10608557 2 2 24 [7, 223, 1699] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p223,OMA.LowExtraPrimes.p1699,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p100297 : Nat.Prime 100297 :=
  OMA.HigherPrimes.verifiedPrime 100297 13 3 17 [3, 3, 7, 199] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p199,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1604753 : Nat.Prime 1604753 :=
  OMA.HigherPrimes.verifiedPrime 1604753 3 4 21 [100297] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p100297,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p41723579 : Nat.Prime 41723579 :=
  OMA.HigherPrimes.verifiedPrime 41723579 2 1 26 [13, 1604753] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.LowExtraPrimes.p1604753,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p83447159 : Nat.Prime 83447159 :=
  OMA.HigherPrimes.verifiedPrime 83447159 11 1 27 [41723579] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p41723579,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p25353082741699 : Nat.Prime 25353082741699 :=
  OMA.HigherPrimes.verifiedPrime 25353082741699 2 1 45 [3, 3, 16879, 83447159] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p16879,OMA.LowExtraPrimes.p83447159,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p20939 : Nat.Prime 20939 :=
  OMA.HigherPrimes.verifiedPrime 20939 2 1 15 [19, 19, 29] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p29,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p10948139 : Nat.Prime 10948139 :=
  OMA.HigherPrimes.verifiedPrime 10948139 2 1 24 [23, 29, 29, 283] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p29,OMA.SparsePowerPrimes.p283,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6130957841 : Nat.Prime 6130957841 :=
  OMA.HigherPrimes.verifiedPrime 6130957841 3 4 33 [5, 7, 10948139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.LowExtraPrimes.p10948139,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p220714482277 : Nat.Prime 220714482277 :=
  OMA.HigherPrimes.verifiedPrime 220714482277 5 2 38 [3, 3, 6130957841] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p6130957841,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p9243081088796207 : Nat.Prime 9243081088796207 :=
  OMA.HigherPrimes.verifiedPrime 9243081088796207 5 1 54 [20939, 220714482277] (by decide) (by decide) ⟨OMA.LowExtraPrimes.p20939,OMA.LowExtraPrimes.p220714482277,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowExtraPrimes

#print axioms OMA.LowExtraPrimes.p9243081088796207
