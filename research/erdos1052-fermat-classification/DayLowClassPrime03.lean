import DayLowClassPrime02

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p974849 : Nat.Prime 974849 :=
  OMA.HigherPrimes.verifiedPrime 974849 3 13 20 [7, 17] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p677 : Nat.Prime 677 :=
  OMA.HigherPrimes.verifiedPrime 677 2 2 10 [13, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p50527 : Nat.Prime 50527 :=
  OMA.HigherPrimes.verifiedPrime 50527 3 1 16 [3, 3, 7, 401] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p401,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2021081 : Nat.Prime 2021081 :=
  OMA.HigherPrimes.verifiedPrime 2021081 3 3 21 [5, 50527] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.LowClassPrimes.p50527,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8081 : Nat.Prime 8081 :=
  OMA.HigherPrimes.verifiedPrime 8081 3 4 13 [5, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p101,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3781909 : Nat.Prime 3781909 :=
  OMA.HigherPrimes.verifiedPrime 3781909 6 2 22 [3, 3, 13, 8081] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.LowClassPrimes.p8081,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p91722533083549 : Nat.Prime 91722533083549 :=
  OMA.HigherPrimes.verifiedPrime 91722533083549 10 2 47 [3, 2021081, 3781909] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p2021081,OMA.LowClassPrimes.p3781909,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3560841906445833920513 : Nat.Prime 3560841906445833920513 :=
  OMA.HigherPrimes.verifiedPrime 3560841906445833920513 3 13 72 [7, 677, 91722533083549] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.LowClassPrimes.p677,OMA.LowClassPrimes.p91722533083549,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p26017793 : Nat.Prime 26017793 :=
  OMA.HigherPrimes.verifiedPrime 26017793 3 16 25 [397] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p397,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p63766529 : Nat.Prime 63766529 :=
  OMA.HigherPrimes.verifiedPrime 63766529 13 16 26 [7, 139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p139,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p13903 : Nat.Prime 13903 :=
  OMA.HigherPrimes.verifiedPrime 13903 3 1 14 [3, 7, 331] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p331,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1001017 : Nat.Prime 1001017 :=
  OMA.HigherPrimes.verifiedPrime 1001017 7 3 20 [3, 3, 13903] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p13903,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1069660739759 : Nat.Prime 1069660739759 :=
  OMA.HigherPrimes.verifiedPrime 1069660739759 17 1 40 [13, 73, 563, 1001017] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p73,OMA.ExtraFactorPrimes.p563,OMA.LowClassPrimes.p1001017,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2663848877152141313 : Nat.Prime 2663848877152141313 :=
  OMA.HigherPrimes.verifiedPrime 2663848877152141313 3 17 62 [19, 1069660739759] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.LowClassPrimes.p1069660739759,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p51309697 : Nat.Prime 51309697 :=
  OMA.HigherPrimes.verifiedPrime 51309697 7 7 26 [3, 41, 3259] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.LowClassPrimes.p3259,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p879919 : Nat.Prime 879919 :=
  OMA.HigherPrimes.verifiedPrime 879919 3 1 20 [3, 13, 29, 389] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p29,OMA.SevenMultPrimes.p389,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11878566851267 : Nat.Prime 11878566851267 :=
  OMA.HigherPrimes.verifiedPrime 11878566851267 2 1 44 [19, 563, 631, 879919] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.ExtraFactorPrimes.p563,OMA.SparsePowerPrimes.p631,OMA.LowClassPrimes.p879919,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p319546020820551643220672513 : Nat.Prime 319546020820551643220672513 :=
  OMA.HigherPrimes.verifiedPrime 319546020820551643220672513 3 19 89 [51309697, 11878566851267] (by decide) (by decide) ⟨OMA.LowClassPrimes.p51309697,OMA.LowClassPrimes.p11878566851267,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3697 : Nat.Prime 3697 :=
  OMA.HigherPrimes.verifiedPrime 3697 5 4 12 [3, 7, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p170063 : Nat.Prime 170063 :=
  OMA.HigherPrimes.verifiedPrime 170063 5 1 18 [23, 3697] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,OMA.LowClassPrimes.p3697,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1020379 : Nat.Prime 1020379 :=
  OMA.HigherPrimes.verifiedPrime 1020379 3 1 20 [3, 170063] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p170063,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1214251009 : Nat.Prime 1214251009 :=
  OMA.HigherPrimes.verifiedPrime 1214251009 7 21 31 [3, 193] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p193,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p1214251009
