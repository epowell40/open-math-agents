import DayLowClassPrime06

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowNinePrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p800497 : Nat.Prime 800497 :=
  OMA.HigherPrimes.verifiedPrime 800497 7 4 20 [3, 3, 3, 17, 109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p109,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p27997070381171 : Nat.Prime 27997070381171 :=
  OMA.HigherPrimes.verifiedPrime 27997070381171 2 1 45 [5, 11, 17, 59, 317, 800497] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p59,OMA.SevenMultPrimes.p317,OMA.LowNinePrimes.p800497,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p167982422287027 : Nat.Prime 167982422287027 :=
  OMA.HigherPrimes.verifiedPrime 167982422287027 2 1 48 [3, 27997070381171] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p27997070381171,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p82488781 : Nat.Prime 82488781 :=
  OMA.HigherPrimes.verifiedPrime 82488781 2 2 27 [3, 3, 3, 3, 3, 5, 11, 1543] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.ExtraFactorPrimes.p1543,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1907 : Nat.Prime 1907 :=
  OMA.HigherPrimes.verifiedPrime 1907 2 1 11 [953] (by decide) (by decide) ⟨OMA.WidePathPrimes.p953,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11443 : Nat.Prime 11443 :=
  OMA.HigherPrimes.verifiedPrime 11443 2 1 14 [3, 1907] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p1907,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p68659 : Nat.Prime 68659 :=
  OMA.HigherPrimes.verifiedPrime 68659 2 1 17 [3, 11443] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p11443,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p45177623 : Nat.Prime 45177623 :=
  OMA.HigherPrimes.verifiedPrime 45177623 5 1 26 [7, 47, 68659] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p47,OMA.LowNinePrimes.p68659,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1084262953 : Nat.Prime 1084262953 :=
  OMA.HigherPrimes.verifiedPrime 1084262953 5 3 31 [3, 45177623] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p45177623,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1143290228161321 : Nat.Prime 1143290228161321 :=
  OMA.HigherPrimes.verifiedPrime 1143290228161321 26 3 51 [3, 3, 5, 29, 101, 1084262953] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p101,OMA.LowNinePrimes.p1084262953,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5501 : Nat.Prime 5501 :=
  OMA.HigherPrimes.verifiedPrime 5501 2 2 13 [5, 5, 5, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11003 : Nat.Prime 11003 :=
  OMA.HigherPrimes.verifiedPrime 11003 2 1 14 [5501] (by decide) (by decide) ⟨OMA.LowNinePrimes.p5501,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p594163 : Nat.Prime 594163 :=
  OMA.HigherPrimes.verifiedPrime 594163 2 1 20 [3, 3, 3, 11003] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p11003,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3943 : Nat.Prime 3943 :=
  OMA.HigherPrimes.verifiedPrime 3943 3 1 12 [3, 3, 3, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p73,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p212923 : Nat.Prime 212923 :=
  OMA.HigherPrimes.verifiedPrime 212923 3 1 18 [3, 3, 3, 3943] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p3943,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p72174509311 : Nat.Prime 72174509311 :=
  OMA.HigherPrimes.verifiedPrime 72174509311 3 1 37 [3, 5, 11299, 212923] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p11299,OMA.LowNinePrimes.p212923,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p514601075709020317 : Nat.Prime 514601075709020317 :=
  OMA.HigherPrimes.verifiedPrime 514601075709020317 5 2 59 [3, 594163, 72174509311] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowNinePrimes.p594163,OMA.LowNinePrimes.p72174509311,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p43226490359557706629 : Nat.Prime 43226490359557706629 :=
  OMA.HigherPrimes.verifiedPrime 43226490359557706629 6 2 66 [3, 7, 514601075709020317] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.LowNinePrimes.p514601075709020317,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 :=
  OMA.HigherPrimes.verifiedPrime 7455602825647884208337395736200454918783366342657 3 11 163 [19, 47, 82488781, 1143290228161321, 43226490359557706629] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p47,OMA.LowNinePrimes.p82488781,OMA.LowNinePrimes.p1143290228161321,OMA.LowNinePrimes.p43226490359557706629,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowNinePrimes

#print axioms OMA.LowNinePrimes.p7455602825647884208337395736200454918783366342657
