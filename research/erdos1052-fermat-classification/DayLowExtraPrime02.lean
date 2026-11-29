import DayLowExtraPrime01

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowExtraPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p23689 : Nat.Prime 23689 :=
  OMA.HigherPrimes.verifiedPrime 23689 11 3 15 [3, 3, 7, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p47,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p18143 : Nat.Prime 18143 :=
  OMA.HigherPrimes.verifiedPrime 18143 5 1 15 [47, 193] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p193,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8049053563545193 : Nat.Prime 8049053563545193 :=
  OMA.HigherPrimes.verifiedPrime 8049053563545193 5 3 53 [3, 11, 11, 6449, 23689, 18143] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p11,OMA.LowExtraPrimes.p6449,OMA.LowExtraPrimes.p23689,OMA.LowExtraPrimes.p18143,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p14158759723752007181271641422980016213 : Nat.Prime 14158759723752007181271641422980016213 :=
  OMA.HigherPrimes.verifiedPrime 14158759723752007181271641422980016213 6 2 124 [3, 1977482317, 74128726571, 8049053563545193] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p1977482317,OMA.LowExtraPrimes.p74128726571,OMA.LowExtraPrimes.p8049053563545193,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p496412357849752879199991393508659621191392758432074313189974107191710682399400942498539967666627 : Nat.Prime 496412357849752879199991393508659621191392758432074313189974107191710682399400942498539967666627 :=
  OMA.HigherPrimes.verifiedPrime 496412357849752879199991393508659621191392758432074313189974107191710682399400942498539967666627 2 1 318 [3, 17, 71, 857077391, 1726801875893, 3271118682657808972943461612540187, 14158759723752007181271641422980016213] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p71,OMA.LowExtraPrimes.p857077391,OMA.LowExtraPrimes.p1726801875893,OMA.LowExtraPrimes.p3271118682657808972943461612540187,OMA.LowExtraPrimes.p14158759723752007181271641422980016213,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p26813 : Nat.Prime 26813 :=
  OMA.HigherPrimes.verifiedPrime 26813 2 2 15 [6703] (by decide) (by decide) ⟨OMA.ExtraFactorPrimes.p6703,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p40644377 : Nat.Prime 40644377 :=
  OMA.HigherPrimes.verifiedPrime 40644377 3 3 26 [71, 163, 439] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p71,OMA.FermatPathPrimes.p163,OMA.FermatPathPrimes.p439,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5741 : Nat.Prime 5741 :=
  OMA.HigherPrimes.verifiedPrime 5741 2 2 13 [5, 7, 41] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p41,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8094811 : Nat.Prime 8094811 :=
  OMA.HigherPrimes.verifiedPrime 8094811 3 1 23 [3, 5, 47, 5741] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p47,OMA.LowExtraPrimes.p5741,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p17338437577121 : Nat.Prime 17338437577121 :=
  OMA.HigherPrimes.verifiedPrime 17338437577121 3 5 44 [5, 11, 1217, 8094811] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p1217,OMA.LowExtraPrimes.p8094811,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1715533 : Nat.Prime 1715533 :=
  OMA.HigherPrimes.verifiedPrime 1715533 11 2 21 [3, 7, 13, 1571] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.LowClassPrimes.p1571,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p603867617 : Nat.Prime 603867617 :=
  OMA.HigherPrimes.verifiedPrime 603867617 3 5 30 [11, 1715533] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.LowExtraPrimes.p1715533,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p845309 : Nat.Prime 845309 :=
  OMA.HigherPrimes.verifiedPrime 845309 2 2 20 [17, 31, 401] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p31,OMA.SparsePowerPrimes.p401,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p9661881871 : Nat.Prime 9661881871 :=
  OMA.HigherPrimes.verifiedPrime 9661881871 11 1 34 [3, 3, 5, 127, 845309] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p127,OMA.LowExtraPrimes.p845309,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p18329 : Nat.Prime 18329 :=
  OMA.HigherPrimes.verifiedPrime 18329 3 3 15 [29, 79] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p79,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p24014142589 : Nat.Prime 24014142589 :=
  OMA.HigherPrimes.verifiedPrime 24014142589 2 2 35 [3, 23, 47, 101, 18329] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p101,OMA.LowExtraPrimes.p18329,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2389 : Nat.Prime 2389 :=
  OMA.HigherPrimes.verifiedPrime 2389 2 2 12 [3, 199] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p199,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4945231 : Nat.Prime 4945231 :=
  OMA.HigherPrimes.verifiedPrime 4945231 3 1 23 [3, 3, 5, 23, 2389] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,OMA.LowExtraPrimes.p2389,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p284489248969 : Nat.Prime 284489248969 :=
  OMA.HigherPrimes.verifiedPrime 284489248969 11 3 39 [3, 3, 17, 47, 4945231] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p47,OMA.LowExtraPrimes.p4945231,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p37552580863909 : Nat.Prime 37552580863909 :=
  OMA.HigherPrimes.verifiedPrime 37552580863909 6 2 46 [3, 11, 284489248969] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.LowExtraPrimes.p284489248969,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p38754263451554089 : Nat.Prime 38754263451554089 :=
  OMA.HigherPrimes.verifiedPrime 38754263451554089 19 3 56 [3, 43, 37552580863909] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,OMA.LowExtraPrimes.p37552580863909,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p77508526903108177 : Nat.Prime 77508526903108177 :=
  OMA.HigherPrimes.verifiedPrime 77508526903108177 5 4 57 [3, 43, 37552580863909] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,OMA.LowExtraPrimes.p37552580863909,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowExtraPrimes

#print axioms OMA.LowExtraPrimes.p77508526903108177
