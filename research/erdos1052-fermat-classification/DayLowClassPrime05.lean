import DayLowClassPrime04

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p13421 : Nat.Prime 13421 :=
  OMA.HigherPrimes.verifiedPrime 13421 10 2 14 [5, 11, 61] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p61,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p80527 : Nat.Prime 80527 :=
  OMA.HigherPrimes.verifiedPrime 80527 3 1 17 [3, 13421] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p13421,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p49765687 : Nat.Prime 49765687 :=
  OMA.HigherPrimes.verifiedPrime 49765687 3 1 26 [3, 103, 80527] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p103,OMA.LowClassPrimes.p80527,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p27271 : Nat.Prime 27271 :=
  OMA.HigherPrimes.verifiedPrime 27271 6 1 15 [3, 3, 3, 5, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p101,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p415153 : Nat.Prime 415153 :=
  OMA.HigherPrimes.verifiedPrime 415153 5 4 19 [3, 3, 3, 31, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p860444447189 : Nat.Prime 860444447189 :=
  OMA.HigherPrimes.verifiedPrime 860444447189 2 2 40 [19, 27271, 415153] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.LowClassPrimes.p27271,OMA.LowClassPrimes.p415153,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p75821 : Nat.Prime 75821 :=
  OMA.HigherPrimes.verifiedPrime 75821 2 2 17 [5, 17, 223] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p223,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p151643 : Nat.Prime 151643 :=
  OMA.HigherPrimes.verifiedPrime 151643 2 1 18 [75821] (by decide) (by decide) ⟨OMA.LowClassPrimes.p75821,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p151977745250209 : Nat.Prime 151977745250209 :=
  OMA.HigherPrimes.verifiedPrime 151977745250209 17 5 48 [3, 3, 37, 163, 577, 151643] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p163,OMA.SevenMultPrimes.p577,OMA.LowClassPrimes.p151643,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p7751061099802522589358967058392886922693580423169 : Nat.Prime 7751061099802522589358967058392886922693580423169 :=
  OMA.HigherPrimes.verifiedPrime 7751061099802522589358967058392886922693580423169 3 19 163 [229, 9920257, 49765687, 860444447189, 151977745250209] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p229,OMA.LowClassPrimes.p9920257,OMA.LowClassPrimes.p49765687,OMA.LowClassPrimes.p860444447189,OMA.LowClassPrimes.p151977745250209,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p19011749 : Nat.Prime 19011749 :=
  OMA.HigherPrimes.verifiedPrime 19011749 2 2 25 [7, 61, 11131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p61,OMA.LowClassPrimes.p11131,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p48661 : Nat.Prime 48661 :=
  OMA.HigherPrimes.verifiedPrime 48661 2 2 16 [3, 5, 811] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p811,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p150946423 : Nat.Prime 150946423 :=
  OMA.HigherPrimes.verifiedPrime 150946423 6 1 28 [3, 11, 47, 48661] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p47,OMA.LowClassPrimes.p48661,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p905678539 : Nat.Prime 905678539 :=
  OMA.HigherPrimes.verifiedPrime 905678539 2 1 30 [3, 150946423] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p150946423,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p81274690703860512587777 : Nat.Prime 81274690703860512587777 :=
  OMA.HigherPrimes.verifiedPrime 81274690703860512587777 3 23 77 [29, 293, 1259, 905678539] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p29,OMA.SevenMultPrimes.p293,OMA.ExtraFactorPrimes.p1259,OMA.LowClassPrimes.p905678539,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1153 : Nat.Prime 1153 :=
  OMA.HigherPrimes.verifiedPrime 1153 5 7 11 [3, 3] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p33629 : Nat.Prime 33629 :=
  OMA.HigherPrimes.verifiedPrime 33629 2 2 16 [7, 1201] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.ExtraFactorPrimes.p1201,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p70525124609 : Nat.Prime 70525124609 :=
  OMA.HigherPrimes.verifiedPrime 70525124609 3 21 37 [33629] (by decide) (by decide) ⟨OMA.LowClassPrimes.p33629,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1609 : Nat.Prime 1609 :=
  OMA.HigherPrimes.verifiedPrime 1609 7 3 11 [3, 67] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p67,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p514051 : Nat.Prime 514051 :=
  OMA.HigherPrimes.verifiedPrime 514051 2 1 19 [3, 5, 5, 23, 149] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p149,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2083 : Nat.Prime 2083 :=
  OMA.HigherPrimes.verifiedPrime 2083 2 1 12 [3, 347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p347,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p283289 : Nat.Prime 283289 :=
  OMA.HigherPrimes.verifiedPrime 283289 3 3 19 [17, 2083] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.LowClassPrimes.p2083,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p283289
