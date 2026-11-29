import DayHigherPrimeBatch02

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p27919 : Nat.Prime 27919 :=
  OMA.HigherPrimes.verifiedPrime 27919 3 1 15 [3, 3, 3, 11, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p47,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p55837 : Nat.Prime 55837 :=
  OMA.HigherPrimes.verifiedPrime 55837 5 2 16 [3, 3, 3, 11, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p47,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2393 : Nat.Prime 2393 :=
  OMA.HigherPrimes.verifiedPrime 2393 3 3 12 [13, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p23,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p335021 : Nat.Prime 335021 :=
  OMA.HigherPrimes.verifiedPrime 335021 2 2 19 [5, 7, 2393] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.LowClassPrimes.p2393,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p17449 : Nat.Prime 17449 :=
  OMA.HigherPrimes.verifiedPrime 17449 14 3 15 [3, 727] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p727,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3350209 : Nat.Prime 3350209 :=
  OMA.HigherPrimes.verifiedPrime 3350209 13 6 22 [3, 17449] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p17449,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6700417 : Nat.Prime 6700417 :=
  OMA.HigherPrimes.verifiedPrime 6700417 5 7 23 [3, 17449] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p17449,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p13709 : Nat.Prime 13709 :=
  OMA.HigherPrimes.verifiedPrime 13709 2 2 14 [23, 149] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p149,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p137089 : Nat.Prime 137089 :=
  OMA.HigherPrimes.verifiedPrime 137089 11 7 18 [3, 3, 7, 17] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p274177 : Nat.Prime 274177 :=
  OMA.HigherPrimes.verifiedPrime 274177 5 8 19 [3, 3, 7, 17] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p16657 : Nat.Prime 16657 :=
  OMA.HigherPrimes.verifiedPrime 16657 5 4 15 [3, 347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p347,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p166571 : Nat.Prime 166571 :=
  OMA.HigherPrimes.verifiedPrime 166571 2 1 18 [5, 16657] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.LowClassPrimes.p16657,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2998279 : Nat.Prime 2998279 :=
  OMA.HigherPrimes.verifiedPrime 2998279 3 1 22 [3, 3, 166571] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p166571,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p67280421310721 : Nat.Prime 67280421310721 :=
  OMA.HigherPrimes.verifiedPrime 67280421310721 3 8 46 [5, 47, 373, 2998279] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p47,OMA.WidePathPrimes.p373,OMA.LowClassPrimes.p2998279,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p37967 : Nat.Prime 37967 :=
  OMA.HigherPrimes.verifiedPrime 37967 5 1 16 [41, 463] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p41,OMA.SparsePowerPrimes.p463,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3259 : Nat.Prime 3259 :=
  OMA.HigherPrimes.verifiedPrime 3259 3 1 12 [3, 3, 181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p181,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p71699 : Nat.Prime 71699 :=
  OMA.HigherPrimes.verifiedPrime 71699 2 1 17 [11, 3259] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.LowClassPrimes.p3259,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p57457 : Nat.Prime 57457 :=
  OMA.HigherPrimes.verifiedPrime 57457 5 4 16 [3, 3, 3, 7, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p15643 : Nat.Prime 15643 :=
  OMA.HigherPrimes.verifiedPrime 15643 5 1 14 [3, 3, 11, 79] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p79,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p13562889751591 : Nat.Prime 13562889751591 :=
  OMA.HigherPrimes.verifiedPrime 13562889751591 6 1 44 [3, 5, 503, 57457, 15643] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p503,OMA.LowClassPrimes.p57457,OMA.LowClassPrimes.p15643,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p52673 : Nat.Prime 52673 :=
  OMA.HigherPrimes.verifiedPrime 52673 3 6 16 [823] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p823,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1896229 : Nat.Prime 1896229 :=
  OMA.HigherPrimes.verifiedPrime 1896229 2 2 21 [3, 3, 52673] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p52673,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p1896229
