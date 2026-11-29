import DayLowClassPrime01

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowClassPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p206487726925483 : Nat.Prime 206487726925483 :=
  OMA.HigherPrimes.verifiedPrime 206487726925483 2 1 48 [3, 3, 18773, 611065913] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p18773,OMA.LowClassPrimes.p611065913,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2791 : Nat.Prime 2791 :=
  OMA.HigherPrimes.verifiedPrime 2791 6 1 12 [3, 3, 5, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p16747 : Nat.Prime 16747 :=
  OMA.HigherPrimes.verifiedPrime 16747 2 1 15 [3, 2791] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p2791,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3853149761 : Nat.Prime 3853149761 :=
  OMA.HigherPrimes.verifiedPrime 3853149761 6 6 32 [5, 719, 16747] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p719,OMA.LowClassPrimes.p16747,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1238926361552897 : Nat.Prime 1238926361552897 :=
  OMA.HigherPrimes.verifiedPrime 1238926361552897 3 11 51 [157, 3853149761] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p157,OMA.LowClassPrimes.p3853149761,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2424833 : Nat.Prime 2424833 :=
  OMA.HigherPrimes.verifiedPrime 2424833 3 16 22 [37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p37,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11131 : Nat.Prime 11131 :=
  OMA.HigherPrimes.verifiedPrime 11131 2 1 14 [3, 5, 7, 53] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p53,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p45592577 : Nat.Prime 45592577 :=
  OMA.HigherPrimes.verifiedPrime 45592577 3 12 26 [11131] (by decide) (by decide) ⟨OMA.LowClassPrimes.p11131,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8231 : Nat.Prime 8231 :=
  OMA.HigherPrimes.verifiedPrime 8231 11 1 14 [5, 823] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p823,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2819 : Nat.Prime 2819 :=
  OMA.HigherPrimes.verifiedPrime 2819 2 1 12 [1409] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p1409,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5639 : Nat.Prime 5639 :=
  OMA.HigherPrimes.verifiedPrime 5639 7 1 13 [2819] (by decide) (by decide) ⟨OMA.LowClassPrimes.p2819,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p24091 : Nat.Prime 24091 :=
  OMA.HigherPrimes.verifiedPrime 24091 7 1 15 [3, 5, 11, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p73,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p433639 : Nat.Prime 433639 :=
  OMA.HigherPrimes.verifiedPrime 433639 3 1 19 [3, 3, 24091] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p24091,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3187 : Nat.Prime 3187 :=
  OMA.HigherPrimes.verifiedPrime 3187 2 1 12 [3, 3, 3, 59] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p59,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p12641 : Nat.Prime 12641 :=
  OMA.HigherPrimes.verifiedPrime 12641 3 5 14 [5, 79] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p79,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p30661 : Nat.Prime 30661 :=
  OMA.HigherPrimes.verifiedPrime 30661 2 2 15 [3, 5, 7, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p73,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3253 : Nat.Prime 3253 :=
  OMA.HigherPrimes.verifiedPrime 3253 2 2 12 [3, 271] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p271,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p32531 : Nat.Prime 32531 :=
  OMA.HigherPrimes.verifiedPrime 32531 2 1 15 [5, 3253] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.LowClassPrimes.p3253,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p65063 : Nat.Prime 65063 :=
  OMA.HigherPrimes.verifiedPrime 65063 5 1 16 [32531] (by decide) (by decide) ⟨OMA.LowClassPrimes.p32531,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p7626424609 : Nat.Prime 7626424609 :=
  OMA.HigherPrimes.verifiedPrime 7626424609 7 5 33 [3, 3, 11, 37, 65063] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p37,OMA.LowClassPrimes.p65063,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p18840862799165386003967 : Nat.Prime 18840862799165386003967 :=
  OMA.HigherPrimes.verifiedPrime 18840862799165386003967 5 1 74 [3187, 12641, 30661, 7626424609] (by decide) (by decide) ⟨OMA.LowClassPrimes.p3187,OMA.LowClassPrimes.p12641,OMA.LowClassPrimes.p30661,OMA.LowClassPrimes.p7626424609,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4659775785220018543264560743076778192897 : Nat.Prime 4659775785220018543264560743076778192897 :=
  OMA.HigherPrimes.verifiedPrime 4659775785220018543264560743076778192897 5 12 132 [3, 8231, 5639, 433639, 18840862799165386003967] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowClassPrimes.p8231,OMA.LowClassPrimes.p5639,OMA.LowClassPrimes.p433639,OMA.LowClassPrimes.p18840862799165386003967,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowClassPrimes

#print axioms OMA.LowClassPrimes.p4659775785220018543264560743076778192897
