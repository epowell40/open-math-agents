import DayHigherPrimeBase



/-! Lucas certificates for the higher Fermat-factor paths. -/

namespace OMA.HigherPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 16000000

theorem p6053 : Nat.Prime 6053 :=
  verifiedPrime 6053 2 2 13 [17, 89] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p89,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p532663 : Nat.Prime 532663 :=
  verifiedPrime 532663 5 1 20 [3, 13, 6829] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.SparsePowerPrimes.p6829,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p39679 : Nat.Prime 39679 :=
  verifiedPrime 39679 6 1 16 [3, 17, 389] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.SevenMultPrimes.p389,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1511 : Nat.Prime 1511 :=
  verifiedPrime 1511 11 1 11 [5, 151] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p151,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p148079 : Nat.Prime 148079 :=
  verifiedPrime 148079 7 1 18 [7, 7, 1511] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.HigherPrimes.p1511,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p19614248183 : Nat.Prime 19614248183 :=
  verifiedPrime 19614248183 5 1 35 [103, 643, 148079] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p103,OMA.SevenMultPrimes.p643,OMA.HigherPrimes.p148079,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p597714242805701377 : Nat.Prime 597714242805701377 :=
  verifiedPrime 597714242805701377 5 8 60 [3, 39679, 19614248183] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p39679,OMA.HigherPrimes.p19614248183,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4457323664018586376077313 : Nat.Prime 4457323664018586376077313 :=
  verifiedPrime 4457323664018586376077313 5 69 82 [3, 3, 839] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p839,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p68749 : Nat.Prime 68749 :=
  verifiedPrime 68749 6 2 17 [3, 17, 337] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p337,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p287733134849521512021350451441018219494761719398401 : Nat.Prime 287733134849521512021350451441018219494761719398401 :=
  verifiedPrime 287733134849521512021350451441018219494761719398401 13 157 168 [3, 3, 5, 5, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5011 : Nat.Prime 5011 :=
  verifiedPrime 5011 2 1 13 [3, 5, 167] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p167,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p40087 : Nat.Prime 40087 :=
  verifiedPrime 40087 3 1 16 [3, 3, 17, 131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p131,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p709 : Nat.Prime 709 :=
  verifiedPrime 709 2 2 10 [3, 59] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p59,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p32579 : Nat.Prime 32579 :=
  verifiedPrime 32579 6 1 15 [7, 13, 179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p179,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1368319 : Nat.Prime 1368319 :=
  verifiedPrime 1368319 7 1 21 [3, 7, 32579] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.HigherPrimes.p32579,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8005705634611551271269985633916919970948098093294822472135213057 : Nat.Prime 8005705634611551271269985633916919970948098093294822472135213057 :=
  verifiedPrime 8005705634611551271269985633916919970948098093294822472135213057 5 171 213 [3, 709, 919, 1368319] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p709,OMA.FermatPathPrimes.p919,OMA.HigherPrimes.p1368319,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p85801657 : Nat.Prime 85801657 :=
  verifiedPrime 85801657 13 3 27 [3, 409, 8741] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p409,OMA.SevenMultPrimes.p8741,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 : Nat.Prime 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 :=
  verifiedPrime 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 3 254 281 [85801657] (by decide) (by decide) ⟨OMA.HigherPrimes.p85801657,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4211 : Nat.Prime 4211 :=
  verifiedPrime 4211 6 1 13 [5, 421] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p421,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11093 : Nat.Prime 11093 :=
  verifiedPrime 11093 2 2 14 [47, 59] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p59,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p133117 : Nat.Prime 133117 :=
  verifiedPrime 133117 2 2 18 [3, 11093] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p11093,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p27954571 : Nat.Prime 27954571 :=
  verifiedPrime 27954571 3 1 25 [3, 5, 7, 133117] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.HigherPrimes.p133117,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p941733587849 : Nat.Prime 941733587849 :=
  verifiedPrime 941733587849 3 3 40 [4211, 27954571] (by decide) (by decide) ⟨OMA.HigherPrimes.p4211,OMA.HigherPrimes.p27954571,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1883467175699 : Nat.Prime 1883467175699 :=
  verifiedPrime 1883467175699 2 1 41 [941733587849] (by decide) (by decide) ⟨OMA.HigherPrimes.p941733587849,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 : Nat.Prime 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 :=
  verifiedPrime 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 31 253 302 [3, 3, 19, 1883467175699] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.HigherPrimes.p1883467175699,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p24247 : Nat.Prime 24247 :=
  verifiedPrime 24247 3 1 15 [3, 3, 3, 449] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p449,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 : Nat.Prime 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 :=
  verifiedPrime 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 5 276 281 [3, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p12601 : Nat.Prime 12601 :=
  verifiedPrime 12601 11 3 14 [3, 3, 5, 5, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.HigherPrimes

#print axioms OMA.HigherPrimes.p12601
