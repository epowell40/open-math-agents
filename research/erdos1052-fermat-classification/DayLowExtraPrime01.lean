import DayLowExtraPrime00

/-! Lucas certificates for the low Fermat levels. -/

namespace OMA.LowExtraPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 18000000

theorem p1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 :=
  OMA.HigherPrimes.verifiedPrime 1057372046781162536274034354686893329625329 11 4 140 [3, 8861, 10608557, 25353082741699, 9243081088796207] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p8861,OMA.LowExtraPrimes.p10608557,OMA.LowExtraPrimes.p25353082741699,OMA.LowExtraPrimes.p9243081088796207,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  OMA.HigherPrimes.verifiedPrime 93461639715357977769163558199606896584051237541638188580280321 43 11 206 [3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.LowExtraPrimes.p31618624099079,OMA.LowExtraPrimes.p1057372046781162536274034354686893329625329,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2503 : Nat.Prime 2503 :=
  OMA.HigherPrimes.verifiedPrime 2503 3 1 12 [3, 3, 139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p139,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6592903 : Nat.Prime 6592903 :=
  OMA.HigherPrimes.verifiedPrime 6592903 5 1 23 [3, 439, 2503] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p439,OMA.LowExtraPrimes.p2503,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p857077391 : Nat.Prime 857077391 :=
  OMA.HigherPrimes.verifiedPrime 857077391 7 1 30 [5, 13, 6592903] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.LowExtraPrimes.p6592903,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4467053 : Nat.Prime 4467053 :=
  OMA.HigherPrimes.verifiedPrime 4467053 2 2 23 [19, 53, 1109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p53,OMA.SevenMultPrimes.p1109,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1726801875893 : Nat.Prime 1726801875893 :=
  OMA.HigherPrimes.verifiedPrime 1726801875893 2 2 41 [241, 401, 4467053] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p241,OMA.SparsePowerPrimes.p401,OMA.LowExtraPrimes.p4467053,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8999 : Nat.Prime 8999 :=
  OMA.HigherPrimes.verifiedPrime 8999 7 1 14 [11, 409] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p409,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1446427 : Nat.Prime 1446427 :=
  OMA.HigherPrimes.verifiedPrime 1446427 2 1 21 [3, 3, 107, 751] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p107,OMA.SparsePowerPrimes.p751,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p203549 : Nat.Prime 203549 :=
  OMA.HigherPrimes.verifiedPrime 203549 2 2 18 [151, 337] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p151,OMA.SparsePowerPrimes.p337,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2849687 : Nat.Prime 2849687 :=
  OMA.HigherPrimes.verifiedPrime 2849687 5 1 22 [7, 203549] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.LowExtraPrimes.p203549,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2708667917581845209850173 : Nat.Prime 2708667917581845209850173 :=
  OMA.HigherPrimes.verifiedPrime 2708667917581845209850173 2 2 82 [19, 67, 8999, 14341, 1446427, 2849687] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p67,OMA.LowExtraPrimes.p8999,OMA.LowClassPrimes.p14341,OMA.LowExtraPrimes.p1446427,OMA.LowExtraPrimes.p2849687,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4339286003966116026179977147 : Nat.Prime 4339286003966116026179977147 :=
  OMA.HigherPrimes.verifiedPrime 4339286003966116026179977147 2 1 92 [3, 3, 89, 2708667917581845209850173] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p89,OMA.LowExtraPrimes.p2708667917581845209850173,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3271118682657808972943461612540187 : Nat.Prime 3271118682657808972943461612540187 :=
  OMA.HigherPrimes.verifiedPrime 3271118682657808972943461612540187 2 1 112 [37, 61, 167, 4339286003966116026179977147] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p61,OMA.FermatPathPrimes.p167,OMA.LowExtraPrimes.p4339286003966116026179977147,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p787 : Nat.Prime 787 :=
  OMA.HigherPrimes.verifiedPrime 787 2 1 10 [3, 131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p131,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4723 : Nat.Prime 4723 :=
  OMA.HigherPrimes.verifiedPrime 4723 2 1 13 [3, 787] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.LowExtraPrimes.p787,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1977482317 : Nat.Prime 1977482317 :=
  OMA.HigherPrimes.verifiedPrime 1977482317 6 2 31 [3, 23, 37, 41, 4723] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p41,OMA.LowExtraPrimes.p4723,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11317 : Nat.Prime 11317 :=
  OMA.HigherPrimes.verifiedPrime 11317 2 2 14 [3, 23, 41] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p41,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1213 : Nat.Prime 1213 :=
  OMA.HigherPrimes.verifiedPrime 1213 2 2 11 [3, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p101,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p655021 : Nat.Prime 655021 :=
  OMA.HigherPrimes.verifiedPrime 655021 6 2 20 [3, 3, 3, 5, 1213] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.LowExtraPrimes.p1213,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p74128726571 : Nat.Prime 74128726571 :=
  OMA.HigherPrimes.verifiedPrime 74128726571 6 1 37 [5, 11317, 655021] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.LowExtraPrimes.p11317,OMA.LowExtraPrimes.p655021,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p6449 : Nat.Prime 6449 :=
  OMA.HigherPrimes.verifiedPrime 6449 3 4 13 [13, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.LowExtraPrimes

#print axioms OMA.LowExtraPrimes.p6449
