import DayHigherPrimeBatch00



/-! Lucas certificates for the higher Fermat-factor paths. -/

namespace OMA.HigherPrimes

set_option maxRecDepth 64000

set_option maxHeartbeats 16000000

theorem p13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569 : Nat.Prime 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569 :=
  verifiedPrime 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569 3 290 293 [7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p2203 : Nat.Prime 2203 :=
  verifiedPrime 2203 5 1 12 [3, 367] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p367,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p15541 : Nat.Prime 15541 :=
  verifiedPrime 15541 6 2 14 [3, 5, 7, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p37,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433 : Nat.Prime 131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433 :=
  verifiedPrime 131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433 3 286 316 [31, 2203, 15541] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p31,OMA.HigherPrimes.p2203,OMA.HigherPrimes.p15541,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p907 : Nat.Prime 907 :=
  verifiedPrime 907 2 1 10 [3, 151] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p151,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p58049 : Nat.Prime 58049 :=
  verifiedPrime 58049 3 6 16 [907] (by decide) (by decide) ⟨OMA.HigherPrimes.p907,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p4201 : Nat.Prime 4201 :=
  verifiedPrime 4201 11 3 13 [3, 5, 5, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8822101 : Nat.Prime 8822101 :=
  verifiedPrime 8822101 6 2 24 [3, 5, 5, 7, 4201] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.HigherPrimes.p4201,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 : Nat.Prime 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 :=
  verifiedPrime 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 11 288 325 [3, 5, 593, 8822101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p593,OMA.HigherPrimes.p8822101,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p33211 : Nat.Prime 33211 :=
  verifiedPrime 33211 2 1 16 [3, 3, 3, 3, 5, 41] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481 : Nat.Prime 5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481 :=
  verifiedPrime 5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481 3 289 302 [5, 7, 13, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p1301 : Nat.Prime 1301 :=
  verifiedPrime 1301 2 2 11 [5, 5, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p11519 : Nat.Prime 11519 :=
  verifiedPrime 11519 7 1 14 [13, 443] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.SevenMultPrimes.p443,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p32789847173 : Nat.Prime 32789847173 :=
  verifiedPrime 32789847173 2 2 35 [547, 1301, 11519] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p547,OMA.HigherPrimes.p1301,OMA.HigherPrimes.p11519,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p42463826197062332927101987706886211984284932304414403241388774176314262479026368645953044383690391553 : Nat.Prime 42463826197062332927101987706886211984284932304414403241388774176314262479026368645953044383690391553 :=
  verifiedPrime 42463826197062332927101987706886211984284932304414403241388774176314262479026368645953044383690391553 35 290 335 [3, 7, 31, 32789847173] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p31,OMA.HigherPrimes.p32789847173,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3923 : Nat.Prime 3923 :=
  verifiedPrime 3923 2 1 12 [37, 53] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p53,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p23539 : Nat.Prime 23539 :=
  verifiedPrime 23539 2 1 15 [3, 3923] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p3923,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p57649271 : Nat.Prime 57649271 :=
  verifiedPrime 57649271 7 1 26 [5, 7, 23, 61, 587] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p61,OMA.SevenMultPrimes.p587,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 : Nat.Prime 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 :=
  verifiedPrime 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 13 304 342 [3, 3, 3, 5, 5, 7, 57649271] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.HigherPrimes.p57649271,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p7351 : Nat.Prime 7351 :=
  verifiedPrime 7351 6 1 13 [3, 5, 5, 7, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p9203 : Nat.Prime 9203 :=
  verifiedPrime 9203 2 1 14 [43, 107] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p43,OMA.FermatPathPrimes.p107,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 : Nat.Prime 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 :=
  verifiedPrime 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 7 341 356 [3, 9203] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.HigherPrimes.p9203,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p43649 : Nat.Prime 43649 :=
  verifiedPrime 43649 3 7 16 [11, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p31,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p5834384788483228338551355432892880478495764441568399184910733277665385999017745909419321144094623785063821984198324557029767643137 : Nat.Prime 5834384788483228338551355432892880478495764441568399184910733277665385999017745909419321144094623785063821984198324557029767643137 :=
  verifiedPrime 5834384788483228338551355432892880478495764441568399184910733277665385999017745909419321144094623785063821984198324557029767643137 5 418 432 [3, 13, 13, 17] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p38039 : Nat.Prime 38039 :=
  verifiedPrime 38039 7 1 16 [7, 11, 13, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p51498819577471521700929344311825566892098940385849944679155211312011513636532320837313274625876643267210285289922280502344896479233 : Nat.Prime 51498819577471521700929344311825566892098940385849944679155211312011513636532320837313274625876643267210285289922280502344896479233 :=
  verifiedPrime 51498819577471521700929344311825566892098940385849944679155211312011513636532320837313274625876643267210285289922280502344896479233 3 419 435 [38039] (by decide) (by decide) ⟨OMA.HigherPrimes.p38039,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p3847 : Nat.Prime 3847 :=
  verifiedPrime 3847 5 1 12 [3, 641] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p641,True.intro⟩
    (by decide +kernel) (by decide +kernel)

theorem p48179 : Nat.Prime 48179 :=
  verifiedPrime 48179 6 1 16 [13, 17, 109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p109,True.intro⟩
    (by decide +kernel) (by decide +kernel)

end OMA.HigherPrimes

#print axioms OMA.HigherPrimes.p48179
