import DayWideFermatTable
import DaySparseUniversalEven
import DaySparsePowers

namespace OMA.FermatPaths.WidePowers
set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

theorem absent11 {z : ℕ} (large : 3000000<z) : Absent z 11 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent17 {z : ℕ} (large : 3000000<z) : Absent z 17 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent23 {z : ℕ} (large : 3000000<z) : Absent z 23 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent29 {z : ℕ} (large : 3000000<z) : Absent z 29 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent41 {z : ℕ} (large : 3000000<z) : Absent z 41 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent43 {z : ℕ} (large : 3000000<z) : Absent z 43 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem absent47 {z : ℕ} (large : 3000000<z) : Absent z 47 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent53 {z : ℕ} (large : 3000000<z) : Absent z 53 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent59 {z : ℕ} (large : 3000000<z) : Absent z 59 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent71 {z : ℕ} (large : 3000000<z) : Absent z 71 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent83 {z : ℕ} (large : 3000000<z) : Absent z 83 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent89 {z : ℕ} (large : 3000000<z) : Absent z 89 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent113 {z : ℕ} (large : 3000000<z) : Absent z 113 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent137 {z : ℕ} (large : 3000000<z) : Absent z 137 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent229 {z : ℕ} (large : 3000000<z) : Absent z 229 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p23 (by decide) (by decide) (absent23 large)
theorem absent241 {z : ℕ} (large : 3000000<z) : Absent z 241 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem absent257 {z : ℕ} (large : 3000000<z) : Absent z 257 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent281 {z : ℕ} (large : 3000000<z) : Absent z 281 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent283 {z : ℕ} (large : 3000000<z) : Absent z 283 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p71 (by decide) (by decide) (absent71 large)
theorem absent331 {z : ℕ} (large : 3000000<z) : Absent z 331 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p83 (by decide) (by decide) (absent83 large)
theorem absent353 {z : ℕ} (large : 3000000<z) : Absent z 353 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent521 {z : ℕ} (large : 3000000<z) : Absent z 521 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent641 {z : ℕ} (large : 3000000<z) : Absent z 641 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent701 {z : ℕ} (large : 3000000<z) : Absent z 701 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime709 : Nat.Prime 709 := by norm_num
theorem absent709 {z : ℕ} (large : 3000000<z) : Absent z 709 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p71 (by decide) (by decide) (absent71 large)
theorem absent769 {z : ℕ} (large : 3000000<z) : Absent z 769 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem absent1013 {z : ℕ} (large : 3000000<z) : Absent z 1013 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent1187 {z : ℕ} (large : 3000000<z) : Absent z 1187 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent1217 {z : ℕ} (large : 3000000<z) : Absent z 1217 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent1229 {z : ℕ} (large : 3000000<z) : Absent z 1229 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1471 : Nat.Prime 1471 := by norm_num
theorem absent1471 {z : ℕ} (large : 3000000<z) : Absent z 1471 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p23 (by decide) (by decide) (absent23 large)
theorem absent1601 {z : ℕ} (large : 3000000<z) : Absent z 1601 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent1607 {z : ℕ} (large : 3000000<z) : Absent z 1607 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime2089 : Nat.Prime 2089 := by norm_num
theorem absent2089 {z : ℕ} (large : 3000000<z) : Absent z 2089 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem absent2417 {z : ℕ} (large : 3000000<z) : Absent z 2417 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent2647 {z : ℕ} (large : 3000000<z) : Absent z 2647 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p331 (by decide) (by decide) (absent331 large)
theorem prime3467 : Nat.Prime 3467 := by norm_num
theorem absent3467 {z : ℕ} (large : 3000000<z) : Absent z 3467 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime3673 : Nat.Prime 3673 := by norm_num
theorem absent3673 {z : ℕ} (large : 3000000<z) : Absent z 3673 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem absent4051 {z : ℕ} (large : 3000000<z) : Absent z 4051 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p1013 (by decide) (by decide) (absent1013 large)
theorem prime4289 : Nat.Prime 4289 := by norm_num
theorem absent4289 {z : ℕ} (large : 3000000<z) : Absent z 4289 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime4481 : Nat.Prime 4481 := by norm_num
theorem absent4481 {z : ℕ} (large : 3000000<z) : Absent z 4481 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime5953 : Nat.Prime 5953 := by norm_num
theorem absent5953 {z : ℕ} (large : 3000000<z) : Absent z 5953 :=
  absent_parent (by decide) (by omega) OMA.SparsePowerPrimes.p229 (by decide) (by decide) (absent229 large)
theorem prime6089 : Nat.Prime 6089 := by norm_num
theorem absent6089 {z : ℕ} (large : 3000000<z) : Absent z 6089 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent7681 {z : ℕ} (large : 3000000<z) : Absent z 7681 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p23 (by decide) (by decide) (absent23 large)
theorem prime7937 : Nat.Prime 7937 := by norm_num
theorem absent7937 {z : ℕ} (large : 3000000<z) : Absent z 7937 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime9439 : Nat.Prime 9439 := by norm_num
theorem absent9439 {z : ℕ} (large : 3000000<z) : Absent z 9439 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p59 (by decide) (by decide) (absent59 large)
theorem prime9473 : Nat.Prime 9473 := by norm_num
theorem absent9473 {z : ℕ} (large : 3000000<z) : Absent z 9473 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime10369 : Nat.Prime 10369 := by norm_num
theorem absent10369 {z : ℕ} (large : 3000000<z) : Absent z 10369 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p17 (by decide) (by decide) (absent17 large)
theorem prime10753 : Nat.Prime 10753 := by norm_num
theorem absent10753 {z : ℕ} (large : 3000000<z) : Absent z 10753 :=
  absent_parent (by decide) (by omega) OMA.SparsePowerPrimes.p283 (by decide) (by decide) (absent283 large)
theorem prime11777 : Nat.Prime 11777 := by norm_num
theorem absent11777 {z : ℕ} (large : 3000000<z) : Absent z 11777 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime11981 : Nat.Prime 11981 := by norm_num
theorem absent11981 {z : ℕ} (large : 3000000<z) : Absent z 11981 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent12289 {z : ℕ} (large : 3000000<z) : Absent z 12289 :=
  absent_parent (by decide) (by omega) OMA.SparsePowerPrimes.p1229 (by decide) (by decide) (absent1229 large)
theorem prime13313 : Nat.Prime 13313 := by norm_num
theorem absent13313 {z : ℕ} (large : 3000000<z) : Absent z 13313 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime16069 : Nat.Prime 16069 := by norm_num
theorem absent16069 {z : ℕ} (large : 3000000<z) : Absent z 16069 :=
  absent_parent (by decide) (by omega) OMA.SevenMultPrimes.p1607 (by decide) (by decide) (absent1607 large)
theorem prime17729 : Nat.Prime 17729 := by norm_num
theorem absent17729 {z : ℕ} (large : 3000000<z) : Absent z 17729 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime18433 : Nat.Prime 18433 := by norm_num
theorem absent18433 {z : ℕ} (large : 3000000<z) : Absent z 18433 :=
  absent_parent (by decide) (by omega) prime709 (by decide) (by decide) (absent709 large)
theorem absent19457 {z : ℕ} (large : 3000000<z) : Absent z 19457 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime20113 : Nat.Prime 20113 := by norm_num
theorem absent20113 {z : ℕ} (large : 3000000<z) : Absent z 20113 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p89 (by decide) (by decide) (absent89 large)
theorem prime20593 : Nat.Prime 20593 := by norm_num
theorem absent20593 {z : ℕ} (large : 3000000<z) : Absent z 20593 :=
  absent_parent (by decide) (by omega) prime1471 (by decide) (by decide) (absent1471 large)
theorem prime23593 : Nat.Prime 23593 := by norm_num
theorem absent23593 {z : ℕ} (large : 3000000<z) : Absent z 23593 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p47 (by decide) (by decide) (absent47 large)
theorem prime26561 : Nat.Prime 26561 := by norm_num
theorem absent26561 {z : ℕ} (large : 3000000<z) : Absent z 26561 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime28289 : Nat.Prime 28289 := by norm_num
theorem absent28289 {z : ℕ} (large : 3000000<z) : Absent z 28289 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime35201 : Nat.Prime 35201 := by norm_num
theorem absent35201 {z : ℕ} (large : 3000000<z) : Absent z 35201 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime37057 : Nat.Prime 37057 := by norm_num
theorem absent37057 {z : ℕ} (large : 3000000<z) : Absent z 37057 :=
  absent_parent (by decide) (by omega) OMA.WidePathPrimes.p2647 (by decide) (by decide) (absent2647 large)
theorem prime37889 : Nat.Prime 37889 := by norm_num
theorem absent37889 {z : ℕ} (large : 3000000<z) : Absent z 37889 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime40961 : Nat.Prime 40961 := by norm_num
theorem absent40961 {z : ℕ} (large : 3000000<z) : Absent z 40961 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime53549 : Nat.Prime 53549 := by norm_num
theorem absent53549 {z : ℕ} (large : 3000000<z) : Absent z 53549 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime57089 : Nat.Prime 57089 := by norm_num
theorem absent57089 {z : ℕ} (large : 3000000<z) : Absent z 57089 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent59393 {z : ℕ} (large : 3000000<z) : Absent z 59393 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent65537 {z : ℕ} (large : 3000000<z) : Absent z 65537 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime74209 : Nat.Prime 74209 := by norm_num
theorem absent74209 {z : ℕ} (large : 3000000<z) : Absent z 74209 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p41 (by decide) (by decide) (absent41 large)
theorem prime78401 : Nat.Prime 78401 := by norm_num
theorem absent78401 {z : ℕ} (large : 3000000<z) : Absent z 78401 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime80897 : Nat.Prime 80897 := by norm_num
theorem absent80897 {z : ℕ} (large : 3000000<z) : Absent z 80897 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime87041 : Nat.Prime 87041 := by norm_num
theorem absent87041 {z : ℕ} (large : 3000000<z) : Absent z 87041 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime109121 : Nat.Prime 109121 := by norm_num
theorem absent109121 {z : ℕ} (large : 3000000<z) : Absent z 109121 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent114689 {z : ℕ} (large : 3000000<z) : Absent z 114689 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime119809 : Nat.Prime 119809 := by norm_num
theorem absent119809 {z : ℕ} (large : 3000000<z) : Absent z 119809 :=
  absent_parent (by decide) (by omega) prime11981 (by decide) (by decide) (absent11981 large)
theorem prime147457 : Nat.Prime 147457 := by norm_num
theorem absent147457 {z : ℕ} (large : 3000000<z) : Absent z 147457 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p17 (by decide) (by decide) (absent17 large)
theorem prime150401 : Nat.Prime 150401 := by norm_num
theorem absent150401 {z : ℕ} (large : 3000000<z) : Absent z 150401 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem absent163841 {z : ℕ} (large : 3000000<z) : Absent z 163841 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime184321 : Nat.Prime 184321 := by norm_num
theorem absent184321 {z : ℕ} (large : 3000000<z) : Absent z 184321 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p23 (by decide) (by decide) (absent23 large)
theorem prime193793 : Nat.Prime 193793 := by norm_num
theorem absent193793 {z : ℕ} (large : 3000000<z) : Absent z 193793 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime203393 : Nat.Prime 203393 := by norm_num
theorem absent203393 {z : ℕ} (large : 3000000<z) : Absent z 203393 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime225353 : Nat.Prime 225353 := by norm_num
theorem absent225353 {z : ℕ} (large : 3000000<z) : Absent z 225353 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime225529 : Nat.Prime 225529 := by norm_num
theorem absent225529 {z : ℕ} (large : 3000000<z) : Absent z 225529 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p1187 (by decide) (by decide) (absent1187 large)
theorem prime233297 : Nat.Prime 233297 := by norm_num
theorem absent233297 {z : ℕ} (large : 3000000<z) : Absent z 233297 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime242689 : Nat.Prime 242689 := by norm_num
theorem absent242689 {z : ℕ} (large : 3000000<z) : Absent z 242689 :=
  absent_parent (by decide) (by omega) prime3467 (by decide) (by decide) (absent3467 large)
theorem prime262657 : Nat.Prime 262657 := by norm_num
theorem absent262657 {z : ℕ} (large : 3000000<z) : Absent z 262657 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem prime270337 : Nat.Prime 270337 := by norm_num
theorem absent270337 {z : ℕ} (large : 3000000<z) : Absent z 270337 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p29 (by decide) (by decide) (absent29 large)
theorem prime286721 : Nat.Prime 286721 := by norm_num
theorem absent286721 {z : ℕ} (large : 3000000<z) : Absent z 286721 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime319489 : Nat.Prime 319489 := by norm_num
theorem absent319489 {z : ℕ} (large : 3000000<z) : Absent z 319489 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p43 (by decide) (by decide) (absent43 large)
theorem prime417793 : Nat.Prime 417793 := by norm_num
theorem absent417793 {z : ℕ} (large : 3000000<z) : Absent z 417793 :=
  absent_parent (by decide) (by omega) prime16069 (by decide) (by decide) (absent16069 large)
theorem prime495617 : Nat.Prime 495617 := by norm_num
theorem absent495617 {z : ℕ} (large : 3000000<z) : Absent z 495617 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime514049 : Nat.Prime 514049 := by norm_num
theorem absent514049 {z : ℕ} (large : 3000000<z) : Absent z 514049 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime525313 : Nat.Prime 525313 := by norm_num
theorem absent525313 {z : ℕ} (large : 3000000<z) : Absent z 525313 :=
  absent_parent (by decide) (by omega) prime262657 (by decide) (by decide) (absent262657 large)
theorem prime535489 : Nat.Prime 535489 := by norm_num
theorem absent535489 {z : ℕ} (large : 3000000<z) : Absent z 535489 :=
  absent_parent (by decide) (by omega) prime53549 (by decide) (by decide) (absent53549 large)
theorem prime557057 : Nat.Prime 557057 := by norm_num
theorem absent557057 {z : ℕ} (large : 3000000<z) : Absent z 557057 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime585217 : Nat.Prime 585217 := by norm_num
theorem absent585217 {z : ℕ} (large : 3000000<z) : Absent z 585217 :=
  absent_parent (by decide) (by omega) prime9439 (by decide) (by decide) (absent9439 large)
theorem prime592897 : Nat.Prime 592897 := by norm_num
theorem absent592897 {z : ℕ} (large : 3000000<z) : Absent z 592897 :=
  absent_parent (by decide) (by omega) OMA.SparsePowerPrimes.p521 (by decide) (by decide) (absent521 large)
theorem prime638977 : Nat.Prime 638977 := by norm_num
theorem absent638977 {z : ℕ} (large : 3000000<z) : Absent z 638977 :=
  absent_parent (by decide) (by omega) prime319489 (by decide) (by decide) (absent319489 large)
theorem prime737281 : Nat.Prime 737281 := by norm_num
theorem absent737281 {z : ℕ} (large : 3000000<z) : Absent z 737281 :=
  absent_parent (by decide) (by omega) OMA.SevenMultPrimes.p4051 (by decide) (by decide) (absent4051 large)
theorem prime786433 : Nat.Prime 786433 := by norm_num
theorem absent786433 {z : ℕ} (large : 3000000<z) : Absent z 786433 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p11 (by decide) (by decide) (absent11 large)
theorem prime1073153 : Nat.Prime 1073153 := by norm_num
theorem absent1073153 {z : ℕ} (large : 3000000<z) : Absent z 1073153 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1143809 : Nat.Prime 1143809 := by norm_num
theorem absent1143809 {z : ℕ} (large : 3000000<z) : Absent z 1143809 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1179649 : Nat.Prime 1179649 := by norm_num
theorem absent1179649 {z : ℕ} (large : 3000000<z) : Absent z 1179649 :=
  absent_parent (by decide) (by omega) prime23593 (by decide) (by decide) (absent23593 large)
theorem prime1188353 : Nat.Prime 1188353 := by norm_num
theorem absent1188353 {z : ℕ} (large : 3000000<z) : Absent z 1188353 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1512713 : Nat.Prime 1512713 := by norm_num
theorem absent1512713 {z : ℕ} (large : 3000000<z) : Absent z 1512713 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1589249 : Nat.Prime 1589249 := by norm_num
theorem absent1589249 {z : ℕ} (large : 3000000<z) : Absent z 1589249 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1648417 : Nat.Prime 1648417 := by norm_num
theorem absent1648417 {z : ℕ} (large : 3000000<z) : Absent z 1648417 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p29 (by decide) (by decide) (absent29 large)
theorem prime1686017 : Nat.Prime 1686017 := by norm_num
theorem absent1686017 {z : ℕ} (large : 3000000<z) : Absent z 1686017 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime1850369 : Nat.Prime 1850369 := by norm_num
theorem absent1850369 {z : ℕ} (large : 3000000<z) : Absent z 1850369 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime2343553 : Nat.Prime 2343553 := by norm_num
theorem absent2343553 {z : ℕ} (large : 3000000<z) : Absent z 2343553 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p53 (by decide) (by decide) (absent53 large)
theorem prime2424833 : Nat.Prime 2424833 := by norm_num
theorem absent2424833 {z : ℕ} (large : 3000000<z) : Absent z 2424833 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)
theorem prime2660737 : Nat.Prime 2660737 := by norm_num
theorem absent2660737 {z : ℕ} (large : 3000000<z) : Absent z 2660737 :=
  absent_parent (by decide) (by omega) OMA.FermatPathPrimes.p17 (by decide) (by decide) (absent17 large)
theorem prime2864129 : Nat.Prime 2864129 := by norm_num
theorem absent2864129 {z : ℕ} (large : 3000000<z) : Absent z 2864129 :=
  absent_terminal (by decide) (by decide) (by omega) (by decide)

theorem toCase {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (large : 2100≤z) (tl : 4≤t) (level : padicValNat 2 n%(2*2^t)=2^t) : SingleCase n z := by
  have F := (singleton_fermat_factor h only zp large tl level).1
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  exact ⟨h,only,fermat_member h level zp (by omega) F,large,by omega⟩

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.toCase
