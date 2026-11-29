import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit147_2 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 6089 from absent_component prime6089 (by decide) (absent6089 (by decide))) (by decide +kernel)

theorem omit147_3 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit147_5 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 78401 from absent_component prime78401 (by decide) (absent78401 (by decide))) (by decide +kernel)

theorem omit147_7 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit147_9 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 119809 from absent_component prime119809 (by decide) (absent119809 (by decide))) (by decide +kernel)

theorem omit147_10 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 18433 from absent_component prime18433 (by decide) (absent18433 (by decide))) (by decide +kernel)

theorem omit147_13 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit147_16 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^16)≠2^16 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 1179649 from absent_component prime1179649 (by decide) (absent1179649 (by decide))) (by decide +kernel)

theorem omit147_17 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) :
    n.factorization 2230074519853062314153571827264836150598041600001%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 2230074519853062314153571827264836150598041600001 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple147 {n : ℕ} (C : SingleCase n 2230074519853062314153571827264836150598041600001) : 2^1∣n.factorization 2230074519853062314153571827264836150598041600001 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple147
