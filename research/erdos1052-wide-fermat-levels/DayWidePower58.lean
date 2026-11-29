import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit58_2 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 219055085875300925441 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit58_4 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 219055085875300925441 9473 from absent_component prime9473 (by decide) (absent9473 (by decide))) (by decide +kernel)

theorem omit58_7 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 219055085875300925441 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit58_9 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 219055085875300925441 37889 from absent_component prime37889 (by decide) (absent37889 (by decide))) (by decide +kernel)

theorem omit58_10 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 219055085875300925441 18433 from absent_component prime18433 (by decide) (absent18433 (by decide))) (by decide +kernel)

theorem omit58_12 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 219055085875300925441 40961 from absent_component prime40961 (by decide) (absent40961 (by decide))) (by decide +kernel)

theorem omit58_13 {n : ℕ} (C : SingleCase n 219055085875300925441) :
    n.factorization 219055085875300925441%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 219055085875300925441 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple58 {n : ℕ} (C : SingleCase n 219055085875300925441) : 2^1∣n.factorization 219055085875300925441 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p219055085875300925441 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple58
