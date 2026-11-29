import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit125_2 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 137 from absent_component OMA.FermatPathPrimes.p137 (by decide) (absent137 (by decide))) (by decide +kernel)

theorem omit125_3 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit125_7 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit125_8 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 1686017 from absent_component prime1686017 (by decide) (absent1686017 (by decide))) (by decide +kernel)

theorem omit125_9 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 163841 from absent_component OMA.SparsePowerPrimes.p163841 (by decide) (absent163841 (by decide))) (by decide +kernel)

theorem omit125_10 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 12289 from absent_component OMA.SparsePowerPrimes.p12289 (by decide) (absent12289 (by decide))) (by decide +kernel)

theorem omit125_13 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 737281 from absent_component prime737281 (by decide) (absent737281 (by decide))) (by decide +kernel)

theorem omit125_15 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit125_16 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) :
    n.factorization 850705917302346158658436518579420528641%(2*2^16)≠2^16 :=
  no_power_layer C (show Missing 850705917302346158658436518579420528641 1179649 from absent_component prime1179649 (by decide) (absent1179649 (by decide))) (by decide +kernel)

theorem multiple125 {n : ℕ} (C : SingleCase n 850705917302346158658436518579420528641) : 2^1∣n.factorization 850705917302346158658436518579420528641 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p850705917302346158658436518579420528641 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple125
