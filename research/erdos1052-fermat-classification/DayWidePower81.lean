import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit81_1 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 5241902353849032101525979137 5 from five_missing 5241902353849032101525979137) (by decide +kernel)

theorem omit81_2 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 5241902353849032101525979137 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit81_3 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 5241902353849032101525979137 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit81_5 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 5241902353849032101525979137 28289 from absent_component prime28289 (by decide) (absent28289 (by decide))) (by decide +kernel)

theorem omit81_6 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 5241902353849032101525979137 641 from absent_component OMA.SparsePowerPrimes.p641 (by decide) (absent641 (by decide))) (by decide +kernel)

theorem omit81_7 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 5241902353849032101525979137 7681 from absent_component OMA.SparsePowerPrimes.p7681 (by decide) (absent7681 (by decide))) (by decide +kernel)

theorem omit81_12 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 5241902353849032101525979137 163841 from absent_component OMA.SparsePowerPrimes.p163841 (by decide) (absent163841 (by decide))) (by decide +kernel)

theorem omit81_13 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 5241902353849032101525979137 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit81_17 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) :
    n.factorization 5241902353849032101525979137%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 5241902353849032101525979137 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple81 {n : ℕ} (C : SingleCase n 5241902353849032101525979137) : 2^4∣n.factorization 5241902353849032101525979137 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p5241902353849032101525979137 C.large C.high)
  have d4 : 4∣n.factorization 5241902353849032101525979137 := by
    have bad := omit81_1 C
    clear * - d2 bad
    change n.factorization 5241902353849032101525979137%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 5241902353849032101525979137 := by
    have bad := omit81_2 C
    clear * - d4 bad
    change n.factorization 5241902353849032101525979137%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 5241902353849032101525979137 := by
    have bad := omit81_3 C
    clear * - d8 bad
    change n.factorization 5241902353849032101525979137%16≠8 at bad
    omega
  exact d16

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple81
