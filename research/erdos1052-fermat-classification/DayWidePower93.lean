import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit93_1 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 5 from five_missing 7316007754729683197725441917976577) (by decide +kernel)

theorem omit93_2 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit93_5 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 769 from absent_component OMA.SparsePowerPrimes.p769 (by decide) (absent769 (by decide))) (by decide +kernel)

theorem omit93_6 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit93_7 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 57089 from absent_component prime57089 (by decide) (absent57089 (by decide))) (by decide +kernel)

theorem omit93_9 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 1143809 from absent_component prime1143809 (by decide) (absent1143809 (by decide))) (by decide +kernel)

theorem omit93_15 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) :
    n.factorization 7316007754729683197725441917976577%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 7316007754729683197725441917976577 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple93 {n : ℕ} (C : SingleCase n 7316007754729683197725441917976577) : 2^3∣n.factorization 7316007754729683197725441917976577 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p7316007754729683197725441917976577 C.large C.high)
  have d4 : 4∣n.factorization 7316007754729683197725441917976577 := by
    have bad := omit93_1 C
    clear * - d2 bad
    change n.factorization 7316007754729683197725441917976577%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 7316007754729683197725441917976577 := by
    have bad := omit93_2 C
    clear * - d4 bad
    change n.factorization 7316007754729683197725441917976577%8≠4 at bad
    omega
  exact d8

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple93
