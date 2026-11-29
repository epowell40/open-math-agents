import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit55_1 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 4179340454199820289 3673 from absent_component prime3673 (by decide) (absent3673 (by decide))) (by decide +kernel)

theorem omit55_2 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 4179340454199820289 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit55_3 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 4179340454199820289 1648417 from absent_component prime1648417 (by decide) (absent1648417 (by decide))) (by decide +kernel)

theorem omit55_5 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 4179340454199820289 1217 from absent_component OMA.SparsePowerPrimes.p1217 (by decide) (absent1217 (by decide))) (by decide +kernel)

theorem omit55_6 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 4179340454199820289 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit55_8 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 4179340454199820289 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit55_9 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 4179340454199820289 525313 from absent_component prime525313 (by decide) (absent525313 (by decide))) (by decide +kernel)

theorem omit55_11 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^11)≠2^11 :=
  no_power_layer C (show Missing 4179340454199820289 12289 from absent_component OMA.SparsePowerPrimes.p12289 (by decide) (absent12289 (by decide))) (by decide +kernel)

theorem omit55_12 {n : ℕ} (C : SingleCase n 4179340454199820289) :
    n.factorization 4179340454199820289%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 4179340454199820289 147457 from absent_component prime147457 (by decide) (absent147457 (by decide))) (by decide +kernel)

theorem multiple55 {n : ℕ} (C : SingleCase n 4179340454199820289) : 2^4∣n.factorization 4179340454199820289 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p4179340454199820289 C.large C.high)
  have d4 : 4∣n.factorization 4179340454199820289 := by
    have bad := omit55_1 C
    clear * - d2 bad
    change n.factorization 4179340454199820289%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 4179340454199820289 := by
    have bad := omit55_2 C
    clear * - d4 bad
    change n.factorization 4179340454199820289%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 4179340454199820289 := by
    have bad := omit55_3 C
    clear * - d8 bad
    change n.factorization 4179340454199820289%16≠8 at bad
    omega
  exact d16

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple55
