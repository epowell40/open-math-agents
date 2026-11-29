import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit62_1 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 12857380619375557476353 5 from five_missing 12857380619375557476353) (by decide +kernel)

theorem omit62_2 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 12857380619375557476353 1512713 from absent_component prime1512713 (by decide) (absent1512713 (by decide))) (by decide +kernel)

theorem omit62_3 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 12857380619375557476353 26561 from absent_component prime26561 (by decide) (absent26561 (by decide))) (by decide +kernel)

theorem omit62_4 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 12857380619375557476353 2660737 from absent_component prime2660737 (by decide) (absent2660737 (by decide))) (by decide +kernel)

theorem omit62_5 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 12857380619375557476353 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit62_11 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^11)≠2^11 :=
  no_power_layer C (show Missing 12857380619375557476353 286721 from absent_component prime286721 (by decide) (absent286721 (by decide))) (by decide +kernel)

theorem omit62_12 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 12857380619375557476353 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit62_16 {n : ℕ} (C : SingleCase n 12857380619375557476353) :
    n.factorization 12857380619375557476353%(2*2^16)≠2^16 :=
  no_power_layer C (show Missing 12857380619375557476353 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple62 {n : ℕ} (C : SingleCase n 12857380619375557476353) : 2^6∣n.factorization 12857380619375557476353 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p12857380619375557476353 C.large C.high)
  have d4 : 4∣n.factorization 12857380619375557476353 := by
    have bad := omit62_1 C
    clear * - d2 bad
    change n.factorization 12857380619375557476353%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 12857380619375557476353 := by
    have bad := omit62_2 C
    clear * - d4 bad
    change n.factorization 12857380619375557476353%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 12857380619375557476353 := by
    have bad := omit62_3 C
    clear * - d8 bad
    change n.factorization 12857380619375557476353%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 12857380619375557476353 := by
    have bad := omit62_4 C
    clear * - d16 bad
    change n.factorization 12857380619375557476353%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 12857380619375557476353 := by
    have bad := omit62_5 C
    clear * - d32 bad
    change n.factorization 12857380619375557476353%64≠32 at bad
    omega
  exact d64

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple62
