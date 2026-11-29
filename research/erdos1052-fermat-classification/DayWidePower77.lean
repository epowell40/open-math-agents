import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit77_1 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 256896736668108699625062401 29 from absent_component OMA.FermatPathPrimes.p29 (by decide) (absent29 (by decide))) (by decide +kernel)

theorem omit77_2 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 256896736668108699625062401 150401 from absent_component prime150401 (by decide) (absent150401 (by decide))) (by decide +kernel)

theorem omit77_3 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 256896736668108699625062401 2343553 from absent_component prime2343553 (by decide) (absent2343553 (by decide))) (by decide +kernel)

theorem omit77_5 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 256896736668108699625062401 1601 from absent_component OMA.FermatPathPrimes.p1601 (by decide) (absent1601 (by decide))) (by decide +kernel)

theorem omit77_6 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 256896736668108699625062401 1188353 from absent_component prime1188353 (by decide) (absent1188353 (by decide))) (by decide +kernel)

theorem omit77_7 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 256896736668108699625062401 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit77_8 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 256896736668108699625062401 585217 from absent_component prime585217 (by decide) (absent585217 (by decide))) (by decide +kernel)

theorem omit77_9 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 256896736668108699625062401 1850369 from absent_component prime1850369 (by decide) (absent1850369 (by decide))) (by decide +kernel)

theorem omit77_10 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 256896736668108699625062401 514049 from absent_component prime514049 (by decide) (absent514049 (by decide))) (by decide +kernel)

theorem omit77_12 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 256896736668108699625062401 417793 from absent_component prime417793 (by decide) (absent417793 (by decide))) (by decide +kernel)

theorem omit77_15 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 256896736668108699625062401 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit77_16 {n : ℕ} (C : SingleCase n 256896736668108699625062401) :
    n.factorization 256896736668108699625062401%(2*2^16)≠2^16 :=
  no_power_layer C (show Missing 256896736668108699625062401 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple77 {n : ℕ} (C : SingleCase n 256896736668108699625062401) : 2^4∣n.factorization 256896736668108699625062401 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p256896736668108699625062401 C.large C.high)
  have d4 : 4∣n.factorization 256896736668108699625062401 := by
    have bad := omit77_1 C
    clear * - d2 bad
    change n.factorization 256896736668108699625062401%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 256896736668108699625062401 := by
    have bad := omit77_2 C
    clear * - d4 bad
    change n.factorization 256896736668108699625062401%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 256896736668108699625062401 := by
    have bad := omit77_3 C
    clear * - d8 bad
    change n.factorization 256896736668108699625062401%16≠8 at bad
    omega
  exact d16

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple77
