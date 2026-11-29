import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit83_1 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 5 from five_missing 246947940268608417020015902258307792897) (by decide +kernel)

theorem omit83_4 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 641 from absent_component OMA.SparsePowerPrimes.p641 (by decide) (absent641 (by decide))) (by decide +kernel)

theorem omit83_5 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit83_6 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 769 from absent_component OMA.SparsePowerPrimes.p769 (by decide) (absent769 (by decide))) (by decide +kernel)

theorem omit83_9 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 13313 from absent_component prime13313 (by decide) (absent13313 (by decide))) (by decide +kernel)

theorem omit83_12 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 40961 from absent_component prime40961 (by decide) (absent40961 (by decide))) (by decide +kernel)

theorem omit83_13 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 1589249 from absent_component prime1589249 (by decide) (absent1589249 (by decide))) (by decide +kernel)

theorem omit83_14 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) :
    n.factorization 246947940268608417020015902258307792897%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 246947940268608417020015902258307792897 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple83 {n : ℕ} (C : SingleCase n 246947940268608417020015902258307792897) : 2^2∣n.factorization 246947940268608417020015902258307792897 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p246947940268608417020015902258307792897 C.large C.high)
  have d4 : 4∣n.factorization 246947940268608417020015902258307792897 := by
    have bad := omit83_1 C
    clear * - d2 bad
    change n.factorization 246947940268608417020015902258307792897%4≠2 at bad
    omega
  exact d4

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple83
