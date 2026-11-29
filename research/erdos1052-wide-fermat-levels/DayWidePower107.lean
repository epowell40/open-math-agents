import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit107_2 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 353 from absent_component OMA.FermatPathPrimes.p353 (by decide) (absent353 (by decide))) (by decide +kernel)

theorem omit107_3 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit107_6 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit107_7 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 13313 from absent_component prime13313 (by decide) (absent13313 (by decide))) (by decide +kernel)

theorem omit107_8 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 10753 from absent_component prime10753 (by decide) (absent10753 (by decide))) (by decide +kernel)

theorem omit107_9 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 242689 from absent_component prime242689 (by decide) (absent242689 (by decide))) (by decide +kernel)

theorem omit107_11 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^11)≠2^11 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 40961 from absent_component prime40961 (by decide) (absent40961 (by decide))) (by decide +kernel)

theorem omit107_14 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) :
    n.factorization 3346902437331832346018436558958369334886401%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 3346902437331832346018436558958369334886401 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple107 {n : ℕ} (C : SingleCase n 3346902437331832346018436558958369334886401) : 2^1∣n.factorization 3346902437331832346018436558958369334886401 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple107
