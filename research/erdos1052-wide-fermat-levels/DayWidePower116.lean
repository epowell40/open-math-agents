import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit116_1 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 5 from five_missing 4563438810603420826872624280490561141381005313) (by decide +kernel)

theorem omit116_2 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit116_5 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit116_6 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 10369 from absent_component prime10369 (by decide) (absent10369 (by decide))) (by decide +kernel)

theorem omit116_9 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 12289 from absent_component OMA.SparsePowerPrimes.p12289 (by decide) (absent12289 (by decide))) (by decide +kernel)

theorem omit116_11 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^11)≠2^11 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 40961 from absent_component prime40961 (by decide) (absent40961 (by decide))) (by decide +kernel)

theorem omit116_15 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) :
    n.factorization 4563438810603420826872624280490561141381005313%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 4563438810603420826872624280490561141381005313 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple116 {n : ℕ} (C : SingleCase n 4563438810603420826872624280490561141381005313) : 2^3∣n.factorization 4563438810603420826872624280490561141381005313 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p4563438810603420826872624280490561141381005313 C.large C.high)
  have d4 : 4∣n.factorization 4563438810603420826872624280490561141381005313 := by
    have bad := omit116_1 C
    clear * - d2 bad
    change n.factorization 4563438810603420826872624280490561141381005313%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 4563438810603420826872624280490561141381005313 := by
    have bad := omit116_2 C
    clear * - d4 bad
    change n.factorization 4563438810603420826872624280490561141381005313%8≠4 at bad
    omega
  exact d8

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple116
