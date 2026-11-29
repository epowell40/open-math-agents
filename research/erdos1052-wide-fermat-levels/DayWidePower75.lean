import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit75_1 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 520961043404985083798310879233 5 from five_missing 520961043404985083798310879233) (by decide +kernel)

theorem omit75_3 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 520961043404985083798310879233 113 from absent_component OMA.FermatPathPrimes.p113 (by decide) (absent113 (by decide))) (by decide +kernel)

theorem omit75_5 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 520961043404985083798310879233 535489 from absent_component prime535489 (by decide) (absent535489 (by decide))) (by decide +kernel)

theorem omit75_7 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 520961043404985083798310879233 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit75_8 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 520961043404985083798310879233 19457 from absent_component OMA.SparsePowerPrimes.p19457 (by decide) (absent19457 (by decide))) (by decide +kernel)

theorem omit75_9 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 520961043404985083798310879233 12289 from absent_component OMA.SparsePowerPrimes.p12289 (by decide) (absent12289 (by decide))) (by decide +kernel)

theorem omit75_12 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 520961043404985083798310879233 114689 from absent_component OMA.SparsePowerPrimes.p114689 (by decide) (absent114689 (by decide))) (by decide +kernel)

theorem omit75_13 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 520961043404985083798310879233 147457 from absent_component prime147457 (by decide) (absent147457 (by decide))) (by decide +kernel)

theorem omit75_15 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) :
    n.factorization 520961043404985083798310879233%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 520961043404985083798310879233 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple75 {n : ℕ} (C : SingleCase n 520961043404985083798310879233) : 2^2∣n.factorization 520961043404985083798310879233 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p520961043404985083798310879233 C.large C.high)
  have d4 : 4∣n.factorization 520961043404985083798310879233 := by
    have bad := omit75_1 C
    clear * - d2 bad
    change n.factorization 520961043404985083798310879233%4≠2 at bad
    omega
  exact d4

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple75
