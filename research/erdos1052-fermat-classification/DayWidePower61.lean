import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit61_1 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 4057181540151185357230047233 5 from five_missing 4057181540151185357230047233) (by decide +kernel)

theorem omit61_2 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 4057181540151185357230047233 37057 from absent_component prime37057 (by decide) (absent37057 (by decide))) (by decide +kernel)

theorem omit61_3 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 4057181540151185357230047233 113 from absent_component OMA.FermatPathPrimes.p113 (by decide) (absent113 (by decide))) (by decide +kernel)

theorem omit61_5 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 4057181540151185357230047233 641 from absent_component OMA.SparsePowerPrimes.p641 (by decide) (absent641 (by decide))) (by decide +kernel)

theorem omit61_6 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 4057181540151185357230047233 7937 from absent_component prime7937 (by decide) (absent7937 (by decide))) (by decide +kernel)

theorem omit61_7 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 4057181540151185357230047233 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit61_10 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 4057181540151185357230047233 495617 from absent_component prime495617 (by decide) (absent495617 (by decide))) (by decide +kernel)

theorem omit61_15 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 4057181540151185357230047233 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit61_17 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) :
    n.factorization 4057181540151185357230047233%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 4057181540151185357230047233 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple61 {n : ℕ} (C : SingleCase n 4057181540151185357230047233) : 2^4∣n.factorization 4057181540151185357230047233 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p4057181540151185357230047233 C.large C.high)
  have d4 : 4∣n.factorization 4057181540151185357230047233 := by
    have bad := omit61_1 C
    clear * - d2 bad
    change n.factorization 4057181540151185357230047233%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 4057181540151185357230047233 := by
    have bad := omit61_2 C
    clear * - d4 bad
    change n.factorization 4057181540151185357230047233%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 4057181540151185357230047233 := by
    have bad := omit61_3 C
    clear * - d8 bad
    change n.factorization 4057181540151185357230047233%16≠8 at bad
    omega
  exact d16

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple61
