import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit88_1 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 225529 from absent_component prime225529 (by decide) (absent225529 (by decide))) (by decide +kernel)

theorem omit88_3 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit88_7 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit88_8 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 7681 from absent_component OMA.SparsePowerPrimes.p7681 (by decide) (absent7681 (by decide))) (by decide +kernel)

theorem omit88_9 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 18433 from absent_component prime18433 (by decide) (absent18433 (by decide))) (by decide +kernel)

theorem omit88_10 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem omit88_15 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) :
    n.factorization 148481934042154969241780501829489000449%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 148481934042154969241780501829489000449 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple88 {n : ℕ} (C : SingleCase n 148481934042154969241780501829489000449) : 2^2∣n.factorization 148481934042154969241780501829489000449 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p148481934042154969241780501829489000449 C.large C.high)
  have d4 : 4∣n.factorization 148481934042154969241780501829489000449 := by
    have bad := omit88_1 C
    clear * - d2 bad
    change n.factorization 148481934042154969241780501829489000449%4≠2 at bad
    omega
  exact d4

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple88
