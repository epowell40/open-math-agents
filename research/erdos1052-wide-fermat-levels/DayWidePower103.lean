import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit103_2 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 2089 from absent_component prime2089 (by decide) (absent2089 (by decide))) (by decide +kernel)

theorem omit103_3 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit103_4 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 4289 from absent_component prime4289 (by decide) (absent4289 (by decide))) (by decide +kernel)

theorem omit103_6 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 769 from absent_component OMA.SparsePowerPrimes.p769 (by decide) (absent769 (by decide))) (by decide +kernel)

theorem omit103_7 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit103_13 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit103_14 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) :
    n.factorization 308096120572890968848095925369777111595921440769%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 308096120572890968848095925369777111595921440769 2424833 from absent_component prime2424833 (by decide) (absent2424833 (by decide))) (by decide +kernel)

theorem multiple103 {n : ℕ} (C : SingleCase n 308096120572890968848095925369777111595921440769) : 2^1∣n.factorization 308096120572890968848095925369777111595921440769 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p308096120572890968848095925369777111595921440769 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple103
