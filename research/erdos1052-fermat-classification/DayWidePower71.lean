import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit71_1 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 6450752615599935361908737 5 from five_missing 6450752615599935361908737) (by decide +kernel)

theorem omit71_3 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 6450752615599935361908737 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit71_4 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 6450752615599935361908737 17729 from absent_component prime17729 (by decide) (absent17729 (by decide))) (by decide +kernel)

theorem omit71_5 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 6450752615599935361908737 11777 from absent_component prime11777 (by decide) (absent11777 (by decide))) (by decide +kernel)

theorem omit71_6 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 6450752615599935361908737 203393 from absent_component prime203393 (by decide) (absent203393 (by decide))) (by decide +kernel)

theorem omit71_7 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 6450752615599935361908737 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit71_12 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^12)≠2^12 :=
  no_power_layer C (show Missing 6450752615599935361908737 40961 from absent_component prime40961 (by decide) (absent40961 (by decide))) (by decide +kernel)

theorem omit71_13 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 6450752615599935361908737 114689 from absent_component OMA.SparsePowerPrimes.p114689 (by decide) (absent114689 (by decide))) (by decide +kernel)

theorem omit71_14 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 6450752615599935361908737 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit71_17 {n : ℕ} (C : SingleCase n 6450752615599935361908737) :
    n.factorization 6450752615599935361908737%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 6450752615599935361908737 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple71 {n : ℕ} (C : SingleCase n 6450752615599935361908737) : 2^2∣n.factorization 6450752615599935361908737 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p6450752615599935361908737 C.large C.high)
  have d4 : 4∣n.factorization 6450752615599935361908737 := by
    have bad := omit71_1 C
    clear * - d2 bad
    change n.factorization 6450752615599935361908737%4≠2 at bad
    omega
  exact d4

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple71
