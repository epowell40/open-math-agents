import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit65_1 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 29 from absent_component OMA.FermatPathPrimes.p29 (by decide) (absent29 (by decide))) (by decide +kernel)

theorem omit65_2 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 89 from absent_component OMA.FermatPathPrimes.p89 (by decide) (absent89 (by decide))) (by decide +kernel)

theorem omit65_5 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 35201 from absent_component prime35201 (by decide) (absent35201 (by decide))) (by decide +kernel)

theorem omit65_6 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 769 from absent_component OMA.SparsePowerPrimes.p769 (by decide) (absent769 (by decide))) (by decide +kernel)

theorem omit65_7 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit65_8 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 87041 from absent_component prime87041 (by decide) (absent87041 (by decide))) (by decide +kernel)

theorem omit65_10 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit65_14 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 557057 from absent_component prime557057 (by decide) (absent557057 (by decide))) (by decide +kernel)

theorem omit65_17 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) :
    n.factorization 357393347081793620781479724788482049%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 357393347081793620781479724788482049 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple65 {n : ℕ} (C : SingleCase n 357393347081793620781479724788482049) : 2^3∣n.factorization 357393347081793620781479724788482049 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p357393347081793620781479724788482049 C.large C.high)
  have d4 : 4∣n.factorization 357393347081793620781479724788482049 := by
    have bad := omit65_1 C
    clear * - d2 bad
    change n.factorization 357393347081793620781479724788482049%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 357393347081793620781479724788482049 := by
    have bad := omit65_2 C
    clear * - d4 bad
    change n.factorization 357393347081793620781479724788482049%8≠4 at bad
    omega
  exact d8

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple65
