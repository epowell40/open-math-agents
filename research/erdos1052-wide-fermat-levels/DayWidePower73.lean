import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit73_2 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 188894659314785808547841 225353 from absent_component prime225353 (by decide) (absent225353 (by decide))) (by decide +kernel)

theorem omit73_3 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 188894659314785808547841 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit73_6 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 188894659314785808547841 4481 from absent_component prime4481 (by decide) (absent4481 (by decide))) (by decide +kernel)

theorem omit73_7 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 188894659314785808547841 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit73_9 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 188894659314785808547841 592897 from absent_component prime592897 (by decide) (absent592897 (by decide))) (by decide +kernel)

theorem omit73_10 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^10)≠2^10 :=
  no_power_layer C (show Missing 188894659314785808547841 1073153 from absent_component prime1073153 (by decide) (absent1073153 (by decide))) (by decide +kernel)

theorem omit73_11 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^11)≠2^11 :=
  no_power_layer C (show Missing 188894659314785808547841 184321 from absent_component prime184321 (by decide) (absent184321 (by decide))) (by decide +kernel)

theorem omit73_15 {n : ℕ} (C : SingleCase n 188894659314785808547841) :
    n.factorization 188894659314785808547841%(2*2^15)≠2^15 :=
  no_power_layer C (show Missing 188894659314785808547841 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem multiple73 {n : ℕ} (C : SingleCase n 188894659314785808547841) : 2^1∣n.factorization 188894659314785808547841 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p188894659314785808547841 C.large C.high)
  exact d2

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple73
