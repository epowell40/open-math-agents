import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit144_1 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 5 from five_missing 3032901347000164747248857685080177164813336577) (by decide +kernel)

theorem omit144_2 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 20593 from absent_component prime20593 (by decide) (absent20593 (by decide))) (by decide +kernel)

theorem omit144_3 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 2417 from absent_component OMA.SevenMultPrimes.p2417 (by decide) (absent2417 (by decide))) (by decide +kernel)

theorem omit144_4 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^4)≠2^4 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit144_9 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^9)≠2^9 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 12289 from absent_component OMA.SparsePowerPrimes.p12289 (by decide) (absent12289 (by decide))) (by decide +kernel)

theorem omit144_13 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 114689 from absent_component OMA.SparsePowerPrimes.p114689 (by decide) (absent114689 (by decide))) (by decide +kernel)

theorem omit144_14 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit144_17 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) :
    n.factorization 3032901347000164747248857685080177164813336577%(2*2^17)≠2^17 :=
  no_power_layer C (show Missing 3032901347000164747248857685080177164813336577 786433 from absent_component prime786433 (by decide) (absent786433 (by decide))) (by decide +kernel)

theorem multiple144 {n : ℕ} (C : SingleCase n 3032901347000164747248857685080177164813336577) : 2^5∣n.factorization 3032901347000164747248857685080177164813336577 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p3032901347000164747248857685080177164813336577 C.large C.high)
  have d4 : 4∣n.factorization 3032901347000164747248857685080177164813336577 := by
    have bad := omit144_1 C
    clear * - d2 bad
    change n.factorization 3032901347000164747248857685080177164813336577%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 3032901347000164747248857685080177164813336577 := by
    have bad := omit144_2 C
    clear * - d4 bad
    change n.factorization 3032901347000164747248857685080177164813336577%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 3032901347000164747248857685080177164813336577 := by
    have bad := omit144_3 C
    clear * - d8 bad
    change n.factorization 3032901347000164747248857685080177164813336577%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 3032901347000164747248857685080177164813336577 := by
    have bad := omit144_4 C
    clear * - d16 bad
    change n.factorization 3032901347000164747248857685080177164813336577%32≠16 at bad
    omega
  exact d32

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple144
