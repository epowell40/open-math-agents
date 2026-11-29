import DayWidePowerBase

namespace OMA.FermatPaths.WidePowers

theorem omit117_1 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^1)≠2^1 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 5 from five_missing 9304595970494411110326649421962412033) (by decide +kernel)

theorem omit117_2 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^2)≠2^2 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 17 from absent_component OMA.FermatPathPrimes.p17 (by decide) (absent17 (by decide))) (by decide +kernel)

theorem omit117_3 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^3)≠2^3 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 233297 from absent_component prime233297 (by decide) (absent233297 (by decide))) (by decide +kernel)

theorem omit117_5 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^5)≠2^5 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 80897 from absent_component prime80897 (by decide) (absent80897 (by decide))) (by decide +kernel)

theorem omit117_6 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^6)≠2^6 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 59393 from absent_component OMA.SparsePowerPrimes.p59393 (by decide) (absent59393 (by decide))) (by decide +kernel)

theorem omit117_7 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^7)≠2^7 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 257 from absent_component OMA.FermatPathPrimes.p257 (by decide) (absent257 (by decide))) (by decide +kernel)

theorem omit117_8 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^8)≠2^8 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 2864129 from absent_component prime2864129 (by decide) (absent2864129 (by decide))) (by decide +kernel)

theorem omit117_13 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^13)≠2^13 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 65537 from absent_component OMA.SparsePowerPrimes.p65537 (by decide) (absent65537 (by decide))) (by decide +kernel)

theorem omit117_14 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) :
    n.factorization 9304595970494411110326649421962412033%(2*2^14)≠2^14 :=
  no_power_layer C (show Missing 9304595970494411110326649421962412033 163841 from absent_component OMA.SparsePowerPrimes.p163841 (by decide) (absent163841 (by decide))) (by decide +kernel)

theorem multiple117 {n : ℕ} (C : SingleCase n 9304595970494411110326649421962412033) : 2^4∣n.factorization 9304595970494411110326649421962412033 := by
  have d2 := even_iff_two_dvd.mp (sparse_even_multiplicity C.perfect C.only OMA.WidePathPrimes.p9304595970494411110326649421962412033 C.large C.high)
  have d4 : 4∣n.factorization 9304595970494411110326649421962412033 := by
    have bad := omit117_1 C
    clear * - d2 bad
    change n.factorization 9304595970494411110326649421962412033%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 9304595970494411110326649421962412033 := by
    have bad := omit117_2 C
    clear * - d4 bad
    change n.factorization 9304595970494411110326649421962412033%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 9304595970494411110326649421962412033 := by
    have bad := omit117_3 C
    clear * - d8 bad
    change n.factorization 9304595970494411110326649421962412033%16≠8 at bad
    omega
  exact d16

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.multiple117
