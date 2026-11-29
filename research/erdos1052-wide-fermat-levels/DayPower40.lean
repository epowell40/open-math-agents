import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 40. -/
namespace OMA.FermatPaths.Power40

theorem exclude1 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^1)≠2^1 := by
  have a246507482956373 : Absent 326895348124320718380574179329 246507482956373 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 246507482956373 := absent_component OMA.SparsePowerPrimes.p246507482956373 (by decide) a246507482956373
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^2)≠2^2 := by
  have a137 : Absent 326895348124320718380574179329 137 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 137 := absent_component OMA.FermatPathPrimes.p137 (by decide) a137
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^3)≠2^3 := by
  have a17 : Absent 326895348124320718380574179329 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^5)≠2^5 := by
  have a710273 : Absent 326895348124320718380574179329 710273 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 710273 := absent_component OMA.SparsePowerPrimes.p710273 (by decide) a710273
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^6)≠2^6 := by
  have a264005633 : Absent 326895348124320718380574179329 264005633 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 264005633 := absent_component OMA.SparsePowerPrimes.p264005633 (by decide) a264005633
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^7)≠2^7 := by
  have a257 : Absent 326895348124320718380574179329 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^8)≠2^8 := by
  have a11 : Absent 326895348124320718380574179329 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a431617 : Absent 326895348124320718380574179329 431617 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 326895348124320718380574179329 431617 := absent_component OMA.SparsePowerPrimes.p431617 (by decide) a431617
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^9)≠2^9 := by
  have a1893377 : Absent 326895348124320718380574179329 1893377 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 1893377 := absent_component OMA.SparsePowerPrimes.p1893377 (by decide) a1893377
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^11)≠2^11 := by
  have a41 : Absent 326895348124320718380574179329 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a86017 : Absent 326895348124320718380574179329 86017 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p41 (by decide) (by decide) a41
  have miss : Missing 326895348124320718380574179329 86017 := absent_component OMA.SparsePowerPrimes.p86017 (by decide) a86017
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude12 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^12)≠2^12 := by
  have a778241 : Absent 326895348124320718380574179329 778241 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 778241 := absent_component OMA.SparsePowerPrimes.p778241 (by decide) a778241
  exact no_power_layer (j:=12) C miss (by decide +kernel)

theorem exclude14 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^14)≠2^14 := by
  have a65537 : Absent 326895348124320718380574179329 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=14) C miss (by decide +kernel)

theorem exclude17 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^17)≠2^17 := by
  have a11 : Absent 326895348124320718380574179329 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a597688321 : Absent 326895348124320718380574179329 597688321 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 326895348124320718380574179329 597688321 := absent_component OMA.SparsePowerPrimes.p597688321 (by decide) a597688321
  exact no_power_layer (j:=17) C miss (by decide +kernel)

theorem exclude20 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^20)≠2^20 := by
  have a60257468417 : Absent 326895348124320718380574179329 60257468417 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 60257468417 := absent_component OMA.SparsePowerPrimes.p60257468417 (by decide) a60257468417
  exact no_power_layer (j:=20) C miss (by decide +kernel)

theorem exclude27 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^27)≠2^27 := by
  have a220117073921 : Absent 326895348124320718380574179329 220117073921 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 326895348124320718380574179329 220117073921 := absent_component OMA.SparsePowerPrimes.p220117073921 (by decide) a220117073921
  exact no_power_layer (j:=27) C miss (by decide +kernel)

theorem exclude29 {n : ℕ} (C : SingleCase n 326895348124320718380574179329) :
    (n.factorization 326895348124320718380574179329)%(2*2^29)≠2^29 := by
  have a29633 : Absent 326895348124320718380574179329 29633 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a20387503 : Absent 326895348124320718380574179329 20387503 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p29633 (by decide) (by decide) a29633
  have a3221225473 : Absent 326895348124320718380574179329 3221225473 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p20387503 (by decide) (by decide) a20387503
  have miss : Missing 326895348124320718380574179329 3221225473 := absent_component OMA.SparsePowerPrimes.p3221225473 (by decide) a3221225473
  exact no_power_layer (j:=29) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^40)=2^40) (only : Only n 326895348124320718380574179329) :
    16∣n.factorization 326895348124320718380574179329 := by
  have C := selected_case h (by decide : 40∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level40.even_repeat h level only)
  have d4 : 4∣n.factorization 326895348124320718380574179329 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 326895348124320718380574179329%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 326895348124320718380574179329 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 326895348124320718380574179329%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 326895348124320718380574179329 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 326895348124320718380574179329%16≠8 at bad
    omega
  exact d16
end OMA.FermatPaths.Power40
#print axioms OMA.FermatPaths.Power40.multiplicity
