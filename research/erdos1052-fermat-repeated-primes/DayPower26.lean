import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 26. -/
namespace OMA.FermatPaths.Power26

theorem exclude1 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^1)≠2^1 := by
  have a6234930281 : Absent 76861124116481 6234930281 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 6234930281 := absent_component OMA.SparsePowerPrimes.p6234930281 (by decide) a6234930281
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^2)≠2^2 := by
  have a17 : Absent 76861124116481 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^3)≠2^3 := by
  have a35153 : Absent 76861124116481 35153 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 35153 := absent_component OMA.SparsePowerPrimes.p35153 (by decide) a35153
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^4)≠2^4 := by
  have a449 : Absent 76861124116481 449 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 449 := absent_component OMA.SparsePowerPrimes.p449 (by decide) a449
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^6)≠2^6 := by
  have a11 : Absent 76861124116481 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a769 : Absent 76861124116481 769 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 76861124116481 769 := absent_component OMA.SparsePowerPrimes.p769 (by decide) a769
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^7)≠2^7 := by
  have a257 : Absent 76861124116481 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^8)≠2^8 := by
  have a19457 : Absent 76861124116481 19457 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 19457 := absent_component OMA.SparsePowerPrimes.p19457 (by decide) a19457
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^11)≠2^11 := by
  have a20746241 : Absent 76861124116481 20746241 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 20746241 := absent_component OMA.SparsePowerPrimes.p20746241 (by decide) a20746241
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude12 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^12)≠2^12 := by
  have a114689 : Absent 76861124116481 114689 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 114689 := absent_component OMA.SparsePowerPrimes.p114689 (by decide) a114689
  exact no_power_layer (j:=12) C miss (by decide +kernel)

theorem exclude13 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^13)≠2^13 := by
  have a163841 : Absent 76861124116481 163841 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 163841 := absent_component OMA.SparsePowerPrimes.p163841 (by decide) a163841
  exact no_power_layer (j:=13) C miss (by decide +kernel)

theorem exclude15 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^15)≠2^15 := by
  have a65537 : Absent 76861124116481 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=15) C miss (by decide +kernel)

theorem exclude16 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^16)≠2^16 := by
  have a13238273 : Absent 76861124116481 13238273 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 13238273 := absent_component OMA.SparsePowerPrimes.p13238273 (by decide) a13238273
  exact no_power_layer (j:=16) C miss (by decide +kernel)

theorem exclude17 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^17)≠2^17 := by
  have a18876203009 : Absent 76861124116481 18876203009 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 18876203009 := absent_component OMA.SparsePowerPrimes.p18876203009 (by decide) a18876203009
  exact no_power_layer (j:=17) C miss (by decide +kernel)

theorem exclude18 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^18)≠2^18 := by
  have a1367 : Absent 76861124116481 1367 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a13669 : Absent 76861124116481 13669 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1367 (by decide) (by decide) a1367
  have a27337 : Absent 76861124116481 27337 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p13669 (by decide) (by decide) a13669
  have a35151937537 : Absent 76861124116481 35151937537 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p27337 (by decide) (by decide) a27337
  have miss : Missing 76861124116481 35151937537 := absent_component OMA.SparsePowerPrimes.p35151937537 (by decide) a35151937537
  exact no_power_layer (j:=18) C miss (by decide +kernel)

theorem exclude20 {n : ℕ} (C : SingleCase n 76861124116481) :
    (n.factorization 76861124116481)%(2*2^20)≠2^20 := by
  have a274726913 : Absent 76861124116481 274726913 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 76861124116481 274726913 := absent_component OMA.SparsePowerPrimes.p274726913 (by decide) a274726913
  exact no_power_layer (j:=20) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^26)=2^26) (only : Only n 76861124116481) :
    32∣n.factorization 76861124116481 := by
  have C := selected_case h (by decide : 26∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level26.even_repeat h level only)
  have d4 : 4∣n.factorization 76861124116481 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 76861124116481%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 76861124116481 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 76861124116481%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 76861124116481 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 76861124116481%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 76861124116481 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 76861124116481%32≠16 at bad
    omega
  exact d32
end OMA.FermatPaths.Power26
#print axioms OMA.FermatPaths.Power26.multiplicity
