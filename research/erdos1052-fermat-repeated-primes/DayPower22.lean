import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 22. -/
namespace OMA.FermatPaths.Power22

theorem exclude1 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^1)≠2^1 := by
  have miss : Missing 64658705994591851009055774868504577 5 := five_missing 64658705994591851009055774868504577
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^2)≠2^2 := by
  have a521 : Absent 64658705994591851009055774868504577 521 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a9328902001 : Absent 64658705994591851009055774868504577 9328902001 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p521 (by decide) (by decide) a521
  have miss : Missing 64658705994591851009055774868504577 9328902001 := absent_component OMA.SparsePowerPrimes.p9328902001 (by decide) a9328902001
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^3)≠2^3 := by
  have a17 : Absent 64658705994591851009055774868504577 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^4)≠2^4 := by
  have a3617 : Absent 64658705994591851009055774868504577 3617 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 3617 := absent_component OMA.SparsePowerPrimes.p3617 (by decide) a3617
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^5)≠2^5 := by
  have a50680577 : Absent 64658705994591851009055774868504577 50680577 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 50680577 := absent_component OMA.SparsePowerPrimes.p50680577 (by decide) a50680577
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^6)≠2^6 := by
  have a11 : Absent 64658705994591851009055774868504577 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a13441 : Absent 64658705994591851009055774868504577 13441 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 64658705994591851009055774868504577 13441 := absent_component OMA.SparsePowerPrimes.p13441 (by decide) a13441
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^7)≠2^7 := by
  have a257 : Absent 64658705994591851009055774868504577 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^8)≠2^8 := by
  have a11 : Absent 64658705994591851009055774868504577 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1022977 : Absent 64658705994591851009055774868504577 1022977 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 64658705994591851009055774868504577 1022977 := absent_component OMA.SparsePowerPrimes.p1022977 (by decide) a1022977
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^9)≠2^9 := by
  have a263 : Absent 64658705994591851009055774868504577 263 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1051 : Absent 64658705994591851009055774868504577 1051 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p263 (by decide) (by decide) a263
  have a39937 : Absent 64658705994591851009055774868504577 39937 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1051 (by decide) (by decide) a1051
  have a79873 : Absent 64658705994591851009055774868504577 79873 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p39937 (by decide) (by decide) a39937
  have miss : Missing 64658705994591851009055774868504577 79873 := absent_component OMA.SparsePowerPrimes.p79873 (by decide) a79873
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^11)≠2^11 := by
  have a1229 : Absent 64658705994591851009055774868504577 1229 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a12289 : Absent 64658705994591851009055774868504577 12289 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1229 (by decide) (by decide) a1229
  have miss : Missing 64658705994591851009055774868504577 12289 := absent_component OMA.SparsePowerPrimes.p12289 (by decide) a12289
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude14 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^14)≠2^14 := by
  have a65537 : Absent 64658705994591851009055774868504577 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=14) C miss (by decide +kernel)

theorem exclude15 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^15)≠2^15 := by
  have a71 : Absent 64658705994591851009055774868504577 71 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a115507201 : Absent 64658705994591851009055774868504577 115507201 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p71 (by decide) (by decide) a71
  have a231014401 : Absent 64658705994591851009055774868504577 231014401 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p115507201 (by decide) (by decide) a115507201
  have miss : Missing 64658705994591851009055774868504577 231014401 := absent_component OMA.SparsePowerPrimes.p231014401 (by decide) a231014401
  exact no_power_layer (j:=15) C miss (by decide +kernel)

theorem exclude16 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^16)≠2^16 := by
  have a16384001 : Absent 64658705994591851009055774868504577 16384001 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 16384001 := absent_component OMA.SparsePowerPrimes.p16384001 (by decide) a16384001
  exact no_power_layer (j:=16) C miss (by decide +kernel)

theorem exclude17 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^17)≠2^17 := by
  have a11 : Absent 64658705994591851009055774868504577 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a147849217 : Absent 64658705994591851009055774868504577 147849217 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 64658705994591851009055774868504577 147849217 := absent_component OMA.SparsePowerPrimes.p147849217 (by decide) a147849217
  exact no_power_layer (j:=17) C miss (by decide +kernel)

theorem exclude18 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^18)≠2^18 := by
  have a985661441 : Absent 64658705994591851009055774868504577 985661441 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 985661441 := absent_component OMA.SparsePowerPrimes.p985661441 (by decide) a985661441
  exact no_power_layer (j:=18) C miss (by decide +kernel)

theorem exclude21 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^21)≠2^21 := by
  have a7855931393 : Absent 64658705994591851009055774868504577 7855931393 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 64658705994591851009055774868504577 7855931393 := absent_component OMA.SparsePowerPrimes.p7855931393 (by decide) a7855931393
  exact no_power_layer (j:=21) C miss (by decide +kernel)

theorem exclude27 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577) :
    (n.factorization 64658705994591851009055774868504577)%(2*2^27)≠2^27 := by
  have a131 : Absent 64658705994591851009055774868504577 131 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a8872750519 : Absent 64658705994591851009055774868504577 8872750519 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p131 (by decide) (by decide) a131
  have a70982004151 : Absent 64658705994591851009055774868504577 70982004151 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p8872750519 (by decide) (by decide) a8872750519
  have a993748058113 : Absent 64658705994591851009055774868504577 993748058113 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p70982004151 (by decide) (by decide) a70982004151
  have miss : Missing 64658705994591851009055774868504577 993748058113 := absent_component OMA.SparsePowerPrimes.p993748058113 (by decide) a993748058113
  exact no_power_layer (j:=27) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^22)=2^22) (only : Only n 64658705994591851009055774868504577) :
    1024∣n.factorization 64658705994591851009055774868504577 := by
  have C := selected_case h (by decide : 22∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level22.even_repeat h level only)
  have d4 : 4∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 64658705994591851009055774868504577%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 64658705994591851009055774868504577%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 64658705994591851009055774868504577%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 64658705994591851009055774868504577%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude5 C
    clear * - d32 bad
    change n.factorization 64658705994591851009055774868504577%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude6 C
    clear * - d64 bad
    change n.factorization 64658705994591851009055774868504577%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude7 C
    clear * - d128 bad
    change n.factorization 64658705994591851009055774868504577%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude8 C
    clear * - d256 bad
    change n.factorization 64658705994591851009055774868504577%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 64658705994591851009055774868504577 := by
    have bad := exclude9 C
    clear * - d512 bad
    change n.factorization 64658705994591851009055774868504577%1024≠512 at bad
    omega
  exact d1024
end OMA.FermatPaths.Power22
#print axioms OMA.FermatPaths.Power22.multiplicity
