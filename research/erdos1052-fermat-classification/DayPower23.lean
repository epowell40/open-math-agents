import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 23. -/
namespace OMA.FermatPaths.Power23

theorem exclude1 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^1)≠2^1 := by
  have a911 : Absent 167772161 911 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7036874501652481 : Absent 167772161 7036874501652481 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p911 (by decide) (by decide) a911
  have a14073749003304961 : Absent 167772161 14073749003304961 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7036874501652481 (by decide) (by decide) a7036874501652481
  have miss : Missing 167772161 14073749003304961 := absent_component OMA.SparsePowerPrimes.p14073749003304961 (by decide) a14073749003304961
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^2)≠2^2 := by
  have a41 : Absent 167772161 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 41 := absent_component OMA.FermatPathPrimes.p41 (by decide) a41
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^3)≠2^3 := by
  have a17 : Absent 167772161 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^4)≠2^4 := by
  have a1601 : Absent 167772161 1601 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 1601 := absent_component OMA.FermatPathPrimes.p1601 (by decide) a1601
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^5)≠2^5 := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a8985217 : Absent 167772161 8985217 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 167772161 8985217 := absent_component OMA.SparsePowerPrimes.p8985217 (by decide) a8985217
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^6)≠2^6 := by
  have a257 : Absent 167772161 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^8)≠2^8 := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a26113 : Absent 167772161 26113 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 167772161 26113 := absent_component OMA.SparsePowerPrimes.p26113 (by decide) a26113
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^9)≠2^9 := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7209157 : Absent 167772161 7209157 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have a187438081 : Absent 167772161 187438081 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7209157 (by decide) (by decide) a7209157
  have miss : Missing 167772161 187438081 := absent_component OMA.SparsePowerPrimes.p187438081 (by decide) a187438081
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude10 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^10)≠2^10 := by
  have a59393 : Absent 167772161 59393 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 59393 := absent_component OMA.SparsePowerPrimes.p59393 (by decide) a59393
  exact no_power_layer (j:=10) C miss (by decide +kernel)

theorem exclude12 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^12)≠2^12 := by
  have a39839 : Absent 167772161 39839 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7569409 : Absent 167772161 7569409 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p39839 (by decide) (by decide) a39839
  have miss : Missing 167772161 7569409 := absent_component OMA.SparsePowerPrimes.p7569409 (by decide) a7569409
  exact no_power_layer (j:=12) C miss (by decide +kernel)

theorem exclude13 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^13)≠2^13 := by
  have a46809089 : Absent 167772161 46809089 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 46809089 := absent_component OMA.SparsePowerPrimes.p46809089 (by decide) a46809089
  exact no_power_layer (j:=13) C miss (by decide +kernel)

theorem exclude15 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^15)≠2^15 := by
  have a65537 : Absent 167772161 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=15) C miss (by decide +kernel)

theorem exclude20 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^20)≠2^20 := by
  have a41 : Absent 167772161 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a163 : Absent 167772161 163 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p41 (by decide) (by decide) a41
  have a399507457 : Absent 167772161 399507457 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p163 (by decide) (by decide) a163
  have a799014913 : Absent 167772161 799014913 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p399507457 (by decide) (by decide) a399507457
  have miss : Missing 167772161 799014913 := absent_component OMA.SparsePowerPrimes.p799014913 (by decide) a799014913
  exact no_power_layer (j:=20) C miss (by decide +kernel)

theorem exclude21 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^21)≠2^21 := by
  have a23 : Absent 167772161 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a377487361 : Absent 167772161 377487361 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  have a754974721 : Absent 167772161 754974721 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p377487361 (by decide) (by decide) a377487361
  have miss : Missing 167772161 754974721 := absent_component OMA.SparsePowerPrimes.p754974721 (by decide) a754974721
  exact no_power_layer (j:=21) C miss (by decide +kernel)

theorem exclude23 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^23)≠2^23 := by
  have a96502546433 : Absent 167772161 96502546433 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 96502546433 := absent_component OMA.SparsePowerPrimes.p96502546433 (by decide) a96502546433
  exact no_power_layer (j:=23) C miss (by decide +kernel)

theorem exclude28 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^28)≠2^28 := by
  have a78383153153 : Absent 167772161 78383153153 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 167772161 78383153153 := absent_component OMA.SparsePowerPrimes.p78383153153 (by decide) a78383153153
  exact no_power_layer (j:=28) C miss (by decide +kernel)

theorem exclude29 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^29)≠2^29 := by
  have a29633 : Absent 167772161 29633 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a20387503 : Absent 167772161 20387503 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p29633 (by decide) (by decide) a29633
  have a3221225473 : Absent 167772161 3221225473 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p20387503 (by decide) (by decide) a20387503
  have miss : Missing 167772161 3221225473 := absent_component OMA.SparsePowerPrimes.p3221225473 (by decide) a3221225473
  exact no_power_layer (j:=29) C miss (by decide +kernel)

theorem exclude32 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^32)≠2^32 := by
  have a29 : Absent 167772161 29 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a77309411329 : Absent 167772161 77309411329 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p29 (by decide) (by decide) a29
  have miss : Missing 167772161 77309411329 := absent_component OMA.SparsePowerPrimes.p77309411329 (by decide) a77309411329
  exact no_power_layer (j:=32) C miss (by decide +kernel)

theorem exclude35 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^35)≠2^35 := by
  have a25049627 : Absent 167772161 25049627 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a206158430209 : Absent 167772161 206158430209 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p25049627 (by decide) (by decide) a25049627
  have miss : Missing 167772161 206158430209 := absent_component OMA.SparsePowerPrimes.p206158430209 (by decide) a206158430209
  exact no_power_layer (j:=35) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (only : Only n 167772161) :
    128∣n.factorization 167772161 := by
  have C := selected_case h (by decide : 23∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level23.even_repeat h level only)
  have d4 : 4∣n.factorization 167772161 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 167772161%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 167772161 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 167772161%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 167772161 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 167772161%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 167772161 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 167772161%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 167772161 := by
    have bad := exclude5 C
    clear * - d32 bad
    change n.factorization 167772161%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 167772161 := by
    have bad := exclude6 C
    clear * - d64 bad
    change n.factorization 167772161%128≠64 at bad
    omega
  exact d128
end OMA.FermatPaths.Power23
#print axioms OMA.FermatPaths.Power23.multiplicity
