import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 29. -/
namespace OMA.FermatPaths.Power29

theorem exclude1 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^1)≠2^1 := by
  have miss : Missing 2405286912458753 5 := five_missing 2405286912458753
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^2)≠2^2 := by
  have a36497409535529 : Absent 2405286912458753 36497409535529 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 36497409535529 := absent_component OMA.SparsePowerPrimes.p36497409535529 (by decide) a36497409535529
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^3)≠2^3 := by
  have a17 : Absent 2405286912458753 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^4)≠2^4 := by
  have a41 : Absent 2405286912458753 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7297 : Absent 2405286912458753 7297 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p41 (by decide) (by decide) a41
  have a14593 : Absent 2405286912458753 14593 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7297 (by decide) (by decide) a7297
  have miss : Missing 2405286912458753 14593 := absent_component OMA.SparsePowerPrimes.p14593 (by decide) a14593
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^5)≠2^5 := by
  have a53 : Absent 2405286912458753 53 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a33601 : Absent 2405286912458753 33601 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p53 (by decide) (by decide) a53
  have miss : Missing 2405286912458753 33601 := absent_component OMA.SparsePowerPrimes.p33601 (by decide) a33601
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^6)≠2^6 := by
  have a1409 : Absent 2405286912458753 1409 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 1409 := absent_component OMA.SparsePowerPrimes.p1409 (by decide) a1409
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^7)≠2^7 := by
  have a257 : Absent 2405286912458753 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^8)≠2^8 := by
  have a326657 : Absent 2405286912458753 326657 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 326657 := absent_component OMA.SparsePowerPrimes.p326657 (by decide) a326657
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^9)≠2^9 := by
  have a23 : Absent 2405286912458753 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7681 : Absent 2405286912458753 7681 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  have a15361 : Absent 2405286912458753 15361 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7681 (by decide) (by decide) a7681
  have miss : Missing 2405286912458753 15361 := absent_component OMA.SparsePowerPrimes.p15361 (by decide) a15361
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^11)≠2^11 := by
  have a65537 : Absent 2405286912458753 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude12 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^12)≠2^12 := by
  have a11 : Absent 2405286912458753 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a5246977 : Absent 2405286912458753 5246977 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have a10493953 : Absent 2405286912458753 10493953 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p5246977 (by decide) (by decide) a5246977
  have miss : Missing 2405286912458753 10493953 := absent_component OMA.SparsePowerPrimes.p10493953 (by decide) a10493953
  exact no_power_layer (j:=12) C miss (by decide +kernel)

theorem exclude21 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^21)≠2^21 := by
  have a11 : Absent 2405286912458753 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1012924417 : Absent 2405286912458753 1012924417 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have a2025848833 : Absent 2405286912458753 2025848833 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1012924417 (by decide) (by decide) a1012924417
  have miss : Missing 2405286912458753 2025848833 := absent_component OMA.SparsePowerPrimes.p2025848833 (by decide) a2025848833
  exact no_power_layer (j:=21) C miss (by decide +kernel)

theorem exclude24 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^24)≠2^24 := by
  have a179 : Absent 2405286912458753 179 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a32472031 : Absent 2405286912458753 32472031 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p179 (by decide) (by decide) a179
  have a2013265921 : Absent 2405286912458753 2013265921 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p32472031 (by decide) (by decide) a32472031
  have miss : Missing 2405286912458753 2013265921 := absent_component OMA.SparsePowerPrimes.p2013265921 (by decide) a2013265921
  exact no_power_layer (j:=24) C miss (by decide +kernel)

theorem exclude29 {n : ℕ} (C : SingleCase n 2405286912458753) :
    (n.factorization 2405286912458753)%(2*2^29)≠2^29 := by
  have a175019917313 : Absent 2405286912458753 175019917313 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 2405286912458753 175019917313 := absent_component OMA.SparsePowerPrimes.p175019917313 (by decide) a175019917313
  exact no_power_layer (j:=29) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^29)=2^29) (only : Only n 2405286912458753) :
    1024∣n.factorization 2405286912458753 := by
  have C := selected_case h (by decide : 29∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level29.even_repeat h level only)
  have d4 : 4∣n.factorization 2405286912458753 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 2405286912458753%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 2405286912458753 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 2405286912458753%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 2405286912458753 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 2405286912458753%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 2405286912458753 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 2405286912458753%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 2405286912458753 := by
    have bad := exclude5 C
    clear * - d32 bad
    change n.factorization 2405286912458753%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 2405286912458753 := by
    have bad := exclude6 C
    clear * - d64 bad
    change n.factorization 2405286912458753%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 2405286912458753 := by
    have bad := exclude7 C
    clear * - d128 bad
    change n.factorization 2405286912458753%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 2405286912458753 := by
    have bad := exclude8 C
    clear * - d256 bad
    change n.factorization 2405286912458753%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 2405286912458753 := by
    have bad := exclude9 C
    clear * - d512 bad
    change n.factorization 2405286912458753%1024≠512 at bad
    omega
  exact d1024
end OMA.FermatPaths.Power29
#print axioms OMA.FermatPaths.Power29.multiplicity
