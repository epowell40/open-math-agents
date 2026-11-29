import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 28. -/
namespace OMA.FermatPaths.Power28

theorem exclude1 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^1)≠2^1 := by
  have a17 : Absent 1766730974551267606529 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^2)≠2^2 := by
  have a41 : Absent 1766730974551267606529 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 41 := absent_component OMA.FermatPathPrimes.p41 (by decide) a41
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^3)≠2^3 := by
  have a401 : Absent 1766730974551267606529 401 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 401 := absent_component OMA.SparsePowerPrimes.p401 (by decide) a401
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^4)≠2^4 := by
  have a2657 : Absent 1766730974551267606529 2657 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 2657 := absent_component OMA.SparsePowerPrimes.p2657 (by decide) a2657
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^5)≠2^5 := by
  have a257 : Absent 1766730974551267606529 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^6)≠2^6 := by
  have a92894983553 : Absent 1766730974551267606529 92894983553 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 92894983553 := absent_component OMA.SparsePowerPrimes.p92894983553 (by decide) a92894983553
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^7)≠2^7 := by
  have a11 : Absent 1766730974551267606529 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a769 : Absent 1766730974551267606529 769 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 1766730974551267606529 769 := absent_component OMA.SparsePowerPrimes.p769 (by decide) a769
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^9)≠2^9 := by
  have a353 : Absent 1766730974551267606529 353 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1198081 : Absent 1766730974551267606529 1198081 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p353 (by decide) (by decide) a353
  have miss : Missing 1766730974551267606529 1198081 := absent_component OMA.SparsePowerPrimes.p1198081 (by decide) a1198081
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude10 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^10)≠2^10 := by
  have a101 : Absent 1766730974551267606529 101 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1009 : Absent 1766730974551267606529 1009 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p101 (by decide) (by decide) a101
  have a2017 : Absent 1766730974551267606529 2017 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1009 (by decide) (by decide) a1009
  have a4263937 : Absent 1766730974551267606529 4263937 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p2017 (by decide) (by decide) a2017
  have miss : Missing 1766730974551267606529 4263937 := absent_component OMA.SparsePowerPrimes.p4263937 (by decide) a4263937
  exact no_power_layer (j:=10) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^11)≠2^11 := by
  have a1901 : Absent 1766730974551267606529 1901 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7603 : Absent 1766730974551267606529 7603 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1901 (by decide) (by decide) a1901
  have a5763073 : Absent 1766730974551267606529 5763073 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7603 (by decide) (by decide) a7603
  have miss : Missing 1766730974551267606529 5763073 := absent_component OMA.SparsePowerPrimes.p5763073 (by decide) a5763073
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude14 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^14)≠2^14 := by
  have a163841 : Absent 1766730974551267606529 163841 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 163841 := absent_component OMA.SparsePowerPrimes.p163841 (by decide) a163841
  exact no_power_layer (j:=14) C miss (by decide +kernel)

theorem exclude15 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^15)≠2^15 := by
  have a65537 : Absent 1766730974551267606529 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=15) C miss (by decide +kernel)

theorem exclude17 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^17)≠2^17 := by
  have a9654501377 : Absent 1766730974551267606529 9654501377 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 9654501377 := absent_component OMA.SparsePowerPrimes.p9654501377 (by decide) a9654501377
  exact no_power_layer (j:=17) C miss (by decide +kernel)

theorem exclude19 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^19)≠2^19 := by
  have a13631489 : Absent 1766730974551267606529 13631489 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 13631489 := absent_component OMA.SparsePowerPrimes.p13631489 (by decide) a13631489
  exact no_power_layer (j:=19) C miss (by decide +kernel)

theorem exclude20 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^20)≠2^20 := by
  have a23068673 : Absent 1766730974551267606529 23068673 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 23068673 := absent_component OMA.SparsePowerPrimes.p23068673 (by decide) a23068673
  exact no_power_layer (j:=20) C miss (by decide +kernel)

theorem exclude24 {n : ℕ} (C : SingleCase n 1766730974551267606529) :
    (n.factorization 1766730974551267606529)%(2*2^24)≠2^24 := by
  have a94791270401 : Absent 1766730974551267606529 94791270401 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 1766730974551267606529 94791270401 := absent_component OMA.SparsePowerPrimes.p94791270401 (by decide) a94791270401
  exact no_power_layer (j:=24) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^28)=2^28) (only : Only n 1766730974551267606529) :
    256∣n.factorization 1766730974551267606529 := by
  have C := selected_case h (by decide : 28∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level28.even_repeat h level only)
  have d4 : 4∣n.factorization 1766730974551267606529 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 1766730974551267606529%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 1766730974551267606529 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 1766730974551267606529%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 1766730974551267606529 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 1766730974551267606529%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 1766730974551267606529 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 1766730974551267606529%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 1766730974551267606529 := by
    have bad := exclude5 C
    clear * - d32 bad
    change n.factorization 1766730974551267606529%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 1766730974551267606529 := by
    have bad := exclude6 C
    clear * - d64 bad
    change n.factorization 1766730974551267606529%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 1766730974551267606529 := by
    have bad := exclude7 C
    clear * - d128 bad
    change n.factorization 1766730974551267606529%256≠128 at bad
    omega
  exact d256
end OMA.FermatPaths.Power28
#print axioms OMA.FermatPaths.Power28.multiplicity
