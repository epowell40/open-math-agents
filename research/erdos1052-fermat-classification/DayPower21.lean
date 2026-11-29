import DaySparsePowers
import DaySparsePowerPrimes

/-! Forbidden multiplicities of the lone repeated odd prime at level 21. -/
namespace OMA.FermatPaths.Power21

theorem exclude1 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^1)≠2^1 := by
  have miss : Missing 4485296422913 5 := five_missing 4485296422913
  exact no_power_layer (j:=1) C miss (by decide +kernel)

theorem exclude2 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^2)≠2^2 := by
  have a977 : Absent 4485296422913 977 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 977 := absent_component OMA.SparsePowerPrimes.p977 (by decide) a977
  exact no_power_layer (j:=2) C miss (by decide +kernel)

theorem exclude3 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^3)≠2^3 := by
  have a17 : Absent 4485296422913 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 17 := absent_component OMA.FermatPathPrimes.p17 (by decide) a17
  exact no_power_layer (j:=3) C miss (by decide +kernel)

theorem exclude4 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^4)≠2^4 := by
  have a1217 : Absent 4485296422913 1217 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 1217 := absent_component OMA.SparsePowerPrimes.p1217 (by decide) a1217
  exact no_power_layer (j:=4) C miss (by decide +kernel)

theorem exclude5 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^5)≠2^5 := by
  have a11 : Absent 4485296422913 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a769 : Absent 4485296422913 769 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 4485296422913 769 := absent_component OMA.SparsePowerPrimes.p769 (by decide) a769
  exact no_power_layer (j:=5) C miss (by decide +kernel)

theorem exclude6 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^6)≠2^6 := by
  have a124673 : Absent 4485296422913 124673 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 124673 := absent_component OMA.SparsePowerPrimes.p124673 (by decide) a124673
  exact no_power_layer (j:=6) C miss (by decide +kernel)

theorem exclude7 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^7)≠2^7 := by
  have a257 : Absent 4485296422913 257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 257 := absent_component OMA.FermatPathPrimes.p257 (by decide) a257
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem exclude8 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^8)≠2^8 := by
  have a610817 : Absent 4485296422913 610817 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 610817 := absent_component OMA.SparsePowerPrimes.p610817 (by decide) a610817
  exact no_power_layer (j:=8) C miss (by decide +kernel)

theorem exclude9 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^9)≠2^9 := by
  have a173 : Absent 4485296422913 173 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a101377 : Absent 4485296422913 101377 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p173 (by decide) (by decide) a173
  have miss : Missing 4485296422913 101377 := absent_component OMA.SparsePowerPrimes.p101377 (by decide) a101377
  exact no_power_layer (j:=9) C miss (by decide +kernel)

theorem exclude11 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^11)≠2^11 := by
  have a1857671 : Absent 4485296422913 1857671 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a81050185729 : Absent 4485296422913 81050185729 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1857671 (by decide) (by decide) a1857671
  have miss : Missing 4485296422913 81050185729 := absent_component OMA.SparsePowerPrimes.p81050185729 (by decide) a81050185729
  exact no_power_layer (j:=11) C miss (by decide +kernel)

theorem exclude14 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^14)≠2^14 := by
  have a163841 : Absent 4485296422913 163841 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 163841 := absent_component OMA.SparsePowerPrimes.p163841 (by decide) a163841
  exact no_power_layer (j:=14) C miss (by decide +kernel)

theorem exclude15 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^15)≠2^15 := by
  have a65537 : Absent 4485296422913 65537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 65537 := absent_component OMA.SparsePowerPrimes.p65537 (by decide) a65537
  exact no_power_layer (j:=15) C miss (by decide +kernel)

theorem exclude18 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^18)≠2^18 := by
  have a10300162049 : Absent 4485296422913 10300162049 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 10300162049 := absent_component OMA.SparsePowerPrimes.p10300162049 (by decide) a10300162049
  exact no_power_layer (j:=18) C miss (by decide +kernel)

theorem exclude20 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^20)≠2^20 := by
  have a11 : Absent 4485296422913 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a943718401 : Absent 4485296422913 943718401 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have miss : Missing 4485296422913 943718401 := absent_component OMA.SparsePowerPrimes.p943718401 (by decide) a943718401
  exact no_power_layer (j:=20) C miss (by decide +kernel)

theorem exclude24 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^24)≠2^24 := by
  have a167772161 : Absent 4485296422913 167772161 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have miss : Missing 4485296422913 167772161 := absent_component OMA.FermatPathPrimes.p167772161 (by decide) a167772161
  exact no_power_layer (j:=24) C miss (by decide +kernel)

theorem exclude26 {n : ℕ} (C : SingleCase n 4485296422913) :
    (n.factorization 4485296422913)%(2*2^26)≠2^26 := by
  have a23 : Absent 4485296422913 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a550829555713 : Absent 4485296422913 550829555713 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  have miss : Missing 4485296422913 550829555713 := absent_component OMA.SparsePowerPrimes.p550829555713 (by decide) a550829555713
  exact no_power_layer (j:=26) C miss (by decide +kernel)

theorem multiplicity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (only : Only n 4485296422913) :
    1024∣n.factorization 4485296422913 := by
  have C := selected_case h (by decide : 21∈listed) level only
  have d2 := even_iff_two_dvd.mp (Level21.even_repeat h level only)
  have d4 : 4∣n.factorization 4485296422913 := by
    have bad := exclude1 C
    clear * - d2 bad
    change n.factorization 4485296422913%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 4485296422913 := by
    have bad := exclude2 C
    clear * - d4 bad
    change n.factorization 4485296422913%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 4485296422913 := by
    have bad := exclude3 C
    clear * - d8 bad
    change n.factorization 4485296422913%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 4485296422913 := by
    have bad := exclude4 C
    clear * - d16 bad
    change n.factorization 4485296422913%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 4485296422913 := by
    have bad := exclude5 C
    clear * - d32 bad
    change n.factorization 4485296422913%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 4485296422913 := by
    have bad := exclude6 C
    clear * - d64 bad
    change n.factorization 4485296422913%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 4485296422913 := by
    have bad := exclude7 C
    clear * - d128 bad
    change n.factorization 4485296422913%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 4485296422913 := by
    have bad := exclude8 C
    clear * - d256 bad
    change n.factorization 4485296422913%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 4485296422913 := by
    have bad := exclude9 C
    clear * - d512 bad
    change n.factorization 4485296422913%1024≠512 at bad
    omega
  exact d1024
end OMA.FermatPaths.Power21
#print axioms OMA.FermatPaths.Power21.multiplicity
