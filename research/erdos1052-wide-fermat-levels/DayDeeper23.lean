import DayPower23
import DayDeepPowerPrimes

namespace OMA.FermatPaths.Power23

theorem exclude7 {n : ℕ} (C : SingleCase n 167772161) :
    (n.factorization 167772161)%(2*2^7)≠2^7 := by
  have a17 : Absent 167772161 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a : Absent 167772161 1598335132922881 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  have miss : Missing 167772161 1598335132922881 := absent_component OMA.DeepPowerPrimes.p1598335132922881 (by decide) a
  exact no_power_layer (j:=7) C miss (by decide +kernel)

theorem multiple2048 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (only : Only n 167772161) :
    2048∣n.factorization 167772161 := by
  have C := selected_case h (by decide : 23∈listed) level only
  have d128 := multiplicity h level only
  have d256 : 256∣n.factorization 167772161 := by
    have bad := exclude7 C
    clear * - d128 bad
    change n.factorization 167772161%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 167772161 := by
    have bad := exclude8 C
    clear * - d256 bad
    change n.factorization 167772161%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 167772161 := by
    have bad := exclude9 C
    clear * - d512 bad
    change n.factorization 167772161%1024≠512 at bad
    omega
  have d2048 : 2048∣n.factorization 167772161 := by
    have bad := exclude10 C
    clear * - d1024 bad
    change n.factorization 167772161%2048≠1024 at bad
    omega
  exact d2048
end OMA.FermatPaths.Power23
#print axioms OMA.FermatPaths.Power23.multiple2048
