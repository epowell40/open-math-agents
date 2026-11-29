import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 29. -/
namespace OMA.FermatPaths.Multiplier29

theorem omit3 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬3∣padicValNat 2 n := by
  have a2111 : Absent 2405286912458753 2111 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a5469640851457 : Absent 2405286912458753 5469640851457 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p2111 (by decide) (by decide) a2111
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p5469640851457 (by decide) a5469640851457 (by decide +kernel)

theorem omit5 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬5∣padicValNat 2 n := by
  have a912680550401 : Absent 2405286912458753 912680550401 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=5) C level (by decide) OMA.SparsePowerPrimes.p912680550401 (by decide) a912680550401 (by decide +kernel)

theorem omit7 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬7∣padicValNat 2 n := by
  have a75161927681 : Absent 2405286912458753 75161927681 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=7) C level (by decide) OMA.SparsePowerPrimes.p75161927681 (by decide) a75161927681 (by decide +kernel)

theorem omit11 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬11∣padicValNat 2 n := by
  have a3323 : Absent 2405286912458753 3323 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a212600881153 : Absent 2405286912458753 212600881153 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p3323 (by decide) (by decide) a3323
  exact forbidden_multiplier (d:=11) C level (by decide) OMA.SparsePowerPrimes.p212600881153 (by decide) a212600881153 (by decide +kernel)

theorem omit17 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬17∣padicValNat 2 n := by
  have a17273131331 : Absent 2405286912458753 17273131331 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a30227979829249 : Absent 2405286912458753 30227979829249 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p17273131331 (by decide) (by decide) a17273131331
  exact forbidden_multiplier (d:=17) C level (by decide) OMA.SparsePowerPrimes.p30227979829249 (by decide) a30227979829249 (by decide +kernel)

theorem omit29 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬29∣padicValNat 2 n := by
  have a23 : Absent 2405286912458753 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a3736621547521 : Absent 2405286912458753 3736621547521 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  exact forbidden_multiplier (d:=29) C level (by decide) OMA.SparsePowerPrimes.p3736621547521 (by decide) a3736621547521 (by decide +kernel)

theorem omit41 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬41∣padicValNat 2 n := by
  have a61104499720193 : Absent 2405286912458753 61104499720193 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=41) C level (by decide) OMA.SparsePowerPrimes.p61104499720193 (by decide) a61104499720193 (by decide +kernel)

theorem omit61 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬61∣padicValNat 2 n := by
  have a23 : Absent 2405286912458753 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a3143916060673 : Absent 2405286912458753 3143916060673 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  exact forbidden_multiplier (d:=61) C level (by decide) OMA.SparsePowerPrimes.p3143916060673 (by decide) a3143916060673 (by decide +kernel)

theorem omit73 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬73∣padicValNat 2 n := by
  have a313532612609 : Absent 2405286912458753 313532612609 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=73) C level (by decide) OMA.SparsePowerPrimes.p313532612609 (by decide) a313532612609 (by decide +kernel)

theorem omit83 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬83∣padicValNat 2 n := by
  have a1247687999489 : Absent 2405286912458753 1247687999489 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=83) C level (by decide) OMA.SparsePowerPrimes.p1247687999489 (by decide) a1247687999489 (by decide +kernel)

theorem omit101 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬101∣padicValNat 2 n := by
  have a5422396211201 : Absent 2405286912458753 5422396211201 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=101) C level (by decide) OMA.SparsePowerPrimes.p5422396211201 (by decide) a5422396211201 (by decide +kernel)

theorem omit109 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬109∣padicValNat 2 n := by
  have a1170378588161 : Absent 2405286912458753 1170378588161 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=109) C level (by decide) OMA.SparsePowerPrimes.p1170378588161 (by decide) a1170378588161 (by decide +kernel)

theorem omit113 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬113∣padicValNat 2 n := by
  have a970662608897 : Absent 2405286912458753 970662608897 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=113) C level (by decide) OMA.SparsePowerPrimes.p970662608897 (by decide) a970662608897 (by decide +kernel)

theorem omit157 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬157∣padicValNat 2 n := by
  have a275792734978049 : Absent 2405286912458753 275792734978049 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=157) C level (by decide) OMA.SparsePowerPrimes.p275792734978049 (by decide) a275792734978049 (by decide +kernel)

theorem omit173 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬173∣padicValNat 2 n := by
  have a521 : Absent 2405286912458753 521 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a79355593 : Absent 2405286912458753 79355593 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p521 (by decide) (by decide) a521
  have a16718160199681 : Absent 2405286912458753 16718160199681 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p79355593 (by decide) (by decide) a79355593
  exact forbidden_multiplier (d:=173) C level (by decide) OMA.SparsePowerPrimes.p16718160199681 (by decide) a16718160199681 (by decide +kernel)

theorem omit191 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬191∣padicValNat 2 n := by
  have a23 : Absent 2405286912458753 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a61525406515201 : Absent 2405286912458753 61525406515201 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  exact forbidden_multiplier (d:=191) C level (by decide) OMA.SparsePowerPrimes.p61525406515201 (by decide) a61525406515201 (by decide +kernel)

theorem omit239 {n : ℕ} (C : SingleCase n 2405286912458753)
    (level : padicValNat 2 n%(2*2^29)=2^29) : ¬239∣padicValNat 2 n := by
  have a513248591873 : Absent 2405286912458753 513248591873 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=239) C level (by decide) OMA.SparsePowerPrimes.p513248591873 (by decide) a513248591873 (by decide +kernel)

end OMA.FermatPaths.Multiplier29
#print axioms OMA.FermatPaths.Multiplier29.omit3
