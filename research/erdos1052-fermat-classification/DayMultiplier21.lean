import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 21. -/
namespace OMA.FermatPaths.Multiplier21

theorem omit3 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬3∣padicValNat 2 n := by
  have a734842061 : Absent 4485296422913 734842061 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a7348420609 : Absent 4485296422913 7348420609 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p734842061 (by decide) (by decide) a734842061
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p7348420609 (by decide) a7348420609 (by decide +kernel)

theorem omit35 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬35∣padicValNat 2 n := by
  have a5578424321 : Absent 4485296422913 5578424321 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=35) C level (by decide) OMA.SparsePowerPrimes.p5578424321 (by decide) a5578424321 (by decide +kernel)

theorem omit53 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬53∣padicValNat 2 n := by
  have a1103 : Absent 4485296422913 1103 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a174726316033 : Absent 4485296422913 174726316033 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1103 (by decide) (by decide) a1103
  exact forbidden_multiplier (d:=53) C level (by decide) OMA.SparsePowerPrimes.p174726316033 (by decide) a174726316033 (by decide +kernel)

theorem omit67 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬67∣padicValNat 2 n := by
  have a2810183681 : Absent 4485296422913 2810183681 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=67) C level (by decide) OMA.SparsePowerPrimes.p2810183681 (by decide) a2810183681 (by decide +kernel)

theorem omit71 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬71∣padicValNat 2 n := by
  have a595591169 : Absent 4485296422913 595591169 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=71) C level (by decide) OMA.SparsePowerPrimes.p595591169 (by decide) a595591169 (by decide +kernel)

theorem omit83 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬83∣padicValNat 2 n := by
  have a191 : Absent 4485296422913 191 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a2088763393 : Absent 4485296422913 2088763393 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p191 (by decide) (by decide) a191
  exact forbidden_multiplier (d:=83) C level (by decide) OMA.SparsePowerPrimes.p2088763393 (by decide) a2088763393 (by decide +kernel)

theorem omit91 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬91∣padicValNat 2 n := by
  have a116031225857 : Absent 4485296422913 116031225857 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=91) C level (by decide) OMA.SparsePowerPrimes.p116031225857 (by decide) a116031225857 (by decide +kernel)

theorem omit107 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬107∣padicValNat 2 n := by
  have a14361296897 : Absent 4485296422913 14361296897 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=107) C level (by decide) OMA.SparsePowerPrimes.p14361296897 (by decide) a14361296897 (by decide +kernel)

theorem omit113 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬113∣padicValNat 2 n := by
  have a89103794177 : Absent 4485296422913 89103794177 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=113) C level (by decide) OMA.SparsePowerPrimes.p89103794177 (by decide) a89103794177 (by decide +kernel)

theorem omit119 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬119∣padicValNat 2 n := by
  have a998244353 : Absent 4485296422913 998244353 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=119) C level (by decide) OMA.SparsePowerPrimes.p998244353 (by decide) a998244353 (by decide +kernel)

theorem omit125 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬125∣padicValNat 2 n := by
  have a17 : Absent 4485296422913 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1547738377 : Absent 4485296422913 1547738377 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  have a968884224001 : Absent 4485296422913 968884224001 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1547738377 (by decide) (by decide) a1547738377
  exact forbidden_multiplier (d:=125) C level (by decide) OMA.SparsePowerPrimes.p968884224001 (by decide) a968884224001 (by decide +kernel)

theorem omit127 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬127∣padicValNat 2 n := by
  have a120384913409 : Absent 4485296422913 120384913409 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=127) C level (by decide) OMA.SparsePowerPrimes.p120384913409 (by decide) a120384913409 (by decide +kernel)

theorem omit131 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬131∣padicValNat 2 n := by
  have a4793 : Absent 4485296422913 4793 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a243957497857 : Absent 4485296422913 243957497857 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p4793 (by decide) (by decide) a4793
  exact forbidden_multiplier (d:=131) C level (by decide) OMA.SparsePowerPrimes.p243957497857 (by decide) a243957497857 (by decide +kernel)

theorem omit137 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬137∣padicValNat 2 n := by
  have a425218539521 : Absent 4485296422913 425218539521 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=137) C level (by decide) OMA.SparsePowerPrimes.p425218539521 (by decide) a425218539521 (by decide +kernel)

theorem omit151 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬151∣padicValNat 2 n := by
  have a6333399041 : Absent 4485296422913 6333399041 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=151) C level (by decide) OMA.SparsePowerPrimes.p6333399041 (by decide) a6333399041 (by decide +kernel)

theorem omit163 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬163∣padicValNat 2 n := by
  have a1311282036737 : Absent 4485296422913 1311282036737 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=163) C level (by decide) OMA.SparsePowerPrimes.p1311282036737 (by decide) a1311282036737 (by decide +kernel)

theorem omit193 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬193∣padicValNat 2 n := by
  have a3238002689 : Absent 4485296422913 3238002689 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=193) C level (by decide) OMA.SparsePowerPrimes.p3238002689 (by decide) a3238002689 (by decide +kernel)

theorem omit239 {n : ℕ} (C : SingleCase n 4485296422913)
    (level : padicValNat 2 n%(2*2^21)=2^21) : ¬239∣padicValNat 2 n := by
  have a1283121479681 : Absent 4485296422913 1283121479681 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=239) C level (by decide) OMA.SparsePowerPrimes.p1283121479681 (by decide) a1283121479681 (by decide +kernel)

end OMA.FermatPaths.Multiplier21
#print axioms OMA.FermatPaths.Multiplier21.omit3
