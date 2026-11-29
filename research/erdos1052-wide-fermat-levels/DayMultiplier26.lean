import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 26. -/
namespace OMA.FermatPaths.Multiplier26

theorem omit3 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬3∣padicValNat 2 n := by
  have a113 : Absent 76861124116481 113 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a29796335617 : Absent 76861124116481 29796335617 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p113 (by decide) (by decide) a113
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p29796335617 (by decide) a29796335617 (by decide +kernel)

theorem omit25 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬25∣padicValNat 2 n := by
  have a71 : Absent 76861124116481 71 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a140928614401 : Absent 76861124116481 140928614401 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p71 (by decide) (by decide) a71
  exact forbidden_multiplier (d:=25) C level (by decide) OMA.SparsePowerPrimes.p140928614401 (by decide) a140928614401 (by decide +kernel)

theorem omit29 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬29∣padicValNat 2 n := by
  have a2864743186433 : Absent 76861124116481 2864743186433 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=29) C level (by decide) OMA.SparsePowerPrimes.p2864743186433 (by decide) a2864743186433 (by decide +kernel)

theorem omit41 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬41∣padicValNat 2 n := by
  have a5469909286913 : Absent 76861124116481 5469909286913 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=41) C level (by decide) OMA.SparsePowerPrimes.p5469909286913 (by decide) a5469909286913 (by decide +kernel)

theorem omit47 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬47∣padicValNat 2 n := by
  have a13499619082241 : Absent 76861124116481 13499619082241 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=47) C level (by decide) OMA.SparsePowerPrimes.p13499619082241 (by decide) a13499619082241 (by decide +kernel)

theorem omit49 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬49∣padicValNat 2 n := by
  have a52613349377 : Absent 76861124116481 52613349377 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=49) C level (by decide) OMA.SparsePowerPrimes.p52613349377 (by decide) a52613349377 (by decide +kernel)

theorem omit137 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬137∣padicValNat 2 n := by
  have a70020851826689 : Absent 76861124116481 70020851826689 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=137) C level (by decide) OMA.SparsePowerPrimes.p70020851826689 (by decide) a70020851826689 (by decide +kernel)

theorem omit139 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬139∣padicValNat 2 n := by
  have a59 : Absent 76861124116481 59 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a111937585153 : Absent 76861124116481 111937585153 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p59 (by decide) (by decide) a59
  exact forbidden_multiplier (d:=139) C level (by decide) OMA.SparsePowerPrimes.p111937585153 (by decide) a111937585153 (by decide +kernel)

theorem omit149 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬149∣padicValNat 2 n := by
  have a1159909605377 : Absent 76861124116481 1159909605377 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=149) C level (by decide) OMA.SparsePowerPrimes.p1159909605377 (by decide) a1159909605377 (by decide +kernel)

theorem omit155 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬155∣padicValNat 2 n := by
  have a1830729809921 : Absent 76861124116481 1830729809921 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=155) C level (by decide) OMA.SparsePowerPrimes.p1830729809921 (by decide) a1830729809921 (by decide +kernel)

theorem omit161 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬161∣padicValNat 2 n := by
  have a3623 : Absent 76861124116481 3623 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a33580470239233 : Absent 76861124116481 33580470239233 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p3623 (by decide) (by decide) a3623
  exact forbidden_multiplier (d:=161) C level (by decide) OMA.SparsePowerPrimes.p33580470239233 (by decide) a33580470239233 (by decide +kernel)

theorem omit181 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬181∣padicValNat 2 n := by
  have a17 : Absent 76861124116481 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a2186406789121 : Absent 76861124116481 2186406789121 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  exact forbidden_multiplier (d:=181) C level (by decide) OMA.SparsePowerPrimes.p2186406789121 (by decide) a2186406789121 (by decide +kernel)

theorem omit185 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬185∣padicValNat 2 n := by
  have a68034966323201 : Absent 76861124116481 68034966323201 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=185) C level (by decide) OMA.SparsePowerPrimes.p68034966323201 (by decide) a68034966323201 (by decide +kernel)

theorem omit193 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬193∣padicValNat 2 n := by
  have a51808043009 : Absent 76861124116481 51808043009 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=193) C level (by decide) OMA.SparsePowerPrimes.p51808043009 (by decide) a51808043009 (by decide +kernel)

theorem omit197 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬197∣padicValNat 2 n := by
  have a17239461855233 : Absent 76861124116481 17239461855233 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=197) C level (by decide) OMA.SparsePowerPrimes.p17239461855233 (by decide) a17239461855233 (by decide +kernel)

theorem omit209 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬209∣padicValNat 2 n := by
  have a1290369236993 : Absent 76861124116481 1290369236993 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=209) C level (by decide) OMA.SparsePowerPrimes.p1290369236993 (by decide) a1290369236993 (by decide +kernel)

theorem omit211 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬211∣padicValNat 2 n := by
  have a56639881217 : Absent 76861124116481 56639881217 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=211) C level (by decide) OMA.SparsePowerPrimes.p56639881217 (by decide) a56639881217 (by decide +kernel)

theorem omit229 {n : ℕ} (C : SingleCase n 76861124116481)
    (level : padicValNat 2 n%(2*2^26)=2^26) : ¬229∣padicValNat 2 n := by
  have a44689940021249 : Absent 76861124116481 44689940021249 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=229) C level (by decide) OMA.SparsePowerPrimes.p44689940021249 (by decide) a44689940021249 (by decide +kernel)

end OMA.FermatPaths.Multiplier26
#print axioms OMA.FermatPaths.Multiplier26.omit3
