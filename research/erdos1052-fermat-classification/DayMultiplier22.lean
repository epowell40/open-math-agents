import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 22. -/
namespace OMA.FermatPaths.Multiplier22

theorem omit3 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬3∣padicValNat 2 n := by
  have a1187 : Absent 64658705994591851009055774868504577 1187 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a448203325441 : Absent 64658705994591851009055774868504577 448203325441 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p1187 (by decide) (by decide) a1187
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p448203325441 (by decide) a448203325441 (by decide +kernel)

theorem omit7 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬7∣padicValNat 2 n := by
  have a59 : Absent 64658705994591851009055774868504577 59 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a27304919041 : Absent 64658705994591851009055774868504577 27304919041 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p59 (by decide) (by decide) a59
  have a54609838081 : Absent 64658705994591851009055774868504577 54609838081 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p27304919041 (by decide) (by decide) a27304919041
  exact forbidden_multiplier (d:=7) C level (by decide) OMA.SparsePowerPrimes.p54609838081 (by decide) a54609838081 (by decide +kernel)

theorem omit19 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬19∣padicValNat 2 n := by
  have a15619588097 : Absent 64658705994591851009055774868504577 15619588097 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=19) C level (by decide) OMA.SparsePowerPrimes.p15619588097 (by decide) a15619588097 (by decide +kernel)

theorem omit41 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬41∣padicValNat 2 n := by
  have a137573171201 : Absent 64658705994591851009055774868504577 137573171201 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=41) C level (by decide) OMA.SparsePowerPrimes.p137573171201 (by decide) a137573171201 (by decide +kernel)

theorem omit43 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬43∣padicValNat 2 n := by
  have a17 : Absent 64658705994591851009055774868504577 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a904661041153 : Absent 64658705994591851009055774868504577 904661041153 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  exact forbidden_multiplier (d:=43) C level (by decide) OMA.SparsePowerPrimes.p904661041153 (by decide) a904661041153 (by decide +kernel)

theorem omit47 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬47∣padicValNat 2 n := by
  have a3942645761 : Absent 64658705994591851009055774868504577 3942645761 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=47) C level (by decide) OMA.SparsePowerPrimes.p3942645761 (by decide) a3942645761 (by decide +kernel)

theorem omit55 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬55∣padicValNat 2 n := by
  have a41 : Absent 64658705994591851009055774868504577 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a70590136321 : Absent 64658705994591851009055774868504577 70590136321 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p41 (by decide) (by decide) a41
  have a141180272641 : Absent 64658705994591851009055774868504577 141180272641 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p70590136321 (by decide) (by decide) a70590136321
  exact forbidden_multiplier (d:=55) C level (by decide) OMA.SparsePowerPrimes.p141180272641 (by decide) a141180272641 (by decide +kernel)

theorem omit73 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬73∣padicValNat 2 n := by
  have a1224736769 : Absent 64658705994591851009055774868504577 1224736769 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=73) C level (by decide) OMA.SparsePowerPrimes.p1224736769 (by decide) a1224736769 (by decide +kernel)

theorem omit85 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬85∣padicValNat 2 n := by
  have a27095203841 : Absent 64658705994591851009055774868504577 27095203841 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=85) C level (by decide) OMA.SparsePowerPrimes.p27095203841 (by decide) a27095203841 (by decide +kernel)

theorem omit97 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬97∣padicValNat 2 n := by
  have a777892397057 : Absent 64658705994591851009055774868504577 777892397057 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=97) C level (by decide) OMA.SparsePowerPrimes.p777892397057 (by decide) a777892397057 (by decide +kernel)

theorem omit101 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬101∣padicValNat 2 n := by
  have a18639486977 : Absent 64658705994591851009055774868504577 18639486977 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=101) C level (by decide) OMA.SparsePowerPrimes.p18639486977 (by decide) a18639486977 (by decide +kernel)

theorem omit109 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬109∣padicValNat 2 n := by
  have a62176362497 : Absent 64658705994591851009055774868504577 62176362497 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=109) C level (by decide) OMA.SparsePowerPrimes.p62176362497 (by decide) a62176362497 (by decide +kernel)

theorem omit121 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬121∣padicValNat 2 n := by
  have a123832631297 : Absent 64658705994591851009055774868504577 123832631297 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=121) C level (by decide) OMA.SparsePowerPrimes.p123832631297 (by decide) a123832631297 (by decide +kernel)

theorem omit131 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬131∣padicValNat 2 n := by
  have a4395630593 : Absent 64658705994591851009055774868504577 4395630593 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=131) C level (by decide) OMA.SparsePowerPrimes.p4395630593 (by decide) a4395630593 (by decide +kernel)

theorem omit149 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬149∣padicValNat 2 n := by
  have a34997272577 : Absent 64658705994591851009055774868504577 34997272577 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=149) C level (by decide) OMA.SparsePowerPrimes.p34997272577 (by decide) a34997272577 (by decide +kernel)

theorem omit151 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬151∣padicValNat 2 n := by
  have a2533359617 : Absent 64658705994591851009055774868504577 2533359617 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=151) C level (by decide) OMA.SparsePowerPrimes.p2533359617 (by decide) a2533359617 (by decide +kernel)

theorem omit157 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬157∣padicValNat 2 n := by
  have a2634022913 : Absent 64658705994591851009055774868504577 2634022913 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=157) C level (by decide) OMA.SparsePowerPrimes.p2634022913 (by decide) a2634022913 (by decide +kernel)

theorem omit167 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬167∣padicValNat 2 n := by
  have a71 : Absent 64658705994591851009055774868504577 71 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a4522097246209 : Absent 64658705994591851009055774868504577 4522097246209 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p71 (by decide) (by decide) a71
  exact forbidden_multiplier (d:=167) C level (by decide) OMA.SparsePowerPrimes.p4522097246209 (by decide) a4522097246209 (by decide +kernel)

theorem omit179 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬179∣padicValNat 2 n := by
  have a2909 : Absent 64658705994591851009055774868504577 2909 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a9009364993 : Absent 64658705994591851009055774868504577 9009364993 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p2909 (by decide) (by decide) a2909
  exact forbidden_multiplier (d:=179) C level (by decide) OMA.SparsePowerPrimes.p9009364993 (by decide) a9009364993 (by decide +kernel)

theorem omit187 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬187∣padicValNat 2 n := by
  have a40785412097 : Absent 64658705994591851009055774868504577 40785412097 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=187) C level (by decide) OMA.SparsePowerPrimes.p40785412097 (by decide) a40785412097 (by decide +kernel)

theorem omit191 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬191∣padicValNat 2 n := by
  have a467849445377 : Absent 64658705994591851009055774868504577 467849445377 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=191) C level (by decide) OMA.SparsePowerPrimes.p467849445377 (by decide) a467849445377 (by decide +kernel)

theorem omit199 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬199∣padicValNat 2 n := by
  have a133546639361 : Absent 64658705994591851009055774868504577 133546639361 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=199) C level (by decide) OMA.SparsePowerPrimes.p133546639361 (by decide) a133546639361 (by decide +kernel)

theorem omit211 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬211∣padicValNat 2 n := by
  have a827 : Absent 64658705994591851009055774868504577 827 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a53099888641 : Absent 64658705994591851009055774868504577 53099888641 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p827 (by decide) (by decide) a827
  exact forbidden_multiplier (d:=211) C level (by decide) OMA.SparsePowerPrimes.p53099888641 (by decide) a53099888641 (by decide +kernel)

theorem omit221 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬221∣padicValNat 2 n := by
  have a652566593537 : Absent 64658705994591851009055774868504577 652566593537 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=221) C level (by decide) OMA.SparsePowerPrimes.p652566593537 (by decide) a652566593537 (by decide +kernel)

theorem omit227 {n : ℕ} (C : SingleCase n 64658705994591851009055774868504577)
    (level : padicValNat 2 n%(2*2^22)=2^22) : ¬227∣padicValNat 2 n := by
  have a1637 : Absent 64658705994591851009055774868504577 1637 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a148528693249 : Absent 64658705994591851009055774868504577 148528693249 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p1637 (by decide) (by decide) a1637
  exact forbidden_multiplier (d:=227) C level (by decide) OMA.SparsePowerPrimes.p148528693249 (by decide) a148528693249 (by decide +kernel)

end OMA.FermatPaths.Multiplier22
#print axioms OMA.FermatPaths.Multiplier22.omit3
