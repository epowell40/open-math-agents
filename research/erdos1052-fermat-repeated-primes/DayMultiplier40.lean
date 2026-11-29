import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 40. -/
namespace OMA.FermatPaths.Multiplier40

theorem omit3 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬3∣padicValNat 2 n := by
  have a41 : Absent 326895348124320718380574179329 41 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a5317238231924737 : Absent 326895348124320718380574179329 5317238231924737 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p41 (by decide) (by decide) a41
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p5317238231924737 (by decide) a5317238231924737 (by decide +kernel)

theorem omit11 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬11∣padicValNat 2 n := by
  have a96757023244289 : Absent 326895348124320718380574179329 96757023244289 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=11) C level (by decide) OMA.SparsePowerPrimes.p96757023244289 (by decide) a96757023244289 (by decide +kernel)

theorem omit31 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬31∣padicValNat 2 n := by
  have a11 : Absent 326895348124320718380574179329 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a409018325532673 : Absent 326895348124320718380574179329 409018325532673 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  exact forbidden_multiplier (d:=31) C level (by decide) OMA.SparsePowerPrimes.p409018325532673 (by decide) a409018325532673 (by decide +kernel)

theorem omit35 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬35∣padicValNat 2 n := by
  have a29 : Absent 326895348124320718380574179329 29 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a6003333487656961 : Absent 326895348124320718380574179329 6003333487656961 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p29 (by decide) (by decide) a29
  exact forbidden_multiplier (d:=35) C level (by decide) OMA.SparsePowerPrimes.p6003333487656961 (by decide) a6003333487656961 (by decide +kernel)

theorem omit53 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬53∣padicValNat 2 n := by
  have a7583 : Absent 326895348124320718380574179329 7583 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a30069443996418049 : Absent 326895348124320718380574179329 30069443996418049 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p7583 (by decide) (by decide) a7583
  exact forbidden_multiplier (d:=53) C level (by decide) OMA.SparsePowerPrimes.p30069443996418049 (by decide) a30069443996418049 (by decide +kernel)

theorem omit59 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬59∣padicValNat 2 n := by
  have a12974237207756801 : Absent 326895348124320718380574179329 12974237207756801 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=59) C level (by decide) OMA.SparsePowerPrimes.p12974237207756801 (by decide) a12974237207756801 (by decide +kernel)

theorem omit61 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬61∣padicValNat 2 n := by
  have a53 : Absent 326895348124320718380574179329 53 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a2414527534596097 : Absent 326895348124320718380574179329 2414527534596097 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p53 (by decide) (by decide) a53
  exact forbidden_multiplier (d:=61) C level (by decide) OMA.SparsePowerPrimes.p2414527534596097 (by decide) a2414527534596097 (by decide +kernel)

theorem omit73 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬73∣padicValNat 2 n := by
  have a61964077294944257 : Absent 326895348124320718380574179329 61964077294944257 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=73) C level (by decide) OMA.SparsePowerPrimes.p61964077294944257 (by decide) a61964077294944257 (by decide +kernel)

theorem omit91 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬91∣padicValNat 2 n := by
  have a5202889022636033 : Absent 326895348124320718380574179329 5202889022636033 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=91) C level (by decide) OMA.SparsePowerPrimes.p5202889022636033 (by decide) a5202889022636033 (by decide +kernel)

theorem omit95 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬95∣padicValNat 2 n := by
  have a1026152211970785281 : Absent 326895348124320718380574179329 1026152211970785281 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=95) C level (by decide) OMA.SparsePowerPrimes.p1026152211970785281 (by decide) a1026152211970785281 (by decide +kernel)

theorem omit101 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬101∣padicValNat 2 n := by
  have a3553621580972033 : Absent 326895348124320718380574179329 3553621580972033 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=101) C level (by decide) OMA.SparsePowerPrimes.p3553621580972033 (by decide) a3553621580972033 (by decide +kernel)

theorem omit109 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬109∣padicValNat 2 n := by
  have a641 : Absent 326895348124320718380574179329 641 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a389741687674503169 : Absent 326895348124320718380574179329 389741687674503169 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p641 (by decide) (by decide) a641
  exact forbidden_multiplier (d:=109) C level (by decide) OMA.SparsePowerPrimes.p389741687674503169 (by decide) a389741687674503169 (by decide +kernel)

theorem omit115 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬115∣padicValNat 2 n := by
  have a505775348776961 : Absent 326895348124320718380574179329 505775348776961 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=115) C level (by decide) OMA.SparsePowerPrimes.p505775348776961 (by decide) a505775348776961 (by decide +kernel)

theorem omit119 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬119∣padicValNat 2 n := by
  have a11 : Absent 326895348124320718380574179329 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a43867 : Absent 326895348124320718380574179329 43867 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have a6280410417856513 : Absent 326895348124320718380574179329 6280410417856513 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p43867 (by decide) (by decide) a43867
  exact forbidden_multiplier (d:=119) C level (by decide) OMA.SparsePowerPrimes.p6280410417856513 (by decide) a6280410417856513 (by decide +kernel)

theorem omit133 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬133∣padicValNat 2 n := by
  have a17 : Absent 326895348124320718380574179329 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1754820557930497 : Absent 326895348124320718380574179329 1754820557930497 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  exact forbidden_multiplier (d:=133) C level (by decide) OMA.SparsePowerPrimes.p1754820557930497 (by decide) a1754820557930497 (by decide +kernel)

theorem omit151 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬151∣padicValNat 2 n := by
  have a231772653088669697 : Absent 326895348124320718380574179329 231772653088669697 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=151) C level (by decide) OMA.SparsePowerPrimes.p231772653088669697 (by decide) a231772653088669697 (by decide +kernel)

theorem omit169 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬169∣padicValNat 2 n := by
  have a400313 : Absent 326895348124320718380574179329 400313 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a102571240731967489 : Absent 326895348124320718380574179329 102571240731967489 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p400313 (by decide) (by decide) a400313
  exact forbidden_multiplier (d:=169) C level (by decide) OMA.SparsePowerPrimes.p102571240731967489 (by decide) a102571240731967489 (by decide +kernel)

theorem omit191 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬191∣padicValNat 2 n := by
  have a69722231340531713 : Absent 326895348124320718380574179329 69722231340531713 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=191) C level (by decide) OMA.SparsePowerPrimes.p69722231340531713 (by decide) a69722231340531713 (by decide +kernel)

theorem omit221 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬221∣padicValNat 2 n := by
  have a51514318784561153 : Absent 326895348124320718380574179329 51514318784561153 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=221) C level (by decide) OMA.SparsePowerPrimes.p51514318784561153 (by decide) a51514318784561153 (by decide +kernel)

theorem omit241 {n : ℕ} (C : SingleCase n 326895348124320718380574179329)
    (level : padicValNat 2 n%(2*2^40)=2^40) : ¬241∣padicValNat 2 n := by
  have a3727672139 : Absent 326895348124320718380574179329 3727672139 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a664575614153392129 : Absent 326895348124320718380574179329 664575614153392129 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p3727672139 (by decide) (by decide) a3727672139
  exact forbidden_multiplier (d:=241) C level (by decide) OMA.SparsePowerPrimes.p664575614153392129 (by decide) a664575614153392129 (by decide +kernel)

end OMA.FermatPaths.Multiplier40
#print axioms OMA.FermatPaths.Multiplier40.omit3
