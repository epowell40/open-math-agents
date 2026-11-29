import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 28. -/
namespace OMA.FermatPaths.Multiplier28

theorem omit3 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬3∣padicValNat 2 n := by
  have a29 : Absent 1766730974551267606529 29 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a77309411329 : Absent 1766730974551267606529 77309411329 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p29 (by decide) (by decide) a29
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p77309411329 (by decide) a77309411329 (by decide +kernel)

theorem omit13 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬13∣padicValNat 2 n := by
  have a71 : Absent 1766730974551267606529 71 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a83751862273 : Absent 1766730974551267606529 83751862273 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p71 (by decide) (by decide) a71
  exact forbidden_multiplier (d:=13) C level (by decide) OMA.SparsePowerPrimes.p83751862273 (by decide) a83751862273 (by decide +kernel)

theorem omit37 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬37∣padicValNat 2 n := by
  have a19824495296513 : Absent 1766730974551267606529 19824495296513 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=37) C level (by decide) OMA.SparsePowerPrimes.p19824495296513 (by decide) a19824495296513 (by decide +kernel)

theorem omit53 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬53∣padicValNat 2 n := by
  have a625991483393 : Absent 1766730974551267606529 625991483393 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=53) C level (by decide) OMA.SparsePowerPrimes.p625991483393 (by decide) a625991483393 (by decide +kernel)

theorem omit73 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬73∣padicValNat 2 n := by
  have a78383153153 : Absent 1766730974551267606529 78383153153 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=73) C level (by decide) OMA.SparsePowerPrimes.p78383153153 (by decide) a78383153153 (by decide +kernel)

theorem omit85 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬85∣padicValNat 2 n := by
  have a91268055041 : Absent 1766730974551267606529 91268055041 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=85) C level (by decide) OMA.SparsePowerPrimes.p91268055041 (by decide) a91268055041 (by decide +kernel)

theorem omit95 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬95∣padicValNat 2 n := by
  have a53 : Absent 1766730974551267606529 53 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a32743756922881 : Absent 1766730974551267606529 32743756922881 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p53 (by decide) (by decide) a53
  exact forbidden_multiplier (d:=95) C level (by decide) OMA.SparsePowerPrimes.p32743756922881 (by decide) a32743756922881 (by decide +kernel)

theorem omit103 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬103∣padicValNat 2 n := by
  have a110595407873 : Absent 1766730974551267606529 110595407873 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=103) C level (by decide) OMA.SparsePowerPrimes.p110595407873 (by decide) a110595407873 (by decide +kernel)

theorem omit107 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬107∣padicValNat 2 n := by
  have a23 : Absent 1766730974551267606529 23 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a13442173894657 : Absent 1766730974551267606529 13442173894657 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p23 (by decide) (by decide) a23
  exact forbidden_multiplier (d:=107) C level (by decide) OMA.SparsePowerPrimes.p13442173894657 (by decide) a13442173894657 (by decide +kernel)

theorem omit113 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬113∣padicValNat 2 n := by
  have a1698659565569 : Absent 1766730974551267606529 1698659565569 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=113) C level (by decide) OMA.SparsePowerPrimes.p1698659565569 (by decide) a1698659565569 (by decide +kernel)

theorem omit115 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬115∣padicValNat 2 n := by
  have a59 : Absent 1766730974551267606529 59 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a4815732080641 : Absent 1766730974551267606529 4815732080641 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p59 (by decide) (by decide) a59
  exact forbidden_multiplier (d:=115) C level (by decide) OMA.SparsePowerPrimes.p4815732080641 (by decide) a4815732080641 (by decide +kernel)

theorem omit125 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬125∣padicValNat 2 n := by
  have a419 : Absent 1766730974551267606529 419 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1207959552001 : Absent 1766730974551267606529 1207959552001 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p419 (by decide) (by decide) a419
  exact forbidden_multiplier (d:=125) C level (by decide) OMA.SparsePowerPrimes.p1207959552001 (by decide) a1207959552001 (by decide +kernel)

theorem omit161 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬161∣padicValNat 2 n := by
  have a6569152479233 : Absent 1766730974551267606529 6569152479233 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=161) C level (by decide) OMA.SparsePowerPrimes.p6569152479233 (by decide) a6569152479233 (by decide +kernel)

theorem omit175 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬175∣padicValNat 2 n := by
  have a751619276801 : Absent 1766730974551267606529 751619276801 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=175) C level (by decide) OMA.SparsePowerPrimes.p751619276801 (by decide) a751619276801 (by decide +kernel)

theorem omit199 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬199∣padicValNat 2 n := by
  have a179 : Absent 1766730974551267606529 179 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a273076168163329 : Absent 1766730974551267606529 273076168163329 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p179 (by decide) (by decide) a179
  exact forbidden_multiplier (d:=199) C level (by decide) OMA.SparsePowerPrimes.p273076168163329 (by decide) a273076168163329 (by decide +kernel)

theorem omit211 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬211∣padicValNat 2 n := by
  have a151794881658881 : Absent 1766730974551267606529 151794881658881 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=211) C level (by decide) OMA.SparsePowerPrimes.p151794881658881 (by decide) a151794881658881 (by decide +kernel)

theorem omit233 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬233∣padicValNat 2 n := by
  have a47 : Absent 1766730974551267606529 47 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a4503273209857 : Absent 1766730974551267606529 4503273209857 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p47 (by decide) (by decide) a47
  exact forbidden_multiplier (d:=233) C level (by decide) OMA.SparsePowerPrimes.p4503273209857 (by decide) a4503273209857 (by decide +kernel)

theorem omit235 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬235∣padicValNat 2 n := by
  have a1009317314561 : Absent 1766730974551267606529 1009317314561 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=235) C level (by decide) OMA.SparsePowerPrimes.p1009317314561 (by decide) a1009317314561 (by decide +kernel)

theorem omit245 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬245∣padicValNat 2 n := by
  have a11 : Absent 1766730974551267606529 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a9470402887681 : Absent 1766730974551267606529 9470402887681 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  exact forbidden_multiplier (d:=245) C level (by decide) OMA.SparsePowerPrimes.p9470402887681 (by decide) a9470402887681 (by decide +kernel)

theorem omit251 {n : ℕ} (C : SingleCase n 1766730974551267606529)
    (level : padicValNat 2 n%(2*2^28)=2^28) : ¬251∣padicValNat 2 n := by
  have a71 : Absent 1766730974551267606529 71 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a42851962454017 : Absent 1766730974551267606529 42851962454017 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p71 (by decide) (by decide) a71
  exact forbidden_multiplier (d:=251) C level (by decide) OMA.SparsePowerPrimes.p42851962454017 (by decide) a42851962454017 (by decide +kernel)

end OMA.FermatPaths.Multiplier28
#print axioms OMA.FermatPaths.Multiplier28.omit3
