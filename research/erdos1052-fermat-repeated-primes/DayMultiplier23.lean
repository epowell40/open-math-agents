import DaySparseMultiplier
import DaySparsePowerPrimes

/-! Odd divisors excluded from the count of twos at level 23. -/
namespace OMA.FermatPaths.Multiplier23

theorem omit3 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬3∣padicValNat 2 n := by
  have a17 : Absent 167772161 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a1107296257 : Absent 167772161 1107296257 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  exact forbidden_multiplier (d:=3) C level (by decide) OMA.SparsePowerPrimes.p1107296257 (by decide) a1107296257 (by decide +kernel)

theorem omit7 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬7∣padicValNat 2 n := by
  have a469762049 : Absent 167772161 469762049 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=7) C level (by decide) OMA.SparsePowerPrimes.p469762049 (by decide) a469762049 (by decide +kernel)

theorem omit17 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬17∣padicValNat 2 n := by
  have a6581831 : Absent 167772161 6581831 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a65818309 : Absent 167772161 65818309 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p6581831 (by decide) (by decide) a6581831
  have a1711276033 : Absent 167772161 1711276033 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p65818309 (by decide) (by decide) a65818309
  exact forbidden_multiplier (d:=17) C level (by decide) OMA.SparsePowerPrimes.p1711276033 (by decide) a1711276033 (by decide +kernel)

theorem omit23 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬23∣padicValNat 2 n := by
  have a7717519361 : Absent 167772161 7717519361 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=23) C level (by decide) OMA.SparsePowerPrimes.p7717519361 (by decide) a7717519361 (by decide +kernel)

theorem omit37 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬37∣padicValNat 2 n := by
  have a2483027969 : Absent 167772161 2483027969 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=37) C level (by decide) OMA.SparsePowerPrimes.p2483027969 (by decide) a2483027969 (by decide +kernel)

theorem omit41 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬41∣padicValNat 2 n := by
  have a419 : Absent 167772161 419 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a11731 : Absent 167772161 11731 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p419 (by decide) (by decide) a419
  have a59147701 : Absent 167772161 59147701 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p11731 (by decide) (by decide) a11731
  have a9345336757 : Absent 167772161 9345336757 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p59147701 (by decide) (by decide) a59147701
  have a2934435741697 : Absent 167772161 2934435741697 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p9345336757 (by decide) (by decide) a9345336757
  exact forbidden_multiplier (d:=41) C level (by decide) OMA.SparsePowerPrimes.p2934435741697 (by decide) a2934435741697 (by decide +kernel)

theorem omit53 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬53∣padicValNat 2 n := by
  have a29 : Absent 167772161 29 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a170724950017 : Absent 167772161 170724950017 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p29 (by decide) (by decide) a29
  exact forbidden_multiplier (d:=53) C level (by decide) OMA.SparsePowerPrimes.p170724950017 (by decide) a170724950017 (by decide +kernel)

theorem omit59 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬59∣padicValNat 2 n := by
  have a7918845953 : Absent 167772161 7918845953 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=59) C level (by decide) OMA.SparsePowerPrimes.p7918845953 (by decide) a7918845953 (by decide +kernel)

theorem omit79 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬79∣padicValNat 2 n := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a3355912962049 : Absent 167772161 3355912962049 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  exact forbidden_multiplier (d:=79) C level (by decide) OMA.SparsePowerPrimes.p3355912962049 (by decide) a3355912962049 (by decide +kernel)

theorem omit83 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬83∣padicValNat 2 n := by
  have a10007 : Absent 167772161 10007 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a2473095856129 : Absent 167772161 2473095856129 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p10007 (by decide) (by decide) a10007
  exact forbidden_multiplier (d:=83) C level (by decide) OMA.SparsePowerPrimes.p2473095856129 (by decide) a2473095856129 (by decide +kernel)

theorem omit89 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬89∣padicValNat 2 n := by
  have a253839278081 : Absent 167772161 253839278081 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=89) C level (by decide) OMA.SparsePowerPrimes.p253839278081 (by decide) a253839278081 (by decide +kernel)

theorem omit97 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬97∣padicValNat 2 n := by
  have a1022000889857 : Absent 167772161 1022000889857 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=97) C level (by decide) OMA.SparsePowerPrimes.p1022000889857 (by decide) a1022000889857 (by decide +kernel)

theorem omit121 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬121∣padicValNat 2 n := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a43 : Absent 167772161 43 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  have a4896464044033 : Absent 167772161 4896464044033 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p43 (by decide) (by decide) a43
  exact forbidden_multiplier (d:=121) C level (by decide) OMA.SparsePowerPrimes.p4896464044033 (by decide) a4896464044033 (by decide +kernel)

theorem omit125 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬125∣padicValNat 2 n := by
  have a4194304001 : Absent 167772161 4194304001 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=125) C level (by decide) OMA.SparsePowerPrimes.p4194304001 (by decide) a4194304001 (by decide +kernel)

theorem omit127 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬127∣padicValNat 2 n := by
  have a683 : Absent 167772161 683 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a17642249257 : Absent 167772161 17642249257 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p683 (by decide) (by decide) a683
  have a882112462849 : Absent 167772161 882112462849 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p17642249257 (by decide) (by decide) a17642249257
  exact forbidden_multiplier (d:=127) C level (by decide) OMA.SparsePowerPrimes.p882112462849 (by decide) a882112462849 (by decide +kernel)

theorem omit149 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬149∣padicValNat 2 n := by
  have a19998441473 : Absent 167772161 19998441473 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=149) C level (by decide) OMA.SparsePowerPrimes.p19998441473 (by decide) a19998441473 (by decide +kernel)

theorem omit151 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬151∣padicValNat 2 n := by
  have a17 : Absent 167772161 17 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a67 : Absent 167772161 67 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p17 (by decide) (by decide) a17
  have a5624058347521 : Absent 167772161 5624058347521 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p67 (by decide) (by decide) a67
  exact forbidden_multiplier (d:=151) C level (by decide) OMA.SparsePowerPrimes.p5624058347521 (by decide) a5624058347521 (by decide +kernel)

theorem omit167 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬167∣padicValNat 2 n := by
  have a39225131009 : Absent 167772161 39225131009 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=167) C level (by decide) OMA.SparsePowerPrimes.p39225131009 (by decide) a39225131009 (by decide +kernel)

theorem omit169 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬169∣padicValNat 2 n := by
  have a683 : Absent 167772161 683 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a6829 : Absent 167772161 6829 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p683 (by decide) (by decide) a683
  have a986701627393 : Absent 167772161 986701627393 := absent_parent (by decide) (by decide) OMA.SparsePowerPrimes.p6829 (by decide) (by decide) a6829
  exact forbidden_multiplier (d:=169) C level (by decide) OMA.SparsePowerPrimes.p986701627393 (by decide) a986701627393 (by decide +kernel)

theorem omit181 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬181∣padicValNat 2 n := by
  have a212567326721 : Absent 167772161 212567326721 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=181) C level (by decide) OMA.SparsePowerPrimes.p212567326721 (by decide) a212567326721 (by decide +kernel)

theorem omit193 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬193∣padicValNat 2 n := by
  have a11 : Absent 167772161 11 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  have a524556435457 : Absent 167772161 524556435457 := absent_parent (by decide) (by decide) OMA.FermatPathPrimes.p11 (by decide) (by decide) a11
  exact forbidden_multiplier (d:=193) C level (by decide) OMA.SparsePowerPrimes.p524556435457 (by decide) a524556435457 (by decide +kernel)

theorem omit199 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬199∣padicValNat 2 n := by
  have a7244905185281 : Absent 167772161 7244905185281 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=199) C level (by decide) OMA.SparsePowerPrimes.p7244905185281 (by decide) a7244905185281 (by decide +kernel)

theorem omit233 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬233∣padicValNat 2 n := by
  have a7818182657 : Absent 167772161 7818182657 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=233) C level (by decide) OMA.SparsePowerPrimes.p7818182657 (by decide) a7818182657 (by decide +kernel)

theorem omit247 {n : ℕ} (C : SingleCase n 167772161)
    (level : padicValNat 2 n%(2*2^23)=2^23) : ¬247∣padicValNat 2 n := by
  have a16575889409 : Absent 167772161 16575889409 := absent_terminal (by decide) (by decide) (by decide) (by decide)
  exact forbidden_multiplier (d:=247) C level (by decide) OMA.SparsePowerPrimes.p16575889409 (by decide) a16575889409 (by decide +kernel)

end OMA.FermatPaths.Multiplier23
#print axioms OMA.FermatPaths.Multiplier23.omit3
