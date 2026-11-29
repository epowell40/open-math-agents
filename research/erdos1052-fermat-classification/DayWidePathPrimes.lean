import DayDeepPowerPrimes
import DaySevenMultPrimes

/-! Primality certificates for additional Fermat-factor chains. -/
namespace OMA.WidePathPrimes
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
/-- Modular binary powering; the second natural number supplies a recursion bound. -/
private def squarePower {p : ℕ} (a : ZMod p) : ℕ → ℕ → ZMod p
  | _,0 => 1
  | e,f+1 =>
    if e=0 then 1 else
      let t := squarePower a (e/2) f
      if e%2=1 then t*t*a else t*t

private theorem squarePower_eq {p e f : ℕ} (a : ZMod p) (h : e<2^f) :
    squarePower a e f=a^e := by
  induction f generalizing e with
  | zero =>
    have eq : e=0 := by simpa using h
    simp [eq,squarePower]
  | succ f ih =>
    rw [pow_succ] at h
    rw [squarePower]
    split
    next ez => simp [ez]
    next =>
      rw [ih (show e/2<2^f by omega)]
      split
      next odd =>
        change a^(e/2)*a^(e/2)*a=a^e
        rw [← pow_add,← pow_succ]
        congr 1
        omega
      next even =>
        change a^(e/2)*a^(e/2)=a^e
        rw [← pow_add]
        congr 1
        omega

private def certified : List ℕ → Prop
  | [] => True
  | p::ps => p.Prime ∧ certified ps

private theorem member_of_prime_dvd {q : ℕ} (pr : q.Prime) {xs : List ℕ}
    (allp : certified xs) (div : q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => exact False.elim (pr.not_dvd_one div)
  | cons r rs ih =>
    rcases pr.dvd_mul.mp div with hit|rest
    · rcases (Nat.dvd_prime allp.1).mp hit with eq|eq
      · exact False.elim (pr.ne_one eq)
      · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (ih allp.2 rest))


private theorem verifiedWidePrime (p a s : ℕ) (oddFactors : List ℕ) (bound : p<2^256)
    (factors : 2^s*oddFactors.prod=p-1) (primeFactors : certified oddFactors)
    (full : squarePower (a : ZMod p) (p-1) 256=1)
    (checks : (2::oddFactors).all (fun q => decide (squarePower (a : ZMod p) ((p-1)/q) 256≠1))=true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [squarePower_eq _ (by omega)] at full
  · intro q hq dv
    rw [←factors] at dv
    have mem : q∈2::oddFactors := by
      rcases hq.dvd_mul.mp dv with left|right
      · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow left)
        exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (member_of_prime_dvd hq primeFactors right)
    have chk := of_decide_eq_true (List.all_eq_true.mp checks q mem)
    have small := Nat.div_le_self (p-1) q
    rwa [squarePower_eq _ (by omega)] at chk
theorem p1635211069 : Nat.Prime 1635211069 :=
  verifiedWidePrime 1635211069 2 2 [3, 1093, 124673] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p1093,OMA.SparsePowerPrimes.p124673,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1475547810493913550438096961537 : Nat.Prime 1475547810493913550438096961537 :=
  verifiedWidePrime 1475547810493913550438096961537 11 54 [3, 59, 283, 1635211069] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p59,OMA.SparsePowerPrimes.p283,OMA.WidePathPrimes.p1635211069,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6323 : Nat.Prime 6323 :=
  verifiedWidePrime 6323 2 1 [29, 109] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12647 : Nat.Prime 12647 :=
  verifiedWidePrime 12647 5 1 [6323] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p6323,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p75883 : Nat.Prime 75883 :=
  verifiedWidePrime 75883 2 1 [3, 12647] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p12647,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p389591181597081096683521 : Nat.Prime 389591181597081096683521 :=
  verifiedWidePrime 389591181597081096683521 23 54 [3, 5, 19, 75883] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,OMA.WidePathPrimes.p75883,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4179340454199820289 : Nat.Prime 4179340454199820289 :=
  verifiedWidePrime 4179340454199820289 3 57 [29] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p219055085875300925441 : Nat.Prime 219055085875300925441 :=
  verifiedWidePrime 219055085875300925441 3 61 [5, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p391945459069 : Nat.Prime 391945459069 :=
  verifiedWidePrime 391945459069 2 2 [3, 3, 3, 3, 3, 3, 19, 23, 23, 43, 311] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p43,OMA.FermatPathPrimes.p311,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p157562074545739 : Nat.Prime 157562074545739 :=
  verifiedWidePrime 157562074545739 2 1 [3, 67, 391945459069] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p67,OMA.WidePathPrimes.p391945459069,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p11689 : Nat.Prime 11689 :=
  verifiedWidePrime 11689 7 3 [3, 487] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p487,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7855009 : Nat.Prime 7855009 :=
  verifiedWidePrime 7855009 11 5 [3, 7, 11689] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.WidePathPrimes.p11689,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 :=
  verifiedWidePrime 4057181540151185357230047233 3 66 [7, 7855009] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.WidePathPrimes.p7855009,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12857380619375557476353 : Nat.Prime 12857380619375557476353 :=
  verifiedWidePrime 12857380619375557476353 3 64 [17, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1328165573307087716353 : Nat.Prime 1328165573307087716353 :=
  verifiedWidePrime 1328165573307087716353 7 67 [3, 3] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p92737 : Nat.Prime 92737 :=
  verifiedWidePrime 92737 5 6 [3, 3, 7, 23] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p649657 : Nat.Prime 649657 :=
  verifiedWidePrime 649657 5 3 [3, 3, 7, 1289] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p1289,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9097024474706080249 : Nat.Prime 9097024474706080249 :=
  verifiedWidePrime 9097024474706080249 22 3 [3, 3, 7, 7, 127, 337, 92737, 649657] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p127,OMA.SparsePowerPrimes.p337,OMA.WidePathPrimes.p92737,OMA.WidePathPrimes.p649657,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4231 : Nat.Prime 4231 :=
  verifiedWidePrime 4231 3 1 [3, 3, 5, 47] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4027913 : Nat.Prime 4027913 :=
  verifiedWidePrime 4027913 3 3 [7, 17, 4231] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.WidePathPrimes.p4231,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5687413157 : Nat.Prime 5687413157 :=
  verifiedWidePrime 5687413157 2 2 [353, 4027913] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p353,OMA.WidePathPrimes.p4027913,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2297714915429 : Nat.Prime 2297714915429 :=
  verifiedWidePrime 2297714915429 2 2 [101, 5687413157] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p101,OMA.WidePathPrimes.p5687413157,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p357393347081793620781479724788482049 : Nat.Prime 357393347081793620781479724788482049 :=
  verifiedWidePrime 357393347081793620781479724788482049 3 68 [17, 31, 2297714915429] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p31,OMA.WidePathPrimes.p2297714915429,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6450752615599935361908737 : Nat.Prime 6450752615599935361908737 :=
  verifiedWidePrime 6450752615599935361908737 3 73 [683] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p683,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p188894659314785808547841 : Nat.Prime 188894659314785808547841 :=
  verifiedWidePrime 188894659314785808547841 3 75 [5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p20399 : Nat.Prime 20399 :=
  verifiedWidePrime 20399 7 1 [7, 31, 47] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 :=
  verifiedWidePrime 520961043404985083798310879233 3 77 [13, 13, 20399] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,OMA.WidePathPrimes.p20399,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p142591 : Nat.Prime 142591 :=
  verifiedWidePrime 142591 3 1 [3, 5, 7, 7, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2843 : Nat.Prime 2843 :=
  verifiedWidePrime 2843 2 1 [7, 7, 29] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p971 : Nat.Prime 971 :=
  verifiedWidePrime 971 6 1 [5, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5827 : Nat.Prime 5827 :=
  verifiedWidePrime 5827 2 1 [3, 971] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p971,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p64633 : Nat.Prime 64633 :=
  verifiedWidePrime 64633 5 3 [3, 2693] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p2693,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p8014493 : Nat.Prime 8014493 :=
  verifiedWidePrime 8014493 2 2 [31, 64633] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p31,OMA.WidePathPrimes.p64633,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p69210067953703 : Nat.Prime 69210067953703 :=
  verifiedWidePrime 69210067953703 3 1 [3, 13, 19, 5827, 8014493] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,OMA.WidePathPrimes.p5827,OMA.WidePathPrimes.p8014493,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p96807997810649793469 : Nat.Prime 96807997810649793469 :=
  verifiedWidePrime 96807997810649793469 2 2 [3, 41, 2843, 69210067953703] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.WidePathPrimes.p2843,OMA.WidePathPrimes.p69210067953703,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p138039492158183647005381791 : Nat.Prime 138039492158183647005381791 :=
  verifiedWidePrime 138039492158183647005381791 13 1 [5, 142591, 96807997810649793469] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.WidePathPrimes.p142591,OMA.WidePathPrimes.p96807997810649793469,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p256896736668108699625062401 : Nat.Prime 256896736668108699625062401 :=
  verifiedWidePrime 256896736668108699625062401 3 79 [5, 5, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 :=
  verifiedWidePrime 5241902353849032101525979137 3 84 [271] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p271,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4229 : Nat.Prime 4229 :=
  verifiedWidePrime 4229 2 2 [7, 151] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p16679177 : Nat.Prime 16679177 :=
  verifiedWidePrime 16679177 3 3 [17, 29, 4229] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p29,OMA.WidePathPrimes.p4229,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p333583541 : Nat.Prime 333583541 :=
  verifiedWidePrime 333583541 2 2 [5, 16679177] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.WidePathPrimes.p16679177,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p122758743089 : Nat.Prime 122758743089 :=
  verifiedWidePrime 122758743089 3 4 [23, 333583541] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p23,OMA.WidePathPrimes.p333583541,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p246947940268608417020015902258307792897 : Nat.Prime 246947940268608417020015902258307792897 :=
  verifiedWidePrime 246947940268608417020015902258307792897 3 87 [13, 122758743089] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.WidePathPrimes.p122758743089,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7151 : Nat.Prime 7151 :=
  verifiedWidePrime 7151 7 1 [5, 5, 11, 13] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6922169 : Nat.Prime 6922169 :=
  verifiedWidePrime 6922169 3 3 [11, 11, 7151] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p11,OMA.WidePathPrimes.p7151,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p927570647 : Nat.Prime 927570647 :=
  verifiedWidePrime 927570647 5 1 [67, 6922169] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p67,OMA.WidePathPrimes.p6922169,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7420565177 : Nat.Prime 7420565177 :=
  verifiedWidePrime 7420565177 3 3 [927570647] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p927570647,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p549121823099 : Nat.Prime 549121823099 :=
  verifiedWidePrime 549121823099 2 1 [37, 7420565177] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p37,OMA.WidePathPrimes.p7420565177,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p373 : Nat.Prime 373 := by norm_num
theorem p35809 : Nat.Prime 35809 :=
  verifiedWidePrime 35809 13 5 [3, 373] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p373,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4133 : Nat.Prime 4133 :=
  verifiedWidePrime 4133 2 2 [1033] (by decide) (by decide)
    ⟨OMA.SevenMultPrimes.p1033,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p24799 : Nat.Prime 24799 :=
  verifiedWidePrime 24799 6 1 [3, 4133] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p4133,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p470881 : Nat.Prime 470881 :=
  verifiedWidePrime 470881 7 5 [3, 3, 3, 5, 109] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p31078147 : Nat.Prime 31078147 :=
  verifiedWidePrime 31078147 2 1 [3, 11, 470881] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.WidePathPrimes.p470881,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2925414054537594563 : Nat.Prime 2925414054537594563 :=
  verifiedWidePrime 2925414054537594563 2 1 [53, 35809, 24799, 31078147] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p53,OMA.WidePathPrimes.p35809,OMA.WidePathPrimes.p24799,OMA.WidePathPrimes.p31078147,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p957162559180652779147348458365534081 : Nat.Prime 957162559180652779147348458365534081 :=
  verifiedWidePrime 957162559180652779147348458365534081 6 7 [5, 7, 7, 19, 549121823099, 2925414054537594563] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,OMA.WidePathPrimes.p549121823099,OMA.WidePathPrimes.p2925414054537594563,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p276593 : Nat.Prime 276593 :=
  verifiedWidePrime 276593 3 4 [59, 293] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p59,OMA.SevenMultPrimes.p293,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6195449970597928748332522715641578258433 : Nat.Prime 6195449970597928748332522715641578258433 :=
  verifiedWidePrime 6195449970597928748332522715641578258433 5 88 [3, 3, 3, 17, 19, 43, 193, 276593] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p43,OMA.FermatPathPrimes.p193,OMA.WidePathPrimes.p276593,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p181456507 : Nat.Prime 181456507 :=
  verifiedWidePrime 181456507 3 1 [3, 3, 7, 7, 11, 59, 317] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p59,OMA.SevenMultPrimes.p317,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p148481934042154969241780501829489000449 : Nat.Prime 148481934042154969241780501829489000449 :=
  verifiedWidePrime 148481934042154969241780501829489000449 3 90 [661, 181456507] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p661,OMA.WidePathPrimes.p181456507,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p937 : Nat.Prime 937 :=
  verifiedWidePrime 937 5 3 [3, 3, 13] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p59467 : Nat.Prime 59467 :=
  verifiedWidePrime 59467 2 1 [3, 11, 17, 53] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p557205791 : Nat.Prime 557205791 :=
  verifiedWidePrime 557205791 7 1 [5, 937, 59467] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.WidePathPrimes.p937,OMA.WidePathPrimes.p59467,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p985016348367230226078056532654006730753 : Nat.Prime 985016348367230226078056532654006730753 :=
  verifiedWidePrime 985016348367230226078056532654006730753 5 92 [3, 7, 17, 557205791] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.WidePathPrimes.p557205791,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7316007754729683197725441917976577 : Nat.Prime 7316007754729683197725441917976577 :=
  verifiedWidePrime 7316007754729683197725441917976577 3 96 [107, 863] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p107,OMA.SevenMultPrimes.p863,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1721 : Nat.Prime 1721 :=
  verifiedWidePrime 1721 3 3 [5, 43] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3347 : Nat.Prime 3347 :=
  verifiedWidePrime 3347 2 1 [7, 239] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p26777 : Nat.Prime 26777 :=
  verifiedWidePrime 26777 3 3 [3347] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p3347,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p59281 : Nat.Prime 59281 :=
  verifiedWidePrime 59281 7 4 [3, 5, 13, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p467 : Nat.Prime 467 :=
  verifiedWidePrime 467 2 1 [233] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p233,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2803 : Nat.Prime 2803 :=
  verifiedWidePrime 2803 2 1 [3, 467] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p467,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3331 : Nat.Prime 3331 :=
  verifiedWidePrime 3331 3 1 [3, 3, 5, 37] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p149388689 : Nat.Prime 149388689 :=
  verifiedWidePrime 149388689 3 4 [2803, 3331] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p2803,OMA.WidePathPrimes.p3331,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p298777379 : Nat.Prime 298777379 :=
  verifiedWidePrime 298777379 2 1 [149388689] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p149388689,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1310674813532927 : Nat.Prime 1310674813532927 :=
  verifiedWidePrime 1310674813532927 5 1 [37, 59281, 298777379] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p37,OMA.WidePathPrimes.p59281,OMA.WidePathPrimes.p298777379,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2098175645990165400503737 : Nat.Prime 2098175645990165400503737 :=
  verifiedWidePrime 2098175645990165400503737 10 3 [3, 47, 53, 26777, 1310674813532927] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p53,OMA.WidePathPrimes.p26777,OMA.WidePathPrimes.p1310674813532927,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p418871393262892659894964039733 : Nat.Prime 418871393262892659894964039733 :=
  verifiedWidePrime 418871393262892659894964039733 2 2 [29, 1721, 2098175645990165400503737] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p29,OMA.WidePathPrimes.p1721,OMA.WidePathPrimes.p2098175645990165400503737,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p773 : Nat.Prime 773 :=
  verifiedWidePrime 773 2 2 [193] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p193,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p329244355096077565991935730125897729 : Nat.Prime 329244355096077565991935730125897729 :=
  verifiedWidePrime 329244355096077565991935730125897729 29 104 [3, 7, 773] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.WidePathPrimes.p773,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p30223 : Nat.Prime 30223 :=
  verifiedWidePrime 30223 3 1 [3, 3, 23, 73] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9293 : Nat.Prime 9293 :=
  verifiedWidePrime 9293 2 2 [23, 101] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12613 : Nat.Prime 12613 :=
  verifiedWidePrime 12613 2 2 [3, 1051] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p1051,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3750803489 : Nat.Prime 3750803489 :=
  verifiedWidePrime 3750803489 3 5 [9293, 12613] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p9293,OMA.WidePathPrimes.p12613,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p308096120572890968848095925369777111595921440769 : Nat.Prime 308096120572890968848095925369777111595921440769 :=
  verifiedWidePrime 308096120572890968848095925369777111595921440769 3 105 [67, 30223, 3750803489] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p67,OMA.WidePathPrimes.p30223,OMA.WidePathPrimes.p3750803489,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1877 : Nat.Prime 1877 :=
  verifiedWidePrime 1877 2 2 [7, 67] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p67,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3346902437331832346018436558958369334886401 : Nat.Prime 3346902437331832346018436558958369334886401 :=
  verifiedWidePrime 3346902437331832346018436558958369334886401 3 111 [5, 5, 11, 19, 251, 983] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p251,OMA.SevenMultPrimes.p983,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3637 : Nat.Prime 3637 :=
  verifiedWidePrime 3637 2 2 [3, 3, 101] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p943951 : Nat.Prime 943951 :=
  verifiedWidePrime 943951 6 1 [3, 5, 5, 7, 29, 31] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4563438810603420826872624280490561141381005313 : Nat.Prime 4563438810603420826872624280490561141381005313 :=
  verifiedWidePrime 4563438810603420826872624280490561141381005313 3 120 [3637, 943951] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p3637,OMA.WidePathPrimes.p943951,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9304595970494411110326649421962412033 : Nat.Prime 9304595970494411110326649421962412033 :=
  verifiedWidePrime 9304595970494411110326649421962412033 3 120 [7] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p111331351706159727817280425663664652445286401 : Nat.Prime 111331351706159727817280425663664652445286401 :=
  verifiedWidePrime 111331351706159727817280425663664652445286401 31 124 [3, 5, 5, 7, 13, 13, 59] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p850705917302346158658436518579420528641 : Nat.Prime 850705917302346158658436518579420528641 :=
  verifiedWidePrime 850705917302346158658436518579420528641 17 127 [5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p24870017 : Nat.Prime 24870017 :=
  verifiedWidePrime 24870017 3 7 [331, 587] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p331,OMA.SevenMultPrimes.p587,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2472278649937 : Nat.Prime 2472278649937 :=
  verifiedWidePrime 2472278649937 5 4 [3, 19, 109, 24870017] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p109,OMA.WidePathPrimes.p24870017,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p46842071212744845599962218807393559947324348854918184961 : Nat.Prime 46842071212744845599962218807393559947324348854918184961 :=
  verifiedWidePrime 46842071212744845599962218807393559947324348854918184961 7 135 [3, 5, 29, 2472278649937] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.WidePathPrimes.p2472278649937,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3032901347000164747248857685080177164813336577 : Nat.Prime 3032901347000164747248857685080177164813336577 :=
  verifiedWidePrime 3032901347000164747248857685080177164813336577 3 147 [17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2230074519853062314153571827264836150598041600001 : Nat.Prime 2230074519853062314153571827264836150598041600001 :=
  verifiedWidePrime 2230074519853062314153571827264836150598041600001 7 149 [5, 5, 5, 5, 5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3469 : Nat.Prime 3469 :=
  verifiedWidePrime 3469 2 2 [3, 17, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p170641 : Nat.Prime 170641 :=
  verifiedWidePrime 170641 17 4 [3, 3, 3, 5, 79] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p79,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p21211 : Nat.Prime 21211 :=
  verifiedWidePrime 21211 2 1 [3, 5, 7, 101] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p14126527 : Nat.Prime 14126527 :=
  verifiedWidePrime 14126527 3 1 [3, 3, 37, 21211] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,OMA.WidePathPrimes.p21211,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p254277487 : Nat.Prime 254277487 :=
  verifiedWidePrime 254277487 5 1 [3, 3, 14126527] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p14126527,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1014636747094880794614972066871046493126084253283324393917775873 : Nat.Prime 1014636747094880794614972066871046493126084253283324393917775873 :=
  verifiedWidePrime 1014636747094880794614972066871046493126084253283324393917775873 3 164 [170641, 254277487] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p170641,OMA.WidePathPrimes.p254277487,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p634717 : Nat.Prime 634717 :=
  verifiedWidePrime 634717 2 2 [3, 3, 3, 3, 3, 653] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p653,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p611867189 : Nat.Prime 611867189 :=
  verifiedWidePrime 611867189 2 2 [241, 634717] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p241,OMA.WidePathPrimes.p634717,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p343390041044181900054983258125842173093877961821829176754177 : Nat.Prime 343390041044181900054983258125842173093877961821829176754177 :=
  verifiedWidePrime 343390041044181900054983258125842173093877961821829176754177 13 167 [3, 611867189] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p611867189,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p953 : Nat.Prime 953 :=
  verifiedWidePrime 953 3 3 [7, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p91312649 : Nat.Prime 91312649 :=
  verifiedWidePrime 91312649 3 3 [7, 29, 59, 953] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p59,OMA.WidePathPrimes.p953,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12049 : Nat.Prime 12049 :=
  verifiedWidePrime 12049 13 4 [3, 251] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p251,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4447 : Nat.Prime 4447 :=
  verifiedWidePrime 4447 3 1 [3, 3, 13, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p311291 : Nat.Prime 311291 :=
  verifiedWidePrime 311291 2 1 [5, 7, 4447] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.WidePathPrimes.p4447,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3739 : Nat.Prime 3739 :=
  verifiedWidePrime 3739 7 1 [3, 7, 89] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p89,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2647 : Nat.Prime 2647 :=
  verifiedWidePrime 2647 3 1 [3, 3, 3, 7, 7] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p69487651679 : Nat.Prime 69487651679 :=
  verifiedWidePrime 69487651679 17 1 [47, 193, 1447, 2647] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p193,OMA.FermatPathPrimes.p1447,OMA.WidePathPrimes.p2647,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3931 : Nat.Prime 3931 :=
  verifiedWidePrime 3931 2 1 [3, 5, 131] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p11675071 : Nat.Prime 11675071 :=
  verifiedWidePrime 11675071 7 1 [3, 3, 3, 5, 11, 3931] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.WidePathPrimes.p3931,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p16228348691 : Nat.Prime 16228348691 :=
  verifiedWidePrime 16228348691 2 1 [5, 139, 11675071] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p139,OMA.WidePathPrimes.p11675071,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p121788342845880869036413 : Nat.Prime 121788342845880869036413 :=
  verifiedWidePrime 121788342845880869036413 2 2 [3, 3, 3, 69487651679, 16228348691] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p69487651679,OMA.WidePathPrimes.p16228348691,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p327142661292120184181732506280113 : Nat.Prime 327142661292120184181732506280113 :=
  verifiedWidePrime 327142661292120184181732506280113 5 4 [3, 3, 3, 1663, 3739, 121788342845880869036413] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p1663,OMA.WidePathPrimes.p3739,OMA.WidePathPrimes.p121788342845880869036413,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6522885025621460754370597399259885416863363373 : Nat.Prime 6522885025621460754370597399259885416863363373 :=
  verifiedWidePrime 6522885025621460754370597399259885416863363373 2 2 [3, 443, 12049, 311291, 327142661292120184181732506280113] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p443,OMA.WidePathPrimes.p12049,OMA.WidePathPrimes.p311291,OMA.WidePathPrimes.p327142661292120184181732506280113,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p143503470563672136596153142783717479170993994207 : Nat.Prime 143503470563672136596153142783717479170993994207 :=
  verifiedWidePrime 143503470563672136596153142783717479170993994207 5 1 [11, 6522885025621460754370597399259885416863363373] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.WidePathPrimes.p6522885025621460754370597399259885416863363373,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3476406844644901607210440845476143372164244912817172998197901 : Nat.Prime 3476406844644901607210440845476143372164244912817172998197901 :=
  verifiedWidePrime 3476406844644901607210440845476143372164244912817172998197901 3 2 [5, 5, 7, 379, 91312649, 143503470563672136596153142783717479170993994207] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p379,OMA.WidePathPrimes.p91312649,OMA.WidePathPrimes.p143503470563672136596153142783717479170993994207,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p10993 : Nat.Prime 10993 :=
  verifiedWidePrime 10993 7 4 [3, 229] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p28477 : Nat.Prime 28477 :=
  verifiedWidePrime 28477 2 2 [3, 3, 7, 113] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p113,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p479744144560996421795040836675707785358665797968769873751310337 : Nat.Prime 479744144560996421795040836675707785358665797968769873751310337 :=
  verifiedWidePrime 479744144560996421795040836675707785358665797968769873751310337 3 180 [10993, 28477] (by decide) (by decide)
    ⟨OMA.WidePathPrimes.p10993,OMA.WidePathPrimes.p28477,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1800199 : Nat.Prime 1800199 :=
  verifiedWidePrime 1800199 3 1 [3, 3, 3, 17, 37, 53] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p22953190542224652377639611826608942557783370967811443134226759681 : Nat.Prime 22953190542224652377639611826608942557783370967811443134226759681 :=
  verifiedWidePrime 22953190542224652377639611826608942557783370967811443134226759681 3 187 [5, 13, 1800199] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.WidePathPrimes.p1800199,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p17911 : Nat.Prime 17911 :=
  verifiedWidePrime 17911 3 1 [3, 3, 5, 199] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p199,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1289593 : Nat.Prime 1289593 :=
  verifiedWidePrime 1289593 5 3 [3, 3, 17911] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.WidePathPrimes.p17911,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p98009069 : Nat.Prime 98009069 :=
  verifiedWidePrime 98009069 2 2 [19, 1289593] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p19,OMA.WidePathPrimes.p1289593,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9761213910603494986281795830720869047027739722070601061612088452553113601 : Nat.Prime 9761213910603494986281795830720869047027739722070601061612088452553113601 :=
  verifiedWidePrime 9761213910603494986281795830720869047027739722070601061612088452553113601 41 197 [3, 5, 5, 11, 601, 98009069] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p601,OMA.WidePathPrimes.p98009069,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p124569837190956926160012901398286924947521176078042100592562667521 : Nat.Prime 124569837190956926160012901398286924947521176078042100592562667521 :=
  verifiedWidePrime 124569837190956926160012901398286924947521176078042100592562667521 31 204 [3, 5, 17, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p15527 : Nat.Prime 15527 :=
  verifiedWidePrime 15527 5 1 [7, 1109] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p1109,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p47905779865361936656012887182939964920375512098173614759150973091841 : Nat.Prime 47905779865361936656012887182939964920375512098173614759150973091841 :=
  verifiedWidePrime 47905779865361936656012887182939964920375512098173614759150973091841 17 207 [3, 5, 15527] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.WidePathPrimes.p15527,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6763365995538079644113691573900682504384080816814065022974359599316993 : Nat.Prime 6763365995538079644113691573900682504384080816814065022974359599316993 :=
  verifiedWidePrime 6763365995538079644113691573900682504384080816814065022974359599316993 3 217 [163, 197] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p163,OMA.FermatPathPrimes.p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
end OMA.WidePathPrimes
#print axioms OMA.WidePathPrimes.p9761213910603494986281795830720869047027739722070601061612088452553113601
