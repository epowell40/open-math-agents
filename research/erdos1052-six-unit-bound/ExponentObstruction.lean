import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
In the six-unit inequality of #50413, replacing the exponent 256 by 68 gives
a false statement. Here a set of 49 distinct primes satisfies every structural
and divisibility hypothesis, while its product lies in the interval that
exponent 68 would exclude. Primality is certified recursively by Lucas's criterion.
The example concerns the abstract inequality; it does not assert that the
original unitary-divisor equation has a solution.
-/
namespace OMA.SixUnitExample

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

private theorem verifiedPrime (p a : ℕ) (factors : List ℕ) (bound : p<2^128)
    (factorization : factors.prod=p-1) (primeFactors : certified factors)
    (full : squarePower (a : ZMod p) (p-1) 128=1)
    (properPowers : factors.all (fun q => decide (squarePower (a : ZMod p) ((p-1)/q) 128≠1))=true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [squarePower_eq _ (by omega)] at full
  · intro q hq dv
    have m := member_of_prime_dvd hq primeFactors (factorization ▸ dv)
    have chk := of_decide_eq_true (List.all_eq_true.mp properPowers q m)
    have small := Nat.div_le_self (p-1) q
    rwa [squarePower_eq _ (by omega)] at chk

private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p751 : Nat.Prime 751 := by norm_num
private theorem p1531 : Nat.Prime 1531 := by norm_num
private theorem p1951 : Nat.Prime 1951 := by norm_num
private theorem p3061 : Nat.Prime 3061 := by norm_num
private theorem p4831 : Nat.Prime 4831 := by norm_num
private theorem p5503 : Nat.Prime 5503 := by norm_num
private theorem p6121 : Nat.Prime 6121 := by norm_num
private theorem p8191 : Nat.Prime 8191 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p12241 : Nat.Prime 12241 :=
  verifiedPrime 12241 7 [2, 2, 2, 2, 3, 3, 5, 17] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p15607 : Nat.Prime 15607 :=
  verifiedPrime 15607 3 [2, 3, 3, 3, 17, 17] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p17,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p131071 : Nat.Prime 131071 :=
  verifiedPrime 131071 3 [2, 3, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 := by norm_num
private theorem p154591 : Nat.Prime 154591 :=
  verifiedPrime 154591 6 [2, 3, 5, 5153] (by decide) (by decide)
    ⟨p2,p3,p5,p5153,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p1048447 : Nat.Prime 1048447 :=
  verifiedPrime 1048447 5 [2, 3, 3, 7, 53, 157] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p53,p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p1236727 : Nat.Prime 1236727 :=
  verifiedPrime 1236727 3 [2, 3, 3, 127, 541] (by decide) (by decide)
    ⟨p2,p3,p3,p127,p541,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1397761 : Nat.Prime 1397761 :=
  verifiedPrime 1397761 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2473453 : Nat.Prime 2473453 :=
  verifiedPrime 2473453 2 [2, 2, 3, 3, 127, 541] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p127,p541,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2795521 : Nat.Prime 2795521 :=
  verifiedPrime 2795521 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5591041 : Nat.Prime 5591041 :=
  verifiedPrime 5591041 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p26317 : Nat.Prime 26317 :=
  verifiedPrime 26317 6 [2, 2, 3, 3, 17, 43] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p17,p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p67108351 : Nat.Prime 67108351 :=
  verifiedPrime 67108351 6 [2, 3, 5, 5, 17, 26317] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p17,p26317,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p27791 : Nat.Prime 27791 :=
  verifiedPrime 27791 7 [2, 5, 7, 397] (by decide) (by decide)
    ⟨p2,p5,p7,p397,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6058439 : Nat.Prime 6058439 :=
  verifiedPrime 6058439 7 [2, 109, 27791] (by decide) (by decide)
    ⟨p2,p109,p27791,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p109051903 : Nat.Prime 109051903 :=
  verifiedPrime 109051903 5 [2, 3, 3, 6058439] (by decide) (by decide)
    ⟨p2,p3,p3,p6058439,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p9391 : Nat.Prime 9391 := by norm_num
private theorem p1604452351 : Nat.Prime 1604452351 :=
  verifiedPrime 1604452351 3 [2, 3, 5, 5, 17, 67, 9391] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p17,p67,p9391,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p2147483647 : Nat.Prime 2147483647 :=
  verifiedPrime 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p11,p31,p151,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 := by norm_num
private theorem p22721899 : Nat.Prime 22721899 :=
  verifiedPrime 22721899 2 [2, 3, 397, 9539] (by decide) (by decide)
    ⟨p2,p3,p397,p9539,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p8588877823 : Nat.Prime 8588877823 :=
  verifiedPrime 8588877823 5 [2, 3, 3, 3, 7, 22721899] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p22721899,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9679 : Nat.Prime 9679 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p220403 : Nat.Prime 220403 :=
  verifiedPrime 220403 2 [2, 7, 7, 13, 173] (by decide) (by decide)
    ⟨p2,p7,p7,p13,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p27770779 : Nat.Prime 27770779 :=
  verifiedPrime 27770779 2 [2, 3, 3, 7, 220403] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p220403,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1612760219647 : Nat.Prime 1612760219647 :=
  verifiedPrime 1612760219647 3 [2, 3, 9679, 27770779] (by decide) (by decide)
    ⟨p2,p3,p9679,p27770779,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p823 : Nat.Prime 823 := by norm_num
private theorem p55903 : Nat.Prime 55903 :=
  verifiedPrime 55903 11 [2, 3, 7, 11, 11, 11] (by decide) (by decide)
    ⟨p2,p3,p7,p11,p11,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p52357296323 : Nat.Prime 52357296323 :=
  verifiedPrime 52357296323 2 [2, 569, 823, 55903] (by decide) (by decide)
    ⟨p2,p569,p823,p55903,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2199006445567 : Nat.Prime 2199006445567 :=
  verifiedPrime 2199006445567 3 [2, 3, 7, 52357296323] (by decide) (by decide)
    ⟨p2,p3,p7,p52357296323,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p631 : Nat.Prime 631 := by norm_num
private theorem p36599 : Nat.Prime 36599 :=
  verifiedPrime 36599 19 [2, 29, 631] (by decide) (by decide)
    ⟨p2,p29,p631,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4477960849 : Nat.Prime 4477960849 :=
  verifiedPrime 4477960849 11 [2, 2, 2, 2, 3, 2549, 36599] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p2549,p36599,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3573412757503 : Nat.Prime 3573412757503 :=
  verifiedPrime 3573412757503 5 [2, 3, 7, 19, 4477960849] (by decide) (by decide)
    ⟨p2,p3,p7,p19,p4477960849,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p288493 : Nat.Prime 288493 :=
  verifiedPrime 288493 6 [2, 2, 3, 29, 829] (by decide) (by decide)
    ⟨p2,p2,p3,p29,p829,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p898367203 : Nat.Prime 898367203 :=
  verifiedPrime 898367203 13 [2, 3, 3, 173, 288493] (by decide) (by decide)
    ⟨p2,p3,p3,p173,p288493,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p210298778550271 : Nat.Prime 210298778550271 :=
  verifiedPrime 210298778550271 6 [2, 3, 3, 3, 3, 5, 17, 17, 898367203] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p5,p17,p17,p898367203,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p224318697120289 : Nat.Prime 224318697120289 :=
  verifiedPrime 224318697120289 11 [2, 2, 2, 2, 2, 3, 3, 3, 17, 17, 898367203] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p17,p17,p898367203,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6729560913608671 : Nat.Prime 6729560913608671 :=
  verifiedPrime 6729560913608671 3 [2, 3, 5, 224318697120289] (by decide) (by decide)
    ⟨p2,p3,p5,p224318697120289,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p769 : Nat.Prime 769 := by norm_num
private theorem p3217 : Nat.Prime 3217 := by norm_num
private theorem p9895493 : Nat.Prime 9895493 :=
  verifiedPrime 9895493 2 [2, 2, 769, 3217] (by decide) (by decide)
    ⟨p2,p2,p769,p3217,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p14744284571 : Nat.Prime 14744284571 :=
  verifiedPrime 14744284571 2 [2, 5, 149, 9895493] (by decide) (by decide)
    ⟨p2,p5,p149,p9895493,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6045156674111 : Nat.Prime 6045156674111 :=
  verifiedPrime 6045156674111 14 [2, 5, 41, 14744284571] (by decide) (by decide)
    ⟨p2,p5,p41,p14744284571,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1124399141384647 : Nat.Prime 1124399141384647 :=
  verifiedPrime 1124399141384647 5 [2, 3, 31, 6045156674111] (by decide) (by decide)
    ⟨p2,p3,p31,p6045156674111,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p20239184544923647 : Nat.Prime 20239184544923647 :=
  verifiedPrime 20239184544923647 3 [2, 3, 3, 1124399141384647] (by decide) (by decide)
    ⟨p2,p3,p3,p1124399141384647,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p632993 : Nat.Prime 632993 :=
  verifiedPrime 632993 3 [2, 2, 2, 2, 2, 131, 151] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p131,p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1265987 : Nat.Prime 1265987 :=
  verifiedPrime 1265987 2 [2, 632993] (by decide) (by decide)
    ⟨p2,p632993,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p44171 : Nat.Prime 44171 :=
  verifiedPrime 44171 2 [2, 5, 7, 631] (by decide) (by decide)
    ⟨p2,p5,p7,p631,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1233696031 : Nat.Prime 1233696031 :=
  verifiedPrime 1233696031 3 [2, 3, 5, 7, 7, 19, 44171] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p7,p19,p44171,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p384213411750608863 : Nat.Prime 384213411750608863 :=
  verifiedPrime 384213411750608863 3 [2, 3, 41, 1265987, 1233696031] (by decide) (by decide)
    ⟨p2,p3,p41,p1265987,p1233696031,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 := by norm_num
private theorem p3461 : Nat.Prime 3461 := by norm_num
private theorem p6679 : Nat.Prime 6679 := by norm_num
private theorem p748048001 : Nat.Prime 748048001 :=
  verifiedPrime 748048001 11 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7, 6679] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,p7,p6679,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9222219749759387647 : Nat.Prime 9222219749759387647 :=
  verifiedPrime 9222219749759387647 3 [2, 3, 11, 31, 1741, 3461, 748048001] (by decide) (by decide)
    ⟨p2,p3,p11,p31,p1741,p3461,p748048001,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p6277 : Nat.Prime 6277 := by norm_num
private theorem p2081 : Nat.Prime 2081 := by norm_num
private theorem p91809559 : Nat.Prime 91809559 :=
  verifiedPrime 91809559 14 [2, 3, 3, 3, 19, 43, 2081] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p19,p43,p2081,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p124190193697166501 : Nat.Prime 124190193697166501 :=
  verifiedPrime 124190193697166501 2 [2, 2, 5, 5, 5, 431, 6277, 91809559] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p5,p431,p6277,p91809559,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p745141162182999007 : Nat.Prime 745141162182999007 :=
  verifiedPrime 745141162182999007 5 [2, 3, 124190193697166501] (by decide) (by decide)
    ⟨p2,p3,p124190193697166501,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p49179316704077934463 : Nat.Prime 49179316704077934463 :=
  verifiedPrime 49179316704077934463 3 [2, 3, 11, 745141162182999007] (by decide) (by decide)
    ⟨p2,p3,p11,p745141162182999007,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 := by norm_num
private theorem p2749 : Nat.Prime 2749 := by norm_num
private theorem p175937 : Nat.Prime 175937 :=
  verifiedPrime 175937 3 [2, 2, 2, 2, 2, 2, 2749] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2749,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p46093 : Nat.Prime 46093 :=
  verifiedPrime 46093 2 [2, 2, 3, 23, 167] (by decide) (by decide)
    ⟨p2,p2,p3,p23,p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1569466651 : Nat.Prime 1569466651 :=
  verifiedPrime 1569466651 7 [2, 3, 5, 5, 227, 46093] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p227,p46093,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1049158756353662601877 : Nat.Prime 1049158756353662601877 :=
  verifiedPrime 1049158756353662601877 6 [2, 2, 3, 3, 3, 3, 3, 3, 1303, 175937, 1569466651] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p1303,p175937,p1569466651,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6294952538121975611263 : Nat.Prime 6294952538121975611263 :=
  verifiedPrime 6294952538121975611263 3 [2, 3, 1049158756353662601877] (by decide) (by decide)
    ⟨p2,p3,p1049158756353662601877,True.intro⟩ (by decide +kernel) (by decide +kernel)

private def parameters : List ℕ := [5, 7, 11, 13, 19, 23, 31, 43, 47, 61, 127, 137, 151, 383, 547, 751, 1531, 1951, 3061, 4831, 5503, 6121, 8191, 12241, 15607, 131071, 154591, 524287, 1048447, 1236727, 1397761, 2473453, 2795521, 5591041, 67108351, 109051903, 1604452351, 2147483647, 8588877823, 1612760219647, 2199006445567, 3573412757503, 210298778550271, 6729560913608671, 20239184544923647, 384213411750608863, 9222219749759387647, 49179316704077934463, 6294952538121975611263]
private theorem parameterPrimes : certified parameters :=
  ⟨p5,p7,p11,p13,p19,p23,p31,p43,p47,p61,p127,p137,p151,p383,p547,p751,p1531,p1951,p3061,p4831,p5503,p6121,p8191,p12241,p15607,p131071,p154591,p524287,p1048447,p1236727,p1397761,p2473453,p2795521,p5591041,p67108351,p109051903,p1604452351,p2147483647,p8588877823,p1612760219647,p2199006445567,p3573412757503,p210298778550271,p6729560913608671,p20239184544923647,p384213411750608863,p9222219749759387647,p49179316704077934463,p6294952538121975611263,True.intro⟩

private theorem primeInList {xs : List ℕ} (ok : certified xs) {p : ℕ} (hp : p∈xs) : p.Prime := by
  induction xs with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact ok.1
    · exact ih ok.2 rest

theorem exponent_obstruction : ∃ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,23,137,547} : Finset ℕ)⊆P ∧
    (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) ∧
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
    2^68*4374*(∏p∈P,p)≤(2^68+1)*2188*(∏p∈P,(p+1)) := by
  refine ⟨parameters.toFinset,?_,by decide +kernel,⟨366,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
  intro p hp
  have mem := List.mem_toFinset.mp hp
  have allBig : parameters.all (fun r => decide (3<r))=true := by decide +kernel
  exact ⟨primeInList parameterPrimes mem,of_decide_eq_true (List.all_eq_true.mp allBig p mem)⟩

end OMA.SixUnitExample
#print axioms OMA.SixUnitExample.exponent_obstruction
