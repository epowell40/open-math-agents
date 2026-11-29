import DayFermatPaths

namespace OMA.FermatPathPrimes
set_option maxRecDepth 64000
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

private theorem verifiedPrime (p a : ℕ) (factors : List ℕ) (bound : p<2^256)
    (factorization : factors.prod=p-1) (primeFactors : certified factors)
    (full : squarePower (a : ZMod p) (p-1) 256=1)
    (properPowers : factors.all (fun q => decide (squarePower (a : ZMod p) ((p-1)/q) 256≠1))=true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [squarePower_eq _ (by omega)] at full
  · intro q hq dv
    have m := member_of_prime_dvd hq primeFactors (factorization ▸ dv)
    have chk := of_decide_eq_true (List.all_eq_true.mp properPowers q m)
    have small := Nat.div_le_self (p-1) q
    rwa [squarePower_eq _ (by omega)] at chk
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p43 : Nat.Prime 43 := by norm_num
theorem p53 : Nat.Prime 53 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p103 : Nat.Prime 103 := by norm_num
theorem p167 : Nat.Prime 167 := by norm_num
theorem p179 : Nat.Prime 179 := by norm_num
theorem p193 : Nat.Prime 193 := by norm_num
theorem p199 : Nat.Prime 199 := by norm_num
theorem p257 : Nat.Prime 257 := by norm_num
theorem p263 : Nat.Prime 263 := by norm_num
theorem p2 : Nat.Prime 2 := by norm_num
theorem p419 : Nat.Prime 419 :=
  verifiedPrime 419 2 [2, 11, 19] (by decide) (by decide)
    ⟨p2,p11,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p73 : Nat.Prime 73 := by norm_num
theorem p439 : Nat.Prime 439 :=
  verifiedPrime 439 15 [2, 3, 73] (by decide) (by decide)
    ⟨p2,p3,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p107 : Nat.Prime 107 := by norm_num
theorem p857 : Nat.Prime 857 :=
  verifiedPrime 857 3 [2, 2, 2, 107] (by decide) (by decide)
    ⟨p2,p2,p2,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p163 : Nat.Prime 163 := by norm_num
theorem p653 : Nat.Prime 653 :=
  verifiedPrime 653 2 [2, 2, 163] (by decide) (by decide)
    ⟨p2,p2,p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3919 : Nat.Prime 3919 :=
  verifiedPrime 3919 3 [2, 3, 653] (by decide) (by decide)
    ⟨p2,p3,p653,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p29 : Nat.Prime 29 := by norm_num
theorem p7541 : Nat.Prime 7541 :=
  verifiedPrime 7541 2 [2, 2, 5, 13, 29] (by decide) (by decide)
    ⟨p2,p2,p5,p13,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p71 : Nat.Prime 71 := by norm_num
theorem p569 : Nat.Prime 569 :=
  verifiedPrime 569 3 [2, 2, 2, 71] (by decide) (by decide)
    ⟨p2,p2,p2,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p10243 : Nat.Prime 10243 :=
  verifiedPrime 10243 7 [2, 3, 3, 569] (by decide) (by decide)
    ⟨p2,p3,p3,p569,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p10487 : Nat.Prime 10487 :=
  verifiedPrime 10487 5 [2, 7, 7, 107] (by decide) (by decide)
    ⟨p2,p7,p7,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p101 : Nat.Prime 101 := by norm_num
theorem p11717 : Nat.Prime 11717 :=
  verifiedPrime 11717 2 [2, 2, 29, 101] (by decide) (by decide)
    ⟨p2,p2,p29,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p17 : Nat.Prime 17 := by norm_num
theorem p1667 : Nat.Prime 1667 :=
  verifiedPrime 1667 2 [2, 7, 7, 17] (by decide) (by decide)
    ⟨p2,p7,p7,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p23339 : Nat.Prime 23339 :=
  verifiedPrime 23339 2 [2, 7, 1667] (by decide) (by decide)
    ⟨p2,p7,p1667,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p127 : Nat.Prime 127 := by norm_num
theorem p81281 : Nat.Prime 81281 :=
  verifiedPrime 81281 3 [2, 2, 2, 2, 2, 2, 2, 5, 127] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p311 : Nat.Prime 311 := by norm_num
theorem p6221 : Nat.Prime 6221 :=
  verifiedPrime 6221 3 [2, 2, 5, 311] (by decide) (by decide)
    ⟨p2,p2,p5,p311,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p236399 : Nat.Prime 236399 :=
  verifiedPrime 236399 7 [2, 19, 6221] (by decide) (by decide)
    ⟨p2,p19,p6221,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p83 : Nat.Prime 83 := by norm_num
theorem p140603 : Nat.Prime 140603 :=
  verifiedPrime 140603 2 [2, 7, 11, 11, 83] (by decide) (by decide)
    ⟨p2,p7,p11,p11,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p281207 : Nat.Prime 281207 :=
  verifiedPrime 281207 5 [2, 140603] (by decide) (by decide)
    ⟨p2,p140603,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p62201 : Nat.Prime 62201 :=
  verifiedPrime 62201 3 [2, 2, 2, 5, 5, 311] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p5,p311,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p373207 : Nat.Prime 373207 :=
  verifiedPrime 373207 3 [2, 3, 62201] (by decide) (by decide)
    ⟨p2,p3,p62201,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p599 : Nat.Prime 599 :=
  verifiedPrime 599 7 [2, 13, 23] (by decide) (by decide)
    ⟨p2,p13,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4793 : Nat.Prime 4793 :=
  verifiedPrime 4793 3 [2, 2, 2, 599] (by decide) (by decide)
    ⟨p2,p2,p2,p599,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p603919 : Nat.Prime 603919 :=
  verifiedPrime 603919 3 [2, 3, 3, 7, 4793] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p4793,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p746413 : Nat.Prime 746413 :=
  verifiedPrime 746413 5 [2, 2, 3, 62201] (by decide) (by decide)
    ⟨p2,p2,p3,p62201,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p197 : Nat.Prime 197 := by norm_num
theorem p13249 : Nat.Prime 13249 :=
  verifiedPrime 13249 7 [2, 2, 2, 2, 2, 2, 3, 3, 23] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5220107 : Nat.Prime 5220107 :=
  verifiedPrime 5220107 2 [2, 197, 13249] (by decide) (by decide)
    ⟨p2,p197,p13249,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p26713 : Nat.Prime 26713 :=
  verifiedPrime 26713 10 [2, 2, 2, 3, 3, 7, 53] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p7,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5235749 : Nat.Prime 5235749 :=
  verifiedPrime 5235749 2 [2, 2, 7, 7, 26713] (by decide) (by decide)
    ⟨p2,p2,p7,p7,p26713,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p65179 : Nat.Prime 65179 :=
  verifiedPrime 65179 2 [2, 3, 3, 3, 17, 71] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p17,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p20335849 : Nat.Prime 20335849 :=
  verifiedPrime 20335849 37 [2, 2, 2, 3, 13, 65179] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p13,p65179,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p291271 : Nat.Prime 291271 :=
  verifiedPrime 291271 15 [2, 3, 5, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3495253 : Nat.Prime 3495253 :=
  verifiedPrime 3495253 2 [2, 2, 3, 291271] (by decide) (by decide)
    ⟨p2,p2,p3,p291271,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p13981013 : Nat.Prime 13981013 :=
  verifiedPrime 13981013 2 [2, 2, 3495253] (by decide) (by decide)
    ⟨p2,p2,p3495253,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p27962027 : Nat.Prime 27962027 :=
  verifiedPrime 27962027 2 [2, 13981013] (by decide) (by decide)
    ⟨p2,p13981013,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p271 : Nat.Prime 271 := by norm_num
theorem p139837 : Nat.Prime 139837 :=
  verifiedPrime 139837 2 [2, 2, 3, 43, 271] (by decide) (by decide)
    ⟨p2,p2,p3,p43,p271,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p21534899 : Nat.Prime 21534899 :=
  verifiedPrime 21534899 2 [2, 7, 11, 139837] (by decide) (by decide)
    ⟨p2,p7,p11,p139837,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p43069799 : Nat.Prime 43069799 :=
  verifiedPrime 43069799 11 [2, 21534899] (by decide) (by decide)
    ⟨p2,p21534899,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p79 : Nat.Prime 79 := by norm_num
theorem p269 : Nat.Prime 269 := by norm_num
theorem p1993 : Nat.Prime 1993 :=
  verifiedPrime 1993 5 [2, 2, 2, 3, 83] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p84706487 : Nat.Prime 84706487 :=
  verifiedPrime 84706487 5 [2, 79, 269, 1993] (by decide) (by decide)
    ⟨p2,p79,p269,p1993,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p167772161 : Nat.Prime 167772161 :=
  verifiedPrime 167772161 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p31 : Nat.Prime 31 := by norm_num
theorem p8971 : Nat.Prime 8971 :=
  verifiedPrime 8971 2 [2, 3, 5, 13, 23] (by decide) (by decide)
    ⟨p2,p3,p5,p13,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p143537 : Nat.Prime 143537 :=
  verifiedPrime 143537 3 [2, 2, 2, 2, 8971] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p8971,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p516159053 : Nat.Prime 516159053 :=
  verifiedPrime 516159053 2 [2, 2, 29, 31, 143537] (by decide) (by decide)
    ⟨p2,p2,p29,p31,p143537,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1032318107 : Nat.Prime 1032318107 :=
  verifiedPrime 1032318107 2 [2, 516159053] (by decide) (by decide)
    ⟨p2,p516159053,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p251 : Nat.Prime 251 := by norm_num
theorem p181 : Nat.Prime 181 := by norm_num
theorem p22807 : Nat.Prime 22807 :=
  verifiedPrime 22807 3 [2, 3, 3, 7, 181] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4789471 : Nat.Prime 4789471 :=
  verifiedPrime 4789471 6 [2, 3, 5, 7, 22807] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p22807,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2404314443 : Nat.Prime 2404314443 :=
  verifiedPrime 2404314443 2 [2, 251, 4789471] (by decide) (by decide)
    ⟨p2,p251,p4789471,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p14425886659 : Nat.Prime 14425886659 :=
  verifiedPrime 14425886659 2 [2, 3, 2404314443] (by decide) (by decide)
    ⟨p2,p3,p2404314443,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p28851773317 : Nat.Prime 28851773317 :=
  verifiedPrime 28851773317 5 [2, 2, 3, 2404314443] (by decide) (by decide)
    ⟨p2,p2,p3,p2404314443,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p89 : Nat.Prime 89 := by norm_num
theorem p3194923 : Nat.Prime 3194923 :=
  verifiedPrime 3194923 2 [2, 3, 31, 89, 193] (by decide) (by decide)
    ⟨p2,p3,p31,p89,p193,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1565512271 : Nat.Prime 1565512271 :=
  verifiedPrime 1565512271 7 [2, 5, 7, 7, 3194923] (by decide) (by decide)
    ⟨p2,p5,p7,p7,p3194923,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p122109957139 : Nat.Prime 122109957139 :=
  verifiedPrime 122109957139 2 [2, 3, 13, 1565512271] (by decide) (by decide)
    ⟨p2,p3,p13,p1565512271,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p397 : Nat.Prime 397 := by norm_num
theorem p3257 : Nat.Prime 3257 :=
  verifiedPrime 3257 3 [2, 2, 2, 11, 37] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p149 : Nat.Prime 149 := by norm_num
theorem p61687 : Nat.Prime 61687 :=
  verifiedPrime 61687 6 [2, 3, 3, 23, 149] (by decide) (by decide)
    ⟨p2,p3,p3,p23,p149,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p159526159847 : Nat.Prime 159526159847 :=
  verifiedPrime 159526159847 5 [2, 397, 3257, 61687] (by decide) (by decide)
    ⟨p2,p397,p3257,p61687,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p809 : Nat.Prime 809 :=
  verifiedPrime 809 3 [2, 2, 2, 101] (by decide) (by decide)
    ⟨p2,p2,p2,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9011 : Nat.Prime 9011 :=
  verifiedPrime 9011 2 [2, 5, 17, 53] (by decide) (by decide)
    ⟨p2,p5,p17,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p617 : Nat.Prime 617 :=
  verifiedPrime 617 3 [2, 2, 2, 7, 11] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p23447 : Nat.Prime 23447 :=
  verifiedPrime 23447 5 [2, 19, 617] (by decide) (by decide)
    ⟨p2,p19,p617,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p341852523707 : Nat.Prime 341852523707 :=
  verifiedPrime 341852523707 2 [2, 809, 9011, 23447] (by decide) (by decide)
    ⟨p2,p809,p9011,p23447,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2748779069441 : Nat.Prime 2748779069441 :=
  verifiedPrime 2748779069441 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p67 : Nat.Prime 67 := by norm_num
theorem p18233 : Nat.Prime 18233 :=
  verifiedPrime 18233 3 [2, 2, 2, 43, 53] (by decide) (by decide)
    ⟨p2,p2,p2,p43,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p36467 : Nat.Prime 36467 :=
  verifiedPrime 36467 2 [2, 18233] (by decide) (by decide)
    ⟨p2,p18233,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p875209 : Nat.Prime 875209 :=
  verifiedPrime 875209 14 [2, 2, 2, 3, 36467] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p36467,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3503797707257 : Nat.Prime 3503797707257 :=
  verifiedPrime 3503797707257 17 [2, 2, 2, 7, 11, 67, 97, 875209] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p11,p67,p97,p875209,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p503 : Nat.Prime 503 :=
  verifiedPrime 503 5 [2, 251] (by decide) (by decide)
    ⟨p2,p251,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p59 : Nat.Prime 59 := by norm_num
theorem p1063 : Nat.Prime 1063 :=
  verifiedPrime 1063 3 [2, 3, 3, 59] (by decide) (by decide)
    ⟨p2,p3,p3,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p4485296422913 : Nat.Prime 4485296422913 :=
  verifiedPrime 4485296422913 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 503, 1063] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p503,p1063,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6597069766657 : Nat.Prime 6597069766657 :=
  verifiedPrime 6597069766657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12704513261569 : Nat.Prime 12704513261569 :=
  verifiedPrime 12704513261569 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p17,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p47 : Nat.Prime 47 := by norm_num
theorem p431 : Nat.Prime 431 :=
  verifiedPrime 431 7 [2, 5, 43] (by decide) (by decide)
    ⟨p2,p5,p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1597 : Nat.Prime 1597 :=
  verifiedPrime 1597 11 [2, 2, 3, 7, 19] (by decide) (by decide)
    ⟨p2,p2,p3,p7,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6389 : Nat.Prime 6389 :=
  verifiedPrime 6389 2 [2, 2, 1597] (by decide) (by decide)
    ⟨p2,p2,p1597,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p27536591 : Nat.Prime 27536591 :=
  verifiedPrime 27536591 11 [2, 5, 431, 6389] (by decide) (by decide)
    ⟨p2,p5,p431,p6389,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p12810187352747 : Nat.Prime 12810187352747 :=
  verifiedPrime 12810187352747 2 [2, 7, 7, 47, 101, 27536591] (by decide) (by decide)
    ⟨p2,p7,p7,p47,p101,p27536591,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p10433 : Nat.Prime 10433 :=
  verifiedPrime 10433 3 [2, 2, 2, 2, 2, 2, 163] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p146063 : Nat.Prime 146063 :=
  verifiedPrime 146063 5 [2, 7, 10433] (by decide) (by decide)
    ⟨p2,p7,p10433,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p63127 : Nat.Prime 63127 :=
  verifiedPrime 63127 3 [2, 3, 3, 3, 7, 167] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7196479 : Nat.Prime 7196479 :=
  verifiedPrime 7196479 11 [2, 3, 19, 63127] (by decide) (by decide)
    ⟨p2,p3,p19,p63127,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p21022786243541 : Nat.Prime 21022786243541 :=
  verifiedPrime 21022786243541 2 [2, 2, 5, 146063, 7196479] (by decide) (by decide)
    ⟨p2,p2,p5,p146063,p7196479,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p25409026523137 : Nat.Prime 25409026523137 :=
  verifiedPrime 25409026523137 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p17,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p46179488366593 : Nat.Prime 46179488366593 :=
  verifiedPrime 46179488366593 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p137 : Nat.Prime 137 := by norm_num
theorem p76861124116481 : Nat.Prime 76861124116481 :=
  verifiedPrime 76861124116481 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 19, 137] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p11,p19,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p353 : Nat.Prime 353 := by norm_num
theorem p15313 : Nat.Prime 15313 :=
  verifiedPrime 15313 5 [2, 2, 2, 2, 3, 11, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p11,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p241 : Nat.Prime 241 := by norm_num
theorem p75193 : Nat.Prime 75193 :=
  verifiedPrime 75193 7 [2, 2, 2, 3, 13, 241] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p13,p241,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2438729606263 : Nat.Prime 2438729606263 :=
  verifiedPrime 2438729606263 3 [2, 3, 353, 15313, 75193] (by decide) (by decide)
    ⟨p2,p3,p353,p15313,p75193,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p97549184250521 : Nat.Prime 97549184250521 :=
  verifiedPrime 97549184250521 3 [2, 2, 2, 5, 2438729606263] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p2438729606263,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p30941 : Nat.Prime 30941 :=
  verifiedPrime 30941 2 [2, 2, 5, 7, 13, 17] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p13,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p38222840587 : Nat.Prime 38222840587 :=
  verifiedPrime 38222840587 3 [2, 3, 7, 67, 439, 30941] (by decide) (by decide)
    ⟨p2,p3,p7,p67,p439,p30941,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p133627050692153 : Nat.Prime 133627050692153 :=
  verifiedPrime 133627050692153 3 [2, 2, 2, 19, 23, 38222840587] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p23,p38222840587,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p151413703311361 : Nat.Prime 151413703311361 :=
  verifiedPrime 151413703311361 33 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 79] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,p17,p79,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p113 : Nat.Prime 113 := by norm_num
theorem p3541 : Nat.Prime 3541 :=
  verifiedPrime 3541 7 [2, 2, 3, 5, 59] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1723 : Nat.Prime 1723 :=
  verifiedPrime 1723 3 [2, 3, 7, 41] (by decide) (by decide)
    ⟨p2,p3,p7,p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p139 : Nat.Prime 139 := by norm_num
theorem p10009 : Nat.Prime 10009 :=
  verifiedPrime 10009 11 [2, 2, 2, 3, 3, 139] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p139,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p68982029 : Nat.Prime 68982029 :=
  verifiedPrime 68982029 2 [2, 2, 1723, 10009] (by decide) (by decide)
    ⟨p2,p2,p1723,p10009,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p165611917259143 : Nat.Prime 165611917259143 :=
  verifiedPrime 165611917259143 3 [2, 3, 113, 3541, 68982029] (by decide) (by decide)
    ⟨p2,p3,p113,p3541,p68982029,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1447 : Nat.Prime 1447 :=
  verifiedPrime 1447 3 [2, 3, 241] (by decide) (by decide)
    ⟨p2,p3,p241,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p640126220763137 : Nat.Prime 640126220763137 :=
  verifiedPrime 640126220763137 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 103, 1447] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p103,p1447,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p359 : Nat.Prime 359 := by norm_num
theorem p823 : Nat.Prime 823 :=
  verifiedPrime 823 3 [2, 3, 137] (by decide) (by decide)
    ⟨p2,p3,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p16284998927 : Nat.Prime 16284998927 :=
  verifiedPrime 16284998927 5 [2, 7, 31, 127, 359, 823] (by decide) (by decide)
    ⟨p2,p7,p31,p127,p359,p823,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p738622411333013 : Nat.Prime 738622411333013 :=
  verifiedPrime 738622411333013 3 [2, 2, 17, 23, 29, 16284998927] (by decide) (by decide)
    ⟨p2,p2,p17,p23,p29,p16284998927,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1657 : Nat.Prime 1657 :=
  verifiedPrime 1657 11 [2, 2, 2, 3, 3, 23] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1095981164658689 : Nat.Prime 1095981164658689 :=
  verifiedPrime 1095981164658689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 1657] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p11,p1657,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3019 : Nat.Prime 3019 :=
  verifiedPrime 3019 2 [2, 3, 503] (by decide) (by decide)
    ⟨p2,p3,p503,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2405286912458753 : Nat.Prime 2405286912458753 :=
  verifiedPrime 2405286912458753 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 53, 3019] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p53,p3019,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p379 : Nat.Prime 379 := by norm_num
theorem p2917004348489729 : Nat.Prime 2917004348489729 :=
  verifiedPrime 2917004348489729 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 379] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p379,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p131 : Nat.Prime 131 := by norm_num
theorem p4877 : Nat.Prime 4877 :=
  verifiedPrime 4877 2 [2, 2, 23, 53] (by decide) (by decide)
    ⟨p2,p2,p23,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p733985329951 : Nat.Prime 733985329951 :=
  verifiedPrime 733985329951 3 [2, 3, 3, 3, 5, 5, 23, 37, 131, 4877] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p5,p23,p37,p131,p4877,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p69545110012857251 : Nat.Prime 69545110012857251 :=
  verifiedPrime 69545110012857251 2 [2, 5, 5, 5, 379, 733985329951] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p379,p733985329951,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1811 : Nat.Prime 1811 :=
  verifiedPrime 1811 6 [2, 5, 181] (by decide) (by decide)
    ⟨p2,p5,p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p204393464266227713 : Nat.Prime 204393464266227713 :=
  verifiedPrime 204393464266227713 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 131, 131, 1811] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p7,p131,p131,p1811,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p661 : Nat.Prime 661 :=
  verifiedPrime 661 2 [2, 2, 3, 5, 11] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3967 : Nat.Prime 3967 :=
  verifiedPrime 3967 6 [2, 3, 661] (by decide) (by decide)
    ⟨p2,p3,p661,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p28721081 : Nat.Prime 28721081 :=
  verifiedPrime 28721081 3 [2, 2, 2, 5, 181, 3967] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p181,p3967,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p231292694251438081 : Nat.Prime 231292694251438081 :=
  verifiedPrime 231292694251438081 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 28721081] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p28721081,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p61 : Nat.Prime 61 := by norm_num
theorem p1033434552359452673 : Nat.Prime 1033434552359452673 :=
  verifiedPrime 1033434552359452673 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 61, 431] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p11,p13,p61,p431,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p223 : Nat.Prime 223 := by norm_num
theorem p1529992420282859521 : Nat.Prime 1529992420282859521 :=
  verifiedPrime 1529992420282859521 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 223] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p13,p223,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p487 : Nat.Prime 487 :=
  verifiedPrime 487 3 [2, 3, 3, 3, 3, 3] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p3,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p919 : Nat.Prime 919 :=
  verifiedPrime 919 7 [2, 3, 3, 3, 17] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p11066599 : Nat.Prime 11066599 :=
  verifiedPrime 11066599 3 [2, 3, 3, 3, 223, 919] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p223,p919,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2170072644496392193 : Nat.Prime 2170072644496392193 :=
  verifiedPrime 2170072644496392193 59 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 487, 11066599] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p487,p11066599,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p701179711390136401921 : Nat.Prime 701179711390136401921 :=
  verifiedPrime 701179711390136401921 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 67, 223, 271] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p67,p223,p271,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p331 : Nat.Prime 331 := by norm_num
theorem p274069 : Nat.Prime 274069 :=
  verifiedPrime 274069 2 [2, 2, 3, 3, 23, 331] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p23,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p9318347 : Nat.Prime 9318347 :=
  verifiedPrime 9318347 2 [2, 17, 274069] (by decide) (by decide)
    ⟨p2,p17,p274069,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1766730974551267606529 : Nat.Prime 1766730974551267606529 :=
  verifiedPrime 1766730974551267606529 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 89, 9318347] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p31,p89,p9318347,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p991 : Nat.Prime 991 :=
  verifiedPrime 991 6 [2, 3, 3, 5, 11] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p701 : Nat.Prime 701 :=
  verifiedPrime 701 2 [2, 2, 5, 5, 7] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p22433 : Nat.Prime 22433 :=
  verifiedPrime 22433 3 [2, 2, 2, 2, 2, 701] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p701,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p314063 : Nat.Prime 314063 :=
  verifiedPrime 314063 5 [2, 7, 22433] (by decide) (by decide)
    ⟨p2,p7,p22433,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p628127 : Nat.Prime 628127 :=
  verifiedPrime 628127 5 [2, 314063] (by decide) (by decide)
    ⟨p2,p314063,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3701 : Nat.Prime 3701 :=
  verifiedPrime 3701 2 [2, 2, 5, 5, 37] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5736551 : Nat.Prime 5736551 :=
  verifiedPrime 5736551 7 [2, 5, 5, 31, 3701] (by decide) (by decide)
    ⟨p2,p5,p5,p31,p3701,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1009632977 : Nat.Prime 1009632977 :=
  verifiedPrime 1009632977 3 [2, 2, 2, 2, 11, 5736551] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p11,p5736551,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3352259691276003929527 : Nat.Prime 3352259691276003929527 :=
  verifiedPrime 3352259691276003929527 3 [2, 3, 7, 127, 991, 628127, 1009632977] (by decide) (by decide)
    ⟨p2,p3,p7,p127,p991,p628127,p1009632977,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p151 : Nat.Prime 151 := by norm_num
theorem p2719 : Nat.Prime 2719 :=
  verifiedPrime 2719 3 [2, 3, 3, 151] (by decide) (by decide)
    ⟨p2,p3,p3,p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1801 : Nat.Prime 1801 :=
  verifiedPrime 1801 11 [2, 2, 2, 3, 3, 5, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p536699 : Nat.Prime 536699 :=
  verifiedPrime 536699 2 [2, 149, 1801] (by decide) (by decide)
    ⟨p2,p149,p1801,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p140091319777 : Nat.Prime 140091319777 :=
  verifiedPrime 140091319777 10 [2, 2, 2, 2, 2, 3, 2719, 536699] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p2719,p536699,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p46931635677864055013377 : Nat.Prime 46931635677864055013377 :=
  verifiedPrime 46931635677864055013377 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 140091319777] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p13,p140091319777,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p277 : Nat.Prime 277 := by norm_num
theorem p4987 : Nat.Prime 4987 :=
  verifiedPrime 4987 2 [2, 3, 3, 277] (by decide) (by decide)
    ⟨p2,p3,p3,p277,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p351184541 : Nat.Prime 351184541 :=
  verifiedPrime 351184541 2 [2, 2, 5, 7, 503, 4987] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p503,p4987,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p881 : Nat.Prime 881 :=
  verifiedPrime 881 3 [2, 2, 2, 2, 5, 11] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p139199 : Nat.Prime 139199 :=
  verifiedPrime 139199 7 [2, 79, 881] (by decide) (by decide)
    ⟨p2,p79,p881,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p17291 : Nat.Prime 17291 :=
  verifiedPrime 17291 6 [2, 5, 7, 13, 19] (by decide) (by decide)
    ⟨p2,p5,p7,p13,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p34583 : Nat.Prime 34583 :=
  verifiedPrime 34583 5 [2, 17291] (by decide) (by decide)
    ⟨p2,p17291,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1010922993571 : Nat.Prime 1010922993571 :=
  verifiedPrime 1010922993571 2 [2, 3, 5, 7, 139199, 34583] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p139199,p34583,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1395073731127981 : Nat.Prime 1395073731127981 :=
  verifiedPrime 1395073731127981 2 [2, 2, 3, 5, 23, 1010922993571] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p23,p1010922993571,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p979856655854674839483443 : Nat.Prime 979856655854674839483443 :=
  verifiedPrime 979856655854674839483443 2 [2, 351184541, 1395073731127981] (by decide) (by decide)
    ⟨p2,p351184541,p1395073731127981,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p109 : Nat.Prime 109 := by norm_num
theorem p2887 : Nat.Prime 2887 :=
  verifiedPrime 2887 5 [2, 3, 13, 37] (by decide) (by decide)
    ⟨p2,p3,p13,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p5034929 : Nat.Prime 5034929 :=
  verifiedPrime 5034929 6 [2, 2, 2, 2, 109, 2887] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p109,p2887,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p161117729 : Nat.Prime 161117729 :=
  verifiedPrime 161117729 3 [2, 2, 2, 2, 2, 5034929] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5034929,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1288941833 : Nat.Prime 1288941833 :=
  verifiedPrime 1288941833 3 [2, 2, 2, 161117729] (by decide) (by decide)
    ⟨p2,p2,p2,p161117729,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p7482850493766970889994241 : Nat.Prime 7482850493766970889994241 :=
  verifiedPrime 7482850493766970889994241 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 1288941833] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p11,p1288941833,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2531 : Nat.Prime 2531 :=
  verifiedPrime 2531 2 [2, 5, 11, 23] (by decide) (by decide)
    ⟨p2,p5,p11,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p281778433 : Nat.Prime 281778433 :=
  verifiedPrime 281778433 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 13, 13, 167] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p13,p13,p13,p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1204455993476722797657980929 : Nat.Prime 1204455993476722797657980929 :=
  verifiedPrime 1204455993476722797657980929 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2531, 281778433] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p2531,p281778433,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2408911986953445595315961857 : Nat.Prime 2408911986953445595315961857 :=
  verifiedPrime 2408911986953445595315961857 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2531, 281778433] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p2531,p281778433,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1601 : Nat.Prime 1601 :=
  verifiedPrime 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p877 : Nat.Prime 877 :=
  verifiedPrime 877 2 [2, 2, 3, 73] (by decide) (by decide)
    ⟨p2,p2,p3,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p593 : Nat.Prime 593 :=
  verifiedPrime 593 3 [2, 2, 2, 2, 37] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1187 : Nat.Prime 1187 :=
  verifiedPrime 1187 2 [2, 593] (by decide) (by decide)
    ⟨p2,p593,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p274823737 : Nat.Prime 274823737 :=
  verifiedPrime 274823737 5 [2, 2, 2, 3, 11, 877, 1187] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p11,p877,p1187,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3916660235220715932328394753 : Nat.Prime 3916660235220715932328394753 :=
  verifiedPrime 3916660235220715932328394753 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 23, 1601, 274823737] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p11,p23,p1601,p274823737,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p216569 : Nat.Prime 216569 :=
  verifiedPrime 216569 3 [2, 2, 2, 11, 23, 107] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p23,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1303 : Nat.Prime 1303 :=
  verifiedPrime 1303 6 [2, 3, 7, 31] (by decide) (by decide)
    ⟨p2,p3,p7,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3221017 : Nat.Prime 3221017 :=
  verifiedPrime 3221017 5 [2, 2, 2, 3, 103, 1303] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p103,p1303,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p6300047635658008393597059073 : Nat.Prime 6300047635658008393597059073 :=
  verifiedPrime 6300047635658008393597059073 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37, 37, 216569, 3221017] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p37,p37,p216569,p3221017,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p3581 : Nat.Prime 3581 :=
  verifiedPrime 3581 2 [2, 2, 5, 179] (by decide) (by decide)
    ⟨p2,p2,p5,p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p743 : Nat.Prime 743 :=
  verifiedPrime 743 5 [2, 7, 53] (by decide) (by decide)
    ⟨p2,p7,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1487 : Nat.Prime 1487 :=
  verifiedPrime 1487 5 [2, 743] (by decide) (by decide)
    ⟨p2,p743,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1013 : Nat.Prime 1013 :=
  verifiedPrime 1013 3 [2, 2, 11, 23] (by decide) (by decide)
    ⟨p2,p2,p11,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p2027 : Nat.Prime 2027 :=
  verifiedPrime 2027 2 [2, 1013] (by decide) (by decide)
    ⟨p2,p1013,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p20756044900397 : Nat.Prime 20756044900397 :=
  verifiedPrime 20756044900397 2 [2, 2, 13, 151, 877, 1487, 2027] (by decide) (by decide)
    ⟨p2,p2,p13,p151,p877,p1487,p2027,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 :=
  verifiedPrime 326895348124320718380574179329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3581, 20756044900397] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3581,p20756044900397,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p173 : Nat.Prime 173 := by norm_num
theorem p2252461 : Nat.Prime 2252461 :=
  verifiedPrime 2252461 2 [2, 2, 3, 5, 7, 31, 173] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p7,p31,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p15377 : Nat.Prime 15377 :=
  verifiedPrime 15377 3 [2, 2, 2, 2, 31, 31] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p31,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p57223 : Nat.Prime 57223 :=
  verifiedPrime 57223 3 [2, 3, 3, 11, 17, 17] (by decide) (by decide)
    ⟨p2,p3,p3,p11,p17,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p52795084261 : Nat.Prime 52795084261 :=
  verifiedPrime 52795084261 11 [2, 2, 3, 5, 15377, 57223] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p15377,p57223,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p295319 : Nat.Prime 295319 :=
  verifiedPrime 295319 13 [2, 149, 991] (by decide) (by decide)
    ⟨p2,p149,p991,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1045429261 : Nat.Prime 1045429261 :=
  verifiedPrime 1045429261 6 [2, 2, 3, 5, 59, 295319] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p59,p295319,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 :=
  verifiedPrime 64658705994591851009055774868504577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 2252461, 52795084261, 1045429261] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p31,p2252461,p52795084261,p1045429261,True.intro⟩ (by decide +kernel) (by decide +kernel)

end OMA.FermatPathPrimes
#print axioms OMA.FermatPathPrimes.p64658705994591851009055774868504577
