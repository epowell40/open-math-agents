import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! At exponent 69, requiring a seven-factor seed congruent to 1 modulo
16 permits a counterexample. Its distinguished prime is 17. The support
contains no prime simultaneously 1 modulo 32 and 2 modulo 3. -/
namespace OMA.SevenSeedExample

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

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p1531 : Nat.Prime 1531 := by norm_num

private theorem p3061 : Nat.Prime 3061 := by norm_num

private theorem p6121 : Nat.Prime 6121 := by norm_num

private theorem p8191 : Nat.Prime 8191 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p131071 : Nat.Prime 131071 :=
  verifiedPrime 131071 3 [2, 3, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1319 : Nat.Prime 1319 := by norm_num
private theorem p783487 : Nat.Prime 783487 :=
  verifiedPrime 783487 3 [2, 3, 3, 3, 11, 1319] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p11,p1319,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p1048447 : Nat.Prime 1048447 :=
  verifiedPrime 1048447 5 [2, 3, 3, 7, 53, 157] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p53,p157,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2141 : Nat.Prime 2141 := by norm_num
private theorem p4431871 : Nat.Prime 4431871 :=
  verifiedPrime 4431871 6 [2, 3, 3, 5, 23, 2141] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p23,p2141,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p6269 : Nat.Prime 6269 := by norm_num
private theorem p12539 : Nat.Prime 12539 :=
  verifiedPrime 12539 2 [2, 6269] (by decide) (by decide)
    ⟨p2,p6269,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p16777183 : Nat.Prime 16777183 :=
  verifiedPrime 16777183 3 [2, 3, 223, 12539] (by decide) (by decide)
    ⟨p2,p3,p223,p12539,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p2147483647 : Nat.Prime 2147483647 :=
  verifiedPrime 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p11,p31,p151,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p1375223 : Nat.Prime 1375223 :=
  verifiedPrime 1375223 5 [2, 31, 41, 541] (by decide) (by decide)
    ⟨p2,p31,p41,p541,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2269117951 : Nat.Prime 2269117951 :=
  verifiedPrime 2269117951 3 [2, 3, 5, 5, 11, 1375223] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p11,p1375223,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p43691 : Nat.Prime 43691 :=
  verifiedPrime 43691 6 [2, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11453158741 : Nat.Prime 11453158741 :=
  verifiedPrime 11453158741 2 [2, 2, 3, 5, 17, 257, 43691] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p17,p257,p43691,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p68718952447 : Nat.Prime 68718952447 :=
  verifiedPrime 68718952447 3 [2, 3, 11453158741] (by decide) (by decide)
    ⟨p2,p3,p11453158741,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p1129 : Nat.Prime 1129 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p31177 : Nat.Prime 31177 :=
  verifiedPrime 31177 7 [2, 2, 2, 3, 3, 433] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p433,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3308690303 : Nat.Prime 3308690303 :=
  verifiedPrime 3308690303 5 [2, 47, 1129, 31177] (by decide) (by decide)
    ⟨p2,p47,p1129,p31177,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1786692763621 : Nat.Prime 1786692763621 :=
  verifiedPrime 1786692763621 2 [2, 2, 3, 3, 3, 5, 3308690303] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p5,p3308690303,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p111229 : Nat.Prime 111229 :=
  verifiedPrime 111229 2 [2, 2, 3, 13, 23, 31] (by decide) (by decide)
    ⟨p2,p2,p3,p13,p23,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p42489479 : Nat.Prime 42489479 :=
  verifiedPrime 42489479 7 [2, 191, 111229] (by decide) (by decide)
    ⟨p2,p191,p111229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p125513920967 : Nat.Prime 125513920967 :=
  verifiedPrime 125513920967 5 [2, 7, 211, 42489479] (by decide) (by decide)
    ⟨p2,p7,p211,p42489479,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2259250577407 : Nat.Prime 2259250577407 :=
  verifiedPrime 2259250577407 3 [2, 3, 3, 125513920967] (by decide) (by decide)
    ⟨p2,p3,p3,p125513920967,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p7027 : Nat.Prime 7027 := by norm_num
private theorem p448013413 : Nat.Prime 448013413 :=
  verifiedPrime 448013413 5 [2, 2, 3, 3, 7, 11, 23, 7027] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p7,p11,p23,p7027,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4260607557631 : Nat.Prime 4260607557631 :=
  verifiedPrime 4260607557631 6 [2, 3, 5, 317, 448013413] (by decide) (by decide)
    ⟨p2,p3,p5,p317,p448013413,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p3463 : Nat.Prime 3463 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p639631 : Nat.Prime 639631 :=
  verifiedPrime 639631 6 [2, 3, 3, 3, 5, 23, 103] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p23,p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9006073438618111 : Nat.Prime 9006073438618111 :=
  verifiedPrime 9006073438618111 3 [2, 3, 5, 313, 433, 3463, 639631] (by decide) (by decide)
    ⟨p2,p3,p5,p313,p433,p3463,p639631,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8447 : Nat.Prime 8447 := by norm_num
private theorem p67577 : Nat.Prime 67577 :=
  verifiedPrime 67577 3 [2, 2, 2, 8447] (by decide) (by decide)
    ⟨p2,p2,p2,p8447,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1621849 : Nat.Prime 1621849 :=
  verifiedPrime 1621849 7 [2, 2, 2, 3, 67577] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p67577,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p3257 : Nat.Prime 3257 := by norm_num
private theorem p253322947 : Nat.Prime 253322947 :=
  verifiedPrime 253322947 2 [2, 3, 3, 29, 149, 3257] (by decide) (by decide)
    ⟨p2,p3,p3,p29,p149,p3257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p234185393913331711 : Nat.Prime 234185393913331711 :=
  verifiedPrime 234185393913331711 3 [2, 3, 5, 19, 1621849, 253322947] (by decide) (by decide)
    ⟨p2,p3,p5,p19,p1621849,p253322947,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p967 : Nat.Prime 967 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1193 : Nat.Prime 1193 := by norm_num
private theorem p12514571 : Nat.Prime 12514571 :=
  verifiedPrime 12514571 2 [2, 5, 1049, 1193] (by decide) (by decide)
    ⟨p2,p5,p1049,p1193,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p75087427 : Nat.Prime 75087427 :=
  verifiedPrime 75087427 2 [2, 3, 12514571] (by decide) (by decide)
    ⟨p2,p3,p12514571,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1351573687 : Nat.Prime 1351573687 :=
  verifiedPrime 1351573687 3 [2, 3, 3, 75087427] (by decide) (by decide)
    ⟨p2,p3,p3,p75087427,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p329396091495567871 : Nat.Prime 329396091495567871 :=
  verifiedPrime 329396091495567871 3 [2, 3, 5, 31, 271, 967, 1351573687] (by decide) (by decide)
    ⟨p2,p3,p5,p31,p271,p967,p1351573687,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p1321 : Nat.Prime 1321 := by norm_num
private theorem p2305843009213693951 : Nat.Prime 2305843009213693951 :=
  verifiedPrime 2305843009213693951 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p5,p7,p11,p13,p31,p41,p61,p151,p331,p1321,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p607 : Nat.Prime 607 := by norm_num
private theorem p1380319 : Nat.Prime 1380319 :=
  verifiedPrime 1380319 3 [2, 3, 379, 607] (by decide) (by decide)
    ⟨p2,p3,p379,p607,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p631 : Nat.Prime 631 := by norm_num
private theorem p164080193 : Nat.Prime 164080193 :=
  verifiedPrime 164080193 3 [2, 2, 2, 2, 2, 2, 17, 239, 631] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p17,p239,p631,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p328160387 : Nat.Prime 328160387 :=
  verifiedPrime 328160387 2 [2, 164080193] (by decide) (by decide)
    ⟨p2,p164080193,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p674603195382922999807 : Nat.Prime 674603195382922999807 :=
  verifiedPrime 674603195382922999807 3 [2, 3, 3, 17, 31, 157, 1380319, 328160387] (by decide) (by decide)
    ⟨p2,p3,p3,p17,p31,p157,p1380319,p328160387,True.intro⟩ (by decide +kernel) (by decide +kernel)

private def parameters : List ℕ := [5, 7, 11, 13, 17, 19, 23, 31, 127, 137, 151, 271, 383, 541, 547, 1531, 3061, 6121, 8191, 131071, 524287, 783487, 1048447, 4431871, 16777183, 2147483647, 2269117951, 68718952447, 1786692763621, 2259250577407, 4260607557631, 9006073438618111, 234185393913331711, 329396091495567871, 2305843009213693951, 674603195382922999807]
private theorem parameterPrimes : certified parameters :=
  ⟨p5,p7,p11,p13,p17,p19,p23,p31,p127,p137,p151,p271,p383,p541,p547,p1531,p3061,p6121,p8191,p131071,p524287,p783487,p1048447,p4431871,p16777183,p2147483647,p2269117951,p68718952447,p1786692763621,p2259250577407,p4260607557631,p9006073438618111,p234185393913331711,p329396091495567871,p2305843009213693951,p674603195382922999807,True.intro⟩
private theorem primeInList {xs : List ℕ} (ok : certified xs) {p : ℕ} (hp : p∈xs) : p.Prime := by
  induction xs with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact ok.1
    · exact ih ok.2 rest


theorem modulus_sixteen_obstruction : ∃ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,23,137,547} : Finset ℕ)⊆P ∧
    ((∏p∈P,(p+1))∣2^350*3^7*∏p∈P.erase 547,p) ∧
    (∃q∈P,q%16=1 ∧ q%3=2) ∧ (∀q∈P, q%32=1 → q%3≠2) ∧
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
    2^69*4374*(∏p∈P,p)≤(2^69+1)*2188*(∏p∈P,(p+1)) := by
  refine ⟨parameters.toFinset,?_,by decide +kernel,by decide +kernel,
    ⟨17,by decide +kernel,by decide,by decide⟩,?_,by decide +kernel,by decide +kernel⟩
  · intro p hp
    have mem := List.mem_toFinset.mp hp
    have big : parameters.all (fun r => decide (3<r))=true := by decide +kernel
    exact ⟨primeInList parameterPrimes mem,of_decide_eq_true (List.all_eq_true.mp big p mem)⟩
  · intro q hq
    have all : parameters.all (fun r => decide (r%32=1 → r%3≠2))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all q (List.mem_toFinset.mp hq))

end OMA.SevenSeedExample
#print axioms OMA.SevenSeedExample.modulus_sixteen_obstruction
