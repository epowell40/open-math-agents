import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! A checked counterexample at exponent 3 with a budget of 3 factors of three. -/
namespace OMA.Budget3Example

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
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num

private def parameters : List ℕ := [5, 7, 13, 19, 23, 31, 37, 61, 127, 137, 547]
private theorem parameterPrimes : certified parameters :=
  ⟨p5,p7,p13,p19,p23,p31,p37,p61,p127,p137,p547,True.intro⟩

private theorem primeInList {xs : List ℕ} (ok : certified xs) {p : ℕ} (hp : p∈xs) : p.Prime := by
  induction xs with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact ok.1
    · exact ih ok.2 rest

theorem exponent_obstruction : ∃ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,23,137,547} : Finset ℕ)⊆P ∧
    (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^3*∏p∈P.erase 547,p) ∧
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
    2^3*4374*(∏p∈P,p)≤(2^3+1)*2188*(∏p∈P,(p+1)) := by
  refine ⟨parameters.toFinset,?_,by decide +kernel,⟨27,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
  intro p hp
  have mem := List.mem_toFinset.mp hp
  have allBig : parameters.all (fun r => decide (3<r))=true := by decide +kernel
  exact ⟨primeInList parameterPrimes mem,of_decide_eq_true (List.all_eq_true.mp allBig p mem)⟩

end OMA.Budget3Example
#print axioms OMA.Budget3Example.exponent_obstruction


/-! A checked counterexample at exponent 42 with a budget of 4 factors of three. -/
namespace OMA.Budget4Example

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
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p8191 : Nat.Prime 8191 := by norm_num
private theorem p9343 : Nat.Prime 9343 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p131071 : Nat.Prime 131071 :=
  verifiedPrime 131071 3 [2, 3, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11719 : Nat.Prime 11719 :=
  verifiedPrime 11719 6 [2, 3, 3, 3, 7, 31] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p210943 : Nat.Prime 210943 :=
  verifiedPrime 210943 3 [2, 3, 3, 11719] (by decide) (by decide)
    ⟨p2,p3,p3,p11719,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 := by norm_num
private theorem p253951 : Nat.Prime 253951 :=
  verifiedPrime 253951 3 [2, 3, 5, 5, 1693] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p1693,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p1048447 : Nat.Prime 1048447 :=
  verifiedPrime 1048447 5 [2, 3, 3, 7, 53, 157] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p53,p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p8147 : Nat.Prime 8147 := by norm_num
private theorem p12855967 : Nat.Prime 12855967 :=
  verifiedPrime 12855967 5 [2, 3, 263, 8147] (by decide) (by decide)
    ⟨p2,p3,p263,p8147,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  verifiedPrime 16417 10 [2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p492511 : Nat.Prime 492511 :=
  verifiedPrime 492511 6 [2, 3, 5, 16417] (by decide) (by decide)
    ⟨p2,p3,p5,p16417,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p32505727 : Nat.Prime 32505727 :=
  verifiedPrime 32505727 3 [2, 3, 11, 492511] (by decide) (by decide)
    ⟨p2,p3,p11,p492511,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p2147483647 : Nat.Prime 2147483647 :=
  verifiedPrime 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p11,p31,p151,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p15733 : Nat.Prime 15733 :=
  verifiedPrime 15733 6 [2, 2, 3, 3, 19, 23] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p19,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3265415617 : Nat.Prime 3265415617 :=
  verifiedPrime 3265415617 5 [2, 2, 2, 2, 2, 2, 3, 23, 47, 15733] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p23,p47,p15733,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p9539 : Nat.Prime 9539 := by norm_num
private theorem p22721899 : Nat.Prime 22721899 :=
  verifiedPrime 22721899 2 [2, 3, 397, 9539] (by decide) (by decide)
    ⟨p2,p3,p397,p9539,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p8588877823 : Nat.Prime 8588877823 :=
  verifiedPrime 8588877823 5 [2, 3, 3, 3, 7, 22721899] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p22721899,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p43691 : Nat.Prime 43691 :=
  verifiedPrime 43691 6 [2, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11453158741 : Nat.Prime 11453158741 :=
  verifiedPrime 11453158741 2 [2, 2, 3, 5, 17, 257, 43691] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p17,p257,p43691,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p68718952447 : Nat.Prime 68718952447 :=
  verifiedPrime 68718952447 3 [2, 3, 11453158741] (by decide) (by decide)
    ⟨p2,p3,p11453158741,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p3904591 : Nat.Prime 3904591 :=
  verifiedPrime 3904591 6 [2, 3, 5, 157, 829] (by decide) (by decide)
    ⟨p2,p3,p5,p157,p829,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 := by norm_num
private theorem p33569 : Nat.Prime 33569 :=
  verifiedPrime 33569 3 [2, 2, 2, 2, 2, 1049] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p1049,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p67139 : Nat.Prime 67139 :=
  verifiedPrime 67139 2 [2, 33569] (by decide) (by decide)
    ⟨p2,p33569,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p14156118098047 : Nat.Prime 14156118098047 :=
  verifiedPrime 14156118098047 3 [2, 3, 3, 3, 3904591, 67139] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3904591,p67139,True.intro⟩ (by decide +kernel) (by decide +kernel)

private def parameters : List ℕ := [5, 7, 11, 13, 19, 23, 31, 37, 43, 73, 103, 127, 137, 547, 8191, 9343, 131071, 210943, 253951, 524287, 1048447, 12855967, 32505727, 2147483647, 3265415617, 8588877823, 68718952447, 14156118098047]
private theorem parameterPrimes : certified parameters :=
  ⟨p5,p7,p11,p13,p19,p23,p31,p37,p43,p73,p103,p127,p137,p547,p8191,p9343,p131071,p210943,p253951,p524287,p1048447,p12855967,p32505727,p2147483647,p3265415617,p8588877823,p68718952447,p14156118098047,True.intro⟩

private theorem primeInList {xs : List ℕ} (ok : certified xs) {p : ℕ} (hp : p∈xs) : p.Prime := by
  induction xs with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact ok.1
    · exact ih ok.2 rest

theorem exponent_obstruction : ∃ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,23,137,547} : Finset ℕ)⊆P ∧
    (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^4*∏p∈P.erase 547,p) ∧
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
    2^42*4374*(∏p∈P,p)≤(2^42+1)*2188*(∏p∈P,(p+1)) := by
  refine ⟨parameters.toFinset,?_,by decide +kernel,⟨204,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
  intro p hp
  have mem := List.mem_toFinset.mp hp
  have allBig : parameters.all (fun r => decide (3<r))=true := by decide +kernel
  exact ⟨primeInList parameterPrimes mem,of_decide_eq_true (List.all_eq_true.mp allBig p mem)⟩

end OMA.Budget4Example
#print axioms OMA.Budget4Example.exponent_obstruction


/-! A checked counterexample at exponent 50 with a budget of 5 factors of three. -/
namespace OMA.Budget5Example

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
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p751 : Nat.Prime 751 := by norm_num
private theorem p1663 : Nat.Prime 1663 := by norm_num
private theorem p6007 : Nat.Prime 6007 := by norm_num
private theorem p8191 : Nat.Prime 8191 := by norm_num
private theorem p9397 : Nat.Prime 9397 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p16381 : Nat.Prime 16381 :=
  verifiedPrime 16381 2 [2, 2, 3, 3, 5, 7, 13] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p5,p7,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p18793 : Nat.Prime 18793 :=
  verifiedPrime 18793 5 [2, 2, 2, 3, 3, 3, 3, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p3,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p131071 : Nat.Prime 131071 :=
  verifiedPrime 131071 3 [2, 3, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p25057 : Nat.Prime 25057 :=
  verifiedPrime 25057 5 [2, 2, 2, 2, 2, 3, 3, 3, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p150343 : Nat.Prime 150343 :=
  verifiedPrime 150343 5 [2, 3, 25057] (by decide) (by decide)
    ⟨p2,p3,p25057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 := by norm_num
private theorem p253951 : Nat.Prime 253951 :=
  verifiedPrime 253951 3 [2, 3, 5, 5, 1693] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p1693,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p22273 : Nat.Prime 22273 :=
  verifiedPrime 22273 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1202743 : Nat.Prime 1202743 :=
  verifiedPrime 1202743 3 [2, 3, 3, 3, 22273] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p22273,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p3405823 : Nat.Prime 3405823 :=
  verifiedPrime 3405823 5 [2, 3, 7, 83, 977] (by decide) (by decide)
    ⟨p2,p3,p7,p83,p977,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 := by norm_num
private theorem p4194271 : Nat.Prime 4194271 :=
  verifiedPrime 4194271 6 [2, 3, 3, 5, 29, 1607] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p29,p1607,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p5849 : Nat.Prime 5849 := by norm_num
private theorem p11699 : Nat.Prime 11699 :=
  verifiedPrime 11699 2 [2, 5849] (by decide) (by decide)
    ⟨p2,p5849,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  verifiedPrime 23399 17 [2, 11699] (by decide) (by decide)
    ⟨p2,p11699,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p33554167 : Nat.Prime 33554167 :=
  verifiedPrime 33554167 3 [2, 3, 239, 23399] (by decide) (by decide)
    ⟨p2,p3,p239,p23399,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p2147483647 : Nat.Prime 2147483647 :=
  verifiedPrime 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p11,p31,p151,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p93281 : Nat.Prime 93281 :=
  verifiedPrime 93281 3 [2, 2, 2, 2, 2, 5, 11, 53] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p11,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1679059 : Nat.Prime 1679059 :=
  verifiedPrime 1679059 2 [2, 3, 3, 93281] (by decide) (by decide)
    ⟨p2,p3,p3,p93281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p8462457361 : Nat.Prime 8462457361 :=
  verifiedPrime 8462457361 11 [2, 2, 2, 2, 3, 3, 5, 7, 1679059] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p1679059,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p21517 : Nat.Prime 21517 :=
  verifiedPrime 21517 5 [2, 2, 3, 11, 163] (by decide) (by decide)
    ⟨p2,p2,p3,p11,p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p109951871 : Nat.Prime 109951871 :=
  verifiedPrime 109951871 7 [2, 5, 7, 73, 21517] (by decide) (by decide)
    ⟨p2,p5,p7,p73,p21517,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p28570114064383 : Nat.Prime 28570114064383 :=
  verifiedPrime 28570114064383 3 [2, 3, 11, 31, 127, 109951871] (by decide) (by decide)
    ⟨p2,p3,p11,p31,p127,p109951871,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p947 : Nat.Prime 947 := by norm_num
private theorem p159097 : Nat.Prime 159097 :=
  verifiedPrime 159097 5 [2, 2, 2, 3, 7, 947] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p7,p947,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p1549 : Nat.Prime 1549 := by norm_num
private theorem p2251 : Nat.Prime 2251 := by norm_num
private theorem p1352878013 : Nat.Prime 1352878013 :=
  verifiedPrime 1352878013 2 [2, 2, 97, 1549, 2251] (by decide) (by decide)
    ⟨p2,p2,p97,p1549,p2251,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1291432999405567 : Nat.Prime 1291432999405567 :=
  verifiedPrime 1291432999405567 3 [2, 3, 159097, 1352878013] (by decide) (by decide)
    ⟨p2,p3,p159097,p1352878013,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 := by norm_num
private theorem p1712401 : Nat.Prime 1712401 :=
  verifiedPrime 1712401 7 [2, 2, 2, 2, 3, 5, 5, 1427] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p5,p1427,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p739 : Nat.Prime 739 := by norm_num
private theorem p20693 : Nat.Prime 20693 :=
  verifiedPrime 20693 2 [2, 2, 7, 739] (by decide) (by decide)
    ⟨p2,p2,p7,p739,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p41387 : Nat.Prime 41387 :=
  verifiedPrime 41387 2 [2, 20693] (by decide) (by decide)
    ⟨p2,p20693,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p248323 : Nat.Prime 248323 :=
  verifiedPrime 248323 2 [2, 3, 41387] (by decide) (by decide)
    ⟨p2,p3,p41387,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2181422479572991 : Nat.Prime 2181422479572991 :=
  verifiedPrime 2181422479572991 6 [2, 3, 3, 3, 5, 19, 1712401, 248323] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p19,p1712401,p248323,True.intro⟩ (by decide +kernel) (by decide +kernel)

private def parameters : List ℕ := [5, 7, 11, 13, 19, 23, 31, 37, 43, 47, 127, 137, 547, 751, 1663, 6007, 8191, 9397, 16381, 18793, 131071, 150343, 253951, 524287, 1202743, 3405823, 4194271, 33554167, 2147483647, 8462457361, 28570114064383, 1291432999405567, 2181422479572991]
private theorem parameterPrimes : certified parameters :=
  ⟨p5,p7,p11,p13,p19,p23,p31,p37,p43,p47,p127,p137,p547,p751,p1663,p6007,p8191,p9397,p16381,p18793,p131071,p150343,p253951,p524287,p1202743,p3405823,p4194271,p33554167,p2147483647,p8462457361,p28570114064383,p1291432999405567,p2181422479572991,True.intro⟩

private theorem primeInList {xs : List ℕ} (ok : certified xs) {p : ℕ} (hp : p∈xs) : p.Prime := by
  induction xs with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact ok.1
    · exact ih ok.2 rest

theorem exponent_obstruction : ∃ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,23,137,547} : Finset ℕ)⊆P ∧
    (∃ a : ℕ,(∏p∈P,(p+1))∣2^a*3^5*∏p∈P.erase 547,p) ∧
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) ∧
    2^50*4374*(∏p∈P,p)≤(2^50+1)*2188*(∏p∈P,(p+1)) := by
  refine ⟨parameters.toFinset,?_,by decide +kernel,⟨237,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
  intro p hp
  have mem := List.mem_toFinset.mp hp
  have allBig : parameters.all (fun r => decide (3<r))=true := by decide +kernel
  exact ⟨primeInList parameterPrimes mem,of_decide_eq_true (List.all_eq_true.mp allBig p mem)⟩

end OMA.Budget5Example
#print axioms OMA.Budget5Example.exponent_obstruction
