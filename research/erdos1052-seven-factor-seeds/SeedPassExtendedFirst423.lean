import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! Exact exclusion of small exponents of two when the only repeated odd
prime is three and its exponent is seven. The small-exponent prime closures
and primality factor data are from @nocluetoday's public integer certificates
(commit 67c2f6836e8a17816ab6cce97be8a812400b5119). Here each exponent needs
only a short list of forced primes. Their shifted product alone exceeds one
prime budget in the exact balance. There is no need to prove that the listed
primes exhaust the support. All modular and factor checks are kernel proofs. -/

namespace OMA.SmallSevenExponents
private def seed (m : ℕ) : ℕ := (2^m+1)*2188
private def mass (m : ℕ) (S : Finset ℕ) : ℕ := seed m * ∏p∈S,(p+1)

private structure Rules (m : ℕ) (P : Finset ℕ) : Prop where
  initial : ∀q, q.Prime → 3<q → q∣seed m → q∈P
  next : ∀q, q.Prime → 3<q → ∀p∈P,q∣p+1 → q∈P
  two : ∀S⊆P, ¬2^(m+2)∣mass m S
  three : ∀S⊆P, ¬3^8∣mass m S
  square : ∀q, q.Prime → 3<q → ∀S⊆P, ¬q*q∣mass m S

private theorem rules {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (balance : (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*∏p∈P,p) : Rules m P := by
  let V := ∏p∈P,p
  have E : mass m P=2^(m+1)*3^7*V := balance
  have part {S : Finset ℕ} (sub : S⊆P) : mass m S∣2^(m+1)*3^7*V := by
    rw [← E]
    exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub)
  have member {q : ℕ} (pq : q.Prime) (gt : 3<q) (h : q∣2^(m+1)*3^7*V) : q∈P := by
    rcases pq.dvd_mul.mp h with previous|last
    · rcases pq.dvd_mul.mp previous with two|three
      · have := Nat.le_of_dvd (by decide : 0<2) (pq.dvd_of_dvd_pow two)
        omega
      · have := Nat.le_of_dvd (by decide : 0<3) (pq.dvd_of_dvd_pow three)
        omega
    · obtain ⟨p,hp,div⟩ := (pq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp last
      rwa [(Nat.prime_dvd_prime_iff_eq pq (pr p hp).1).mp div]
  have noSmall {q : ℕ} (hq : q.Prime) (le : q≤3) : ¬q∣V := by
    intro hit
    obtain ⟨p,hp,div⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hit
    have eq := (Nat.prime_dvd_prime_iff_eq hq (pr p hp).1).mp div
    have := (pr p hp).2
    omega
  have sf : Squarefree V := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq ne r pd qd
      have one := (pr p hp).1.coprime_iff_not_dvd.mpr
        (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (pr p hp).1 (pr q hq).1).mp dv))
      have both := Nat.dvd_gcd pd qd
      rw [show Nat.gcd p q=1 from one] at both
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp both)
    · intro p hp
      exact (pr p hp).1.squarefree
  constructor
  · intro q pq gt dv
    apply member pq gt
    rw [← E]
    exact dv.trans (dvd_mul_right _ _)
  · intro q pq gt p hp dv
    apply member pq gt
    rw [← E]
    exact (dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)).trans (dvd_mul_left _ _)
  · intro S sub hit
    have h : 2^(m+1)*2∣2^(m+1)*(3^7*V) := by
      simpa only [show m+2=(m+1)+1 by omega,pow_succ (2:ℕ) (m+1),Nat.mul_assoc] using hit.trans (part sub)
    have bad := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^(m+1)) h
    rcases Nat.prime_two.dvd_mul.mp bad with div|div
    · exact (by decide : ¬2∣3^7) div
    · exact noSmall Nat.prime_two (by decide) div
  · intro S sub hit
    have h : 3^7*3∣3^7*(2^(m+1)*V) := by
      simpa only [show (3:ℕ)^8=3^7*3 by decide,Nat.mul_left_comm,Nat.mul_assoc] using hit.trans (part sub)
    have bad := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<(3:ℕ)^7) h
    rcases Nat.prime_three.dvd_mul.mp bad with div|div
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow div)
    · exact noSmall Nat.prime_three (by decide) div
  · intro q pq gt S sub hit
    have c2 := pq.coprime_iff_not_dvd.mpr (fun d : q∣2 => (not_lt_of_ge (Nat.le_of_dvd (by decide) d)) (by omega))
    have c3 := pq.coprime_iff_not_dvd.mpr (fun d : q∣3 => (not_lt_of_ge (Nat.le_of_dvd (by decide) d)) gt)
    have cop : q.Coprime (2^(m+1)*3^7) := (c2.pow_right _).mul_right (c3.pow_right _)
    have twice := (cop.mul_left cop).dvd_of_dvd_mul_left (hit.trans (part sub))
    have one := Nat.isUnit_iff.mp (sf q twice)
    omega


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

private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p683 : Nat.Prime 683 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p2731 : Nat.Prime 2731 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p65537 : Nat.Prime 65537 :=
  verifiedPrime 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p43691 : Nat.Prime 43691 :=
  verifiedPrime 43691 6 [2, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p174763 : Nat.Prime 174763 :=
  verifiedPrime 174763 17 [2, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p61681 : Nat.Prime 61681 :=
  verifiedPrime 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p30841 : Nat.Prime 30841 :=
  verifiedPrime 30841 7 [2, 2, 2, 3, 5, 257] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 := by norm_num
private theorem p5419 : Nat.Prime 5419 := by norm_num
private theorem p271 : Nat.Prime 271 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p2796203 : Nat.Prime 2796203 :=
  verifiedPrime 2796203 5 [2, 23, 89, 683] (by decide) (by decide)
    ⟨p2,p23,p89,p683,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p4051 : Nat.Prime 4051 := by norm_num
private theorem p1013 : Nat.Prime 1013 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p1613 : Nat.Prime 1613 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p87211 : Nat.Prime 87211 :=
  verifiedPrime 87211 13 [2, 3, 3, 3, 5, 17, 19] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p17,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p991 : Nat.Prime 991 := by norm_num
private theorem p21803 : Nat.Prime 21803 :=
  verifiedPrime 21803 2 [2, 11, 991] (by decide) (by decide)
    ⟨p2,p11,p991,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p15790321 : Nat.Prime 15790321 :=
  verifiedPrime 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p13,p241,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p2179 : Nat.Prime 2179 := by norm_num
private theorem p3033169 : Nat.Prime 3033169 :=
  verifiedPrime 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p29,p2179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p715827883 : Nat.Prime 715827883 :=
  verifiedPrime 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide) (by decide)
    ⟨p2,p3,p7,p11,p31,p151,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p727 : Nat.Prime 727 := by norm_num
private theorem p17449 : Nat.Prime 17449 :=
  verifiedPrime 17449 14 [2, 2, 2, 3, 727] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p727,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6700417 : Nat.Prime 6700417 :=
  verifiedPrime 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p17449,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3350209 : Nat.Prime 3350209 :=
  verifiedPrime 3350209 13 [2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p17449,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 := by norm_num
private theorem p335021 : Nat.Prime 335021 :=
  verifiedPrime 335021 2 [2, 2, 5, 7, 2393] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p2393,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p55837 : Nat.Prime 55837 :=
  verifiedPrime 55837 5 [2, 2, 3, 3, 3, 11, 47] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p11,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p27919 : Nat.Prime 27919 :=
  verifiedPrime 27919 3 [2, 3, 3, 3, 11, 47] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p11,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p1777 : Nat.Prime 1777 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p116131 : Nat.Prime 116131 :=
  verifiedPrime 116131 2 [2, 3, 5, 7, 7, 79] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p7,p79,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p25781083 : Nat.Prime 25781083 :=
  verifiedPrime 25781083 5 [2, 3, 37, 116131] (by decide) (by decide)
    ⟨p2,p3,p37,p116131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p22366891 : Nat.Prime 22366891 :=
  verifiedPrime 22366891 3 [2, 3, 3, 5, 7, 13, 2731] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p7,p13,p2731,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p10039 : Nat.Prime 10039 :=
  verifiedPrime 10039 3 [2, 3, 7, 239] (by decide) (by decide)
    ⟨p2,p3,p7,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4278255361 : Nat.Prime 4278255361 :=
  verifiedPrime 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p17,p65537,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2139127681 : Nat.Prime 2139127681 :=
  verifiedPrime 2139127681 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p17,p65537,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p75641 : Nat.Prime 75641 :=
  verifiedPrime 75641 3 [2, 2, 2, 5, 31, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p31,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p10589741 : Nat.Prime 10589741 :=
  verifiedPrime 10589741 2 [2, 2, 5, 7, 75641] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p75641,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p1123 : Nat.Prime 1123 := by norm_num
private theorem p2991673 : Nat.Prime 2991673 :=
  verifiedPrime 2991673 7 [2, 2, 2, 3, 3, 37, 1123] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p37,p1123,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p8831418697 : Nat.Prime 8831418697 :=
  verifiedPrime 8831418697 15 [2, 2, 2, 3, 3, 41, 2991673] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p41,p2991673,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p2932031007403 : Nat.Prime 2932031007403 :=
  verifiedPrime 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by decide) (by decide)
    ⟨p2,p3,p7,p7,p43,p127,p337,p5419,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 := by norm_num
private theorem p8707 : Nat.Prime 8707 := by norm_num
private theorem p2931542417 : Nat.Prime 2931542417 :=
  verifiedPrime 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p11,p1913,p8707,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p18837001 : Nat.Prime 18837001 :=
  verifiedPrime 18837001 19 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p5,p5,p7,p13,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p2887 : Nat.Prime 2887 := by norm_num
private theorem p509 : Nat.Prime 509 := by norm_num
private theorem p15271 : Nat.Prime 15271 :=
  verifiedPrime 15271 11 [2, 3, 5, 509] (by decide) (by decide)
    ⟨p2,p3,p5,p509,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p165768537521 : Nat.Prime 165768537521 :=
  verifiedPrime 165768537521 3 [2, 2, 2, 2, 5, 47, 2887, 15271] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p47,p2887,p15271,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p4363953127297 : Nat.Prime 4363953127297 :=
  verifiedPrime 4363953127297 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,p7,p127,p337,p5419,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 := by norm_num
private theorem p6529 : Nat.Prime 6529 := by norm_num
private theorem p858001 : Nat.Prime 858001 :=
  verifiedPrime 858001 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p5,p5,p11,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p1097 : Nat.Prime 1097 := by norm_num
private theorem p67254877 : Nat.Prime 67254877 :=
  verifiedPrime 67254877 2 [2, 2, 3, 3, 13, 131, 1097] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p13,p131,p1097,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p28059810762433 : Nat.Prime 28059810762433 :=
  verifiedPrime 28059810762433 5 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p41,p53,p67254877,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p12239 : Nat.Prime 12239 :=
  verifiedPrime 12239 13 [2, 29, 211] (by decide) (by decide)
    ⟨p2,p29,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 := by norm_num
private theorem p17657 : Nat.Prime 17657 :=
  verifiedPrime 17657 3 [2, 2, 2, 2207] (by decide) (by decide)
    ⟨p2,p2,p2,p2207,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1275445943747 : Nat.Prime 1275445943747 :=
  verifiedPrime 1275445943747 2 [2, 13, 227, 12239, 17657] (by decide) (by decide)
    ⟨p2,p13,p227,p12239,p17657,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 := by norm_num
private theorem p859 : Nat.Prime 859 := by norm_num
private theorem p7331 : Nat.Prime 7331 := by norm_num
private theorem p43987 : Nat.Prime 43987 :=
  verifiedPrime 43987 2 [2, 3, 7331] (by decide) (by decide)
    ⟨p2,p3,p7331,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p175949 : Nat.Prime 175949 :=
  verifiedPrime 175949 2 [2, 2, 43987] (by decide) (by decide)
    ⟨p2,p2,p43987,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p160465489 : Nat.Prime 160465489 :=
  verifiedPrime 160465489 17 [2, 2, 2, 2, 3, 19, 175949] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p19,p175949,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  verifiedPrime 12119 7 [2, 73, 83] (by decide) (by decide)
    ⟨p2,p73,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  verifiedPrime 24239 13 [2, 12119] (by decide) (by decide)
    ⟨p2,p12119,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p48479 : Nat.Prime 48479 :=
  verifiedPrime 48479 7 [2, 24239] (by decide) (by decide)
    ⟨p2,p24239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p8191 : Nat.Prime 8191 := by norm_num
private theorem p107367629 : Nat.Prime 107367629 :=
  verifiedPrime 107367629 3 [2, 2, 29, 113, 8191] (by decide) (by decide)
    ⟨p2,p2,p29,p113,p8191,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p37171 : Nat.Prime 37171 :=
  verifiedPrime 37171 3 [2, 3, 3, 5, 7, 59] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p7,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 := by norm_num
private theorem p1549 : Nat.Prime 1549 := by norm_num
private theorem p1321 : Nat.Prime 1321 := by norm_num
private theorem p768614336404564651 : Nat.Prime 768614336404564651 :=
  verifiedPrime 768614336404564651 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p7,p11,p13,p31,p41,p61,p151,p331,p1321,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 := by norm_num
private theorem p2791 : Nat.Prime 2791 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p274177 : Nat.Prime 274177 :=
  verifiedPrime 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p137089 : Nat.Prime 137089 :=
  verifiedPrime 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p13709 : Nat.Prime 13709 :=
  verifiedPrime 13709 2 [2, 2, 23, 149] (by decide) (by decide)
    ⟨p2,p2,p23,p149,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1058389 : Nat.Prime 1058389 :=
  verifiedPrime 1058389 2 [2, 2, 3, 89, 991] (by decide) (by decide)
    ⟨p2,p2,p3,p89,p991,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2385608807 : Nat.Prime 2385608807 :=
  verifiedPrime 2385608807 5 [2, 7, 7, 23, 1058389] (by decide) (by decide)
    ⟨p2,p7,p7,p23,p1058389,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6713103182899 : Nat.Prime 6713103182899 :=
  verifiedPrime 6713103182899 19 [2, 3, 7, 67, 2385608807] (by decide) (by decide)
    ⟨p2,p3,p7,p67,p2385608807,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p613 : Nat.Prime 613 := by norm_num
private theorem p14713 : Nat.Prime 14713 :=
  verifiedPrime 14713 5 [2, 2, 2, 3, 613] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p613,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p56409643 : Nat.Prime 56409643 :=
  verifiedPrime 56409643 3 [2, 3, 3, 3, 71, 14713] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p71,p14713,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 := by norm_num
private theorem p14102411 : Nat.Prime 14102411 :=
  verifiedPrime 14102411 2 [2, 5, 7, 29, 6947] (by decide) (by decide)
    ⟨p2,p5,p7,p29,p6947,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 := by norm_num
private theorem p2243 : Nat.Prime 2243 := by norm_num
private theorem p1753 : Nat.Prime 1753 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p811 : Nat.Prime 811 := by norm_num
private theorem p12377 : Nat.Prime 12377 :=
  verifiedPrime 12377 6 [2, 2, 2, 7, 13, 17] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p13,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p643 : Nat.Prime 643 := by norm_num
private theorem p2647 : Nat.Prime 2647 := by norm_num
private theorem p408485041 : Nat.Prime 408485041 :=
  verifiedPrime 408485041 14 [2, 2, 2, 2, 3, 5, 643, 2647] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p643,p2647,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1795918038741070627 : Nat.Prime 1795918038741070627 :=
  verifiedPrime 1795918038741070627 3 [2, 3, 73, 811, 12377, 408485041] (by decide) (by decide)
    ⟨p2,p3,p73,p811,p12377,p408485041,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 := by norm_num
private theorem p7019 : Nat.Prime 7019 := by norm_num
private theorem p20846431 : Nat.Prime 20846431 :=
  verifiedPrime 20846431 3 [2, 3, 3, 3, 5, 11, 7019] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p11,p7019,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p194247044059 : Nat.Prime 194247044059 :=
  verifiedPrime 194247044059 10 [2, 3, 1553, 20846431] (by decide) (by decide)
    ⟨p2,p3,p1553,p20846431,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p448979509685267657 : Nat.Prime 448979509685267657 :=
  verifiedPrime 448979509685267657 3 [2, 2, 2, 59, 59, 83, 194247044059] (by decide) (by decide)
    ⟨p2,p2,p2,p59,p59,p83,p194247044059,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 := by norm_num
private theorem p41893 : Nat.Prime 41893 :=
  verifiedPrime 41893 2 [2, 2, 3, 3491] (by decide) (by decide)
    ⟨p2,p2,p3,p3491,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1675721 : Nat.Prime 1675721 :=
  verifiedPrime 1675721 3 [2, 2, 2, 5, 41893] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p41893,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2620619 : Nat.Prime 2620619 :=
  verifiedPrime 2620619 2 [2, 7, 7, 11, 11, 13, 17] (by decide) (by decide)
    ⟨p2,p7,p7,p11,p11,p13,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5241239 : Nat.Prime 5241239 :=
  verifiedPrime 5241239 11 [2, 2620619] (by decide) (by decide)
    ⟨p2,p2620619,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1247165304681299 : Nat.Prime 1247165304681299 :=
  verifiedPrime 1247165304681299 2 [2, 71, 1675721, 5241239] (by decide) (by decide)
    ⟨p2,p71,p1675721,p5241239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p24943306093625981 : Nat.Prime 24943306093625981 :=
  verifiedPrime 24943306093625981 2 [2, 2, 5, 1247165304681299] (by decide) (by decide)
    ⟨p2,p2,p5,p1247165304681299,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 := by norm_num
private theorem p148961 : Nat.Prime 148961 :=
  verifiedPrime 148961 3 [2, 2, 2, 2, 2, 5, 7, 7, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p7,p7,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p617 : Nat.Prime 617 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p78233 : Nat.Prime 78233 :=
  verifiedPrime 78233 3 [2, 2, 2, 7, 11, 127] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p11,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p121369 : Nat.Prime 121369 :=
  verifiedPrime 121369 7 [2, 2, 2, 3, 13, 389] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p13,p389,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  verifiedPrime 201487636602438195784363 3 [2, 3, 7, 79, 2731, 8191, 121369, 22366891] (by decide) (by decide)
    ⟨p2,p3,p7,p79,p2731,p8191,p121369,p22366891,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p414721 : Nat.Prime 414721 :=
  verifiedPrime 414721 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p10169 : Nat.Prime 10169 :=
  verifiedPrime 10169 3 [2, 2, 2, 31, 41] (by decide) (by decide)
    ⟨p2,p2,p2,p31,p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p119782433 : Nat.Prime 119782433 :=
  verifiedPrime 119782433 3 [2, 2, 2, 2, 2, 7, 11, 173, 281] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p7,p11,p173,p281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p62020897 : Nat.Prime 62020897 :=
  verifiedPrime 62020897 15 [2, 2, 2, 2, 2, 3, 7, 17, 61, 89] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p7,p17,p61,p89,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 := by norm_num
private theorem p739 : Nat.Prime 739 := by norm_num
private theorem p1210483 : Nat.Prime 1210483 :=
  verifiedPrime 1210483 5 [2, 3, 3, 7, 13, 739] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p13,p739,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p2113 : Nat.Prime 2113 := by norm_num
private theorem p291280009243618888211558641 : Nat.Prime 291280009243618888211558641 :=
  verifiedPrime 291280009243618888211558641 17 [2, 2, 2, 2, 3, 5, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p23,p89,p353,p397,p683,p2113,p2931542417,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p16943 : Nat.Prime 16943 :=
  verifiedPrime 16943 5 [2, 43, 197] (by decide) (by decide)
    ⟨p2,p43,p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1016581 : Nat.Prime 1016581 :=
  verifiedPrime 1016581 2 [2, 2, 3, 5, 16943] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p16943,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p97591777 : Nat.Prime 97591777 :=
  verifiedPrime 97591777 7 [2, 2, 2, 2, 2, 3, 1016581] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p1016581,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p48795889 : Nat.Prime 48795889 :=
  verifiedPrime 48795889 17 [2, 2, 2, 2, 3, 1016581] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p1016581,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p647 : Nat.Prime 647 := by norm_num
private theorem p129401 : Nat.Prime 129401 :=
  verifiedPrime 129401 3 [2, 2, 2, 5, 5, 647] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p5,p647,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p258803 : Nat.Prime 258803 :=
  verifiedPrime 258803 2 [2, 129401] (by decide) (by decide)
    ⟨p2,p129401,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p529510939 : Nat.Prime 529510939 :=
  verifiedPrime 529510939 3 [2, 3, 11, 31, 258803] (by decide) (by decide)
    ⟨p2,p3,p11,p31,p258803,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 := by norm_num
private theorem p2281 : Nat.Prime 2281 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p1801 : Nat.Prime 1801 := by norm_num
private theorem p8101 : Nat.Prime 8101 := by norm_num
private theorem p268501 : Nat.Prime 268501 :=
  verifiedPrime 268501 6 [2, 2, 3, 5, 5, 5, 179] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p5,p5,p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  verifiedPrime 845100400152152934331135470251 6 [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p11,p31,p41,p101,p251,p601,p1801,p4051,p8101,p268501,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p14051 : Nat.Prime 14051 :=
  verifiedPrime 14051 2 [2, 5, 5, 281] (by decide) (by decide)
    ⟨p2,p5,p5,p281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p251906329 : Nat.Prime 251906329 :=
  verifiedPrime 251906329 7 [2, 2, 2, 3, 3, 3, 83, 14051] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p83,p14051,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p415141630193 : Nat.Prime 415141630193 :=
  verifiedPrime 415141630193 3 [2, 2, 2, 2, 103, 251906329] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p103,p251906329,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p73961 : Nat.Prime 73961 :=
  verifiedPrime 73961 3 [2, 2, 2, 5, 43, 43] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p43,p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1331299 : Nat.Prime 1331299 :=
  verifiedPrime 1331299 2 [2, 3, 3, 73961] (by decide) (by decide)
    ⟨p2,p3,p3,p73961,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p974510869 : Nat.Prime 974510869 :=
  verifiedPrime 974510869 2 [2, 2, 3, 61, 1331299] (by decide) (by decide)
    ⟨p2,p2,p3,p61,p1331299,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p673 : Nat.Prime 673 := by norm_num
private theorem p115903 : Nat.Prime 115903 :=
  verifiedPrime 115903 3 [2, 3, 3, 47, 137] (by decide) (by decide)
    ⟨p2,p3,p3,p47,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p22253377 : Nat.Prime 22253377 :=
  verifiedPrime 22253377 5 [2, 2, 2, 2, 2, 2, 3, 115903] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p115903,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 :=
  verifiedPrime 78919881726271091143763623681 47 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p193,p241,p673,p65537,p22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 :=
  verifiedPrime 39459940863135545571881811841 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p193,p241,p673,p65537,p22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 :=
  verifiedPrime 19729970431567772785940905921 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p193,p241,p673,p65537,p22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 :=
  verifiedPrime 9864985215783886392970452961 22 [2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p193,p241,p673,p65537,p22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 := by norm_num
private theorem p15358129 : Nat.Prime 15358129 :=
  verifiedPrime 15358129 7 [2, 2, 2, 2, 3, 53, 6037] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p53,p6037,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p751 : Nat.Prime 751 := by norm_num
private theorem p104124649 : Nat.Prime 104124649 :=
  verifiedPrime 104124649 7 [2, 2, 2, 3, 53, 109, 751] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p53,p109,p751,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 := by norm_num
private theorem p48817 : Nat.Prime 48817 :=
  verifiedPrime 48817 5 [2, 2, 2, 2, 3, 3, 3, 113] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p3,p113,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p563 : Nat.Prime 563 := by norm_num
private theorem p636190001 : Nat.Prime 636190001 :=
  verifiedPrime 636190001 3 [2, 2, 2, 2, 5, 5, 5, 5, 113, 563] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p5,p5,p5,p113,p563,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p59393 : Nat.Prime 59393 :=
  verifiedPrime 59393 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p157649 : Nat.Prime 157649 :=
  verifiedPrime 157649 3 [2, 2, 2, 2, 59, 167] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p59,p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p117371 : Nat.Prime 117371 :=
  verifiedPrime 117371 7 [2, 5, 11, 11, 97] (by decide) (by decide)
    ⟨p2,p5,p11,p11,p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1367 : Nat.Prime 1367 := by norm_num
private theorem p10937 : Nat.Prime 10937 :=
  verifiedPrime 10937 3 [2, 2, 2, 1367] (by decide) (by decide)
    ⟨p2,p2,p2,p1367,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3770202641 : Nat.Prime 3770202641 :=
  verifiedPrime 3770202641 11 [2, 2, 2, 2, 5, 31, 139, 10937] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p31,p139,p10937,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p92737 : Nat.Prime 92737 :=
  verifiedPrime 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p7,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 := by norm_num
private theorem p649657 : Nat.Prime 649657 :=
  verifiedPrime 649657 5 [2, 2, 2, 3, 3, 7, 1289] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p7,p1289,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p699053 : Nat.Prime 699053 :=
  verifiedPrime 699053 2 [2, 2, 174763] (by decide) (by decide)
    ⟨p2,p2,p174763,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p77158673929 : Nat.Prime 77158673929 :=
  verifiedPrime 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p7,p73,p699053,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  verifiedPrime 56713727820156410577229101238628035243 3 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p7,p19,p43,p73,p127,p337,p5419,p92737,p649657,p77158673929,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p823 : Nat.Prime 823 := by norm_num
private theorem p52673 : Nat.Prime 52673 :=
  verifiedPrime 52673 3 [2, 2, 2, 2, 2, 2, 823] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p823,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1896229 : Nat.Prime 1896229 :=
  verifiedPrime 1896229 2 [2, 2, 3, 3, 52673] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p52673,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p18533742247 : Nat.Prime 18533742247 :=
  verifiedPrime 18533742247 6 [2, 3, 3, 3, 181, 1896229] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p181,p1896229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p116503103764643 : Nat.Prime 116503103764643 :=
  verifiedPrime 116503103764643 2 [2, 7, 449, 18533742247] (by decide) (by decide)
    ⟨p2,p7,p449,p18533742247,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p59649589127497217 : Nat.Prime 59649589127497217 :=
  verifiedPrime 59649589127497217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 116503103764643] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p116503103764643,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p733 : Nat.Prime 733 := by norm_num
private theorem p1033 : Nat.Prime 1033 := by norm_num
private theorem p510931 : Nat.Prime 510931 :=
  verifiedPrime 510931 2 [2, 3, 3, 5, 7, 811] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p7,p811,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p173716541 : Nat.Prime 173716541 :=
  verifiedPrime 173716541 2 [2, 2, 5, 17, 510931] (by decide) (by decide)
    ⟨p2,p2,p5,p17,p510931,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p347433083 : Nat.Prime 347433083 :=
  verifiedPrime 347433083 2 [2, 173716541] (by decide) (by decide)
    ⟨p2,p173716541,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p15686603697451 : Nat.Prime 15686603697451 :=
  verifiedPrime 15686603697451 3 [2, 3, 5, 5, 7, 43, 347433083] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p7,p43,p347433083,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 := by norm_num
private theorem p1049 : Nat.Prime 1049 := by norm_num
private theorem p2437 : Nat.Prime 2437 := by norm_num
private theorem p7321 : Nat.Prime 7321 := by norm_num
private theorem p2368179743873 : Nat.Prime 2368179743873 :=
  verifiedPrime 2368179743873 3 [2, 2, 2, 2, 2, 2, 2, 17, 61, 2437, 7321] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p61,p2437,p7321,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 := by norm_num
private theorem p2221 : Nat.Prime 2221 := by norm_num
private theorem p15619 : Nat.Prime 15619 :=
  verifiedPrime 15619 7 [2, 3, 19, 137] (by decide) (by decide)
    ⟨p2,p3,p19,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4506937 : Nat.Prime 4506937 :=
  verifiedPrime 4506937 11 [2, 2, 2, 3, 7, 139, 193] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p7,p139,p193,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p9929 : Nat.Prime 9929 := by norm_num
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p748819 : Nat.Prime 748819 :=
  verifiedPrime 748819 3 [2, 3, 3, 3, 7, 7, 283] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p7,p283,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p577 : Nat.Prime 577 := by norm_num
private theorem p38737 : Nat.Prime 38737 :=
  verifiedPrime 38737 5 [2, 2, 2, 2, 3, 3, 269] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p269,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 := by norm_num
private theorem p28751 : Nat.Prime 28751 :=
  verifiedPrime 28751 14 [2, 5, 5, 5, 5, 23] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p5,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p487824887233 : Nat.Prime 487824887233 :=
  verifiedPrime 487824887233 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1091, 28751] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p1091,p28751,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 :=
  verifiedPrime 20988936657440586486151264256610222593863921 17 [2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 37, 73, 97, 109, 241, 257, 433, 577, 673, 38737, 487824887233] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p7,p13,p19,p37,p73,p97,p109,p241,p257,p433,p577,p673,p38737,p487824887233,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p11197 : Nat.Prime 11197 :=
  verifiedPrime 11197 2 [2, 2, 3, 3, 311] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p311,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p42751 : Nat.Prime 42751 :=
  verifiedPrime 42751 6 [2, 3, 3, 5, 5, 5, 19] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p5,p5,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p212480658612043 : Nat.Prime 212480658612043 :=
  verifiedPrime 212480658612043 5 [2, 3, 167, 443, 11197, 42751] (by decide) (by decide)
    ⟨p2,p3,p167,p443,p11197,p42751,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 := by norm_num
private theorem p4192399 : Nat.Prime 4192399 :=
  verifiedPrime 4192399 7 [2, 3, 3, 3, 3, 7, 3697] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p7,p3697,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 := by norm_num
private theorem p18717738334417 : Nat.Prime 18717738334417 :=
  verifiedPrime 18717738334417 5 [2, 2, 2, 2, 3, 3, 11, 19, 23, 131, 151, 1367] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p11,p19,p23,p131,p151,p1367,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 := by norm_num
private theorem p27361 : Nat.Prime 27361 :=
  verifiedPrime 27361 7 [2, 2, 2, 2, 2, 3, 3, 5, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  verifiedPrime 13681 22 [2, 2, 2, 2, 3, 3, 5, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 := by norm_num
private theorem p11161 : Nat.Prime 11161 :=
  verifiedPrime 11161 7 [2, 2, 2, 3, 3, 5, 31] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p15073 : Nat.Prime 15073 :=
  verifiedPrime 15073 5 [2, 2, 2, 2, 2, 3, 157] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 := by norm_num
private theorem p3769 : Nat.Prime 3769 := by norm_num
private theorem p12503 : Nat.Prime 12503 :=
  verifiedPrime 12503 5 [2, 7, 19, 47] (by decide) (by decide)
    ⟨p2,p7,p19,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p36558773 : Nat.Prime 36558773 :=
  verifiedPrime 36558773 2 [2, 2, 17, 43, 12503] (by decide) (by decide)
    ⟨p2,p2,p17,p43,p12503,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 := by norm_num
private theorem p916978591 : Nat.Prime 916978591 :=
  verifiedPrime 916978591 11 [2, 3, 3, 3, 5, 11, 59, 5233] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p11,p59,p5233,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p381364611866507317969 : Nat.Prime 381364611866507317969 :=
  verifiedPrime 381364611866507317969 11 [2, 2, 2, 2, 3, 3, 79, 36558773, 916978591] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p79,p36558773,p916978591,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 := by norm_num
private theorem p1511 : Nat.Prime 1511 := by norm_num
private theorem p3602561 : Nat.Prime 3602561 :=
  verifiedPrime 3602561 3 [2, 2, 2, 2, 2, 2, 2, 5, 13, 433] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p13,p433,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p1433 : Nat.Prime 1433 := by norm_num
private theorem p1733 : Nat.Prime 1733 := by norm_num
private theorem p55457 : Nat.Prime 55457 :=
  verifiedPrime 55457 3 [2, 2, 2, 2, 2, 1733] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p1733,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1441883 : Nat.Prime 1441883 :=
  verifiedPrime 1441883 2 [2, 13, 55457] (by decide) (by decide)
    ⟨p2,p13,p55457,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11281292593 : Nat.Prime 11281292593 :=
  verifiedPrime 11281292593 5 [2, 2, 2, 2, 3, 163, 1441883] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p163,p1441883,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13121 : Nat.Prime 13121 :=
  verifiedPrime 13121 7 [2, 2, 2, 2, 2, 2, 5, 41] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p997 : Nat.Prime 997 := by norm_num
private theorem p1163 : Nat.Prime 1163 := by norm_num
private theorem p2657 : Nat.Prime 2657 := by norm_num
private theorem p155377 : Nat.Prime 155377 :=
  verifiedPrime 155377 5 [2, 2, 2, 2, 3, 3, 13, 83] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p13,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 := by norm_num
private theorem p623531 : Nat.Prime 623531 :=
  verifiedPrime 623531 2 [2, 5, 23, 2711] (by decide) (by decide)
    ⟨p2,p5,p23,p2711,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1247063 : Nat.Prime 1247063 :=
  verifiedPrime 1247063 5 [2, 623531] (by decide) (by decide)
    ⟨p2,p623531,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13455809771 : Nat.Prime 13455809771 :=
  verifiedPrime 13455809771 6 [2, 5, 13, 83, 1247063] (by decide) (by decide)
    ⟨p2,p5,p13,p83,p1247063,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p4049 : Nat.Prime 4049 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p8963 : Nat.Prime 8963 := by norm_num
private theorem p19628971 : Nat.Prime 19628971 :=
  verifiedPrime 19628971 2 [2, 3, 5, 73, 8963] (by decide) (by decide)
    ⟨p2,p3,p5,p73,p8963,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2812085643403 : Nat.Prime 2812085643403 :=
  verifiedPrime 2812085643403 3 [2, 3, 3, 3, 7, 379, 19628971] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p379,p19628971,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11248342573613 : Nat.Prime 11248342573613 :=
  verifiedPrime 11248342573613 2 [2, 2, 2812085643403] (by decide) (by decide)
    ⟨p2,p2,p2812085643403,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  verifiedPrime 57912614113275649087721 6 [2, 2, 2, 5, 83, 383, 4049, 11248342573613] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p83,p383,p4049,p11248342573613,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  verifiedPrime 62357403192785191176690552862561408838653121833643 5 [2, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721] (by decide) (by decide)
    ⟨p2,p167,p499,p1163,p2657,p155377,p13455809771,p57912614113275649087721,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p101161 : Nat.Prime 101161 :=
  verifiedPrime 101161 13 [2, 2, 2, 3, 3, 5, 281] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 := by norm_num
private theorem p34693 : Nat.Prime 34693 :=
  verifiedPrime 34693 6 [2, 2, 3, 7, 7, 59] (by decide) (by decide)
    ⟨p2,p2,p3,p7,p7,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4651012967 : Nat.Prime 4651012967 :=
  verifiedPrime 4651012967 5 [2, 17, 3943, 34693] (by decide) (by decide)
    ⟨p2,p17,p3943,p34693,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4929910764223610387 : Nat.Prime 4929910764223610387 :=
  verifiedPrime 4929910764223610387 5 [2, 13, 13, 31, 101161, 4651012967] (by decide) (by decide)
    ⟨p2,p13,p13,p31,p101161,p4651012967,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 := by norm_num
private theorem p266837 : Nat.Prime 266837 :=
  verifiedPrime 266837 2 [2, 2, 19, 3511] (by decide) (by decide)
    ⟨p2,p2,p19,p3511,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3855260977 : Nat.Prime 3855260977 :=
  verifiedPrime 3855260977 5 [2, 2, 2, 2, 3, 7, 43, 266837] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p7,p43,p266837,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p86201 : Nat.Prime 86201 :=
  verifiedPrime 86201 3 [2, 2, 2, 5, 5, 431] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p5,p431,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p517207 : Nat.Prime 517207 :=
  verifiedPrime 517207 3 [2, 3, 86201] (by decide) (by decide)
    ⟨p2,p3,p86201,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p6277 : Nat.Prime 6277 := by norm_num
private theorem p47635010587 : Nat.Prime 47635010587 :=
  verifiedPrime 47635010587 3 [2, 3, 3, 173, 2437, 6277] (by decide) (by decide)
    ⟨p2,p3,p3,p173,p2437,p6277,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5304641 : Nat.Prime 5304641 :=
  verifiedPrime 5304641 3 [2, 2, 2, 2, 2, 2, 5, 11, 11, 137] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p11,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13099 : Nat.Prime 13099 :=
  verifiedPrime 13099 3 [2, 3, 37, 59] (by decide) (by decide)
    ⟨p2,p3,p37,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 := by norm_num
private theorem p773 : Nat.Prime 773 := by norm_num
private theorem p58745093521 : Nat.Prime 58745093521 :=
  verifiedPrime 58745093521 19 [2, 2, 2, 2, 3, 5, 29, 61, 179, 773] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p29,p61,p179,p773,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p4861 : Nat.Prime 4861 := by norm_num
private theorem p29167 : Nat.Prime 29167 :=
  verifiedPrime 29167 3 [2, 3, 4861] (by decide) (by decide)
    ⟨p2,p3,p4861,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p31675363 : Nat.Prime 31675363 :=
  verifiedPrime 31675363 3 [2, 3, 181, 29167] (by decide) (by decide)
    ⟨p2,p3,p181,p29167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 := by norm_num
private theorem p3299941 : Nat.Prime 3299941 :=
  verifiedPrime 3299941 2 [2, 2, 3, 3, 3, 3, 3, 5, 7, 97] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p3,p3,p5,p7,p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p43717618369 : Nat.Prime 43717618369 :=
  verifiedPrime 43717618369 7 [2, 2, 2, 2, 2, 2, 3, 3, 23, 3299941] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p23,p3299941,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p937 : Nat.Prime 937 := by norm_num
private theorem p1481 : Nat.Prime 1481 := by norm_num
private theorem p49477 : Nat.Prime 49477 :=
  verifiedPrime 49477 11 [2, 2, 3, 7, 19, 31] (by decide) (by decide)
    ⟨p2,p2,p3,p7,p19,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p23592342593 : Nat.Prime 23592342593 :=
  verifiedPrime 23592342593 3 [2, 2, 2, 2, 2, 2, 7, 13, 47, 79, 1091] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p7,p13,p47,p79,p1091,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 := by norm_num
private theorem p3739 : Nat.Prime 3739 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 := by norm_num
private theorem p420778751 : Nat.Prime 420778751 :=
  verifiedPrime 420778751 7 [2, 5, 5, 5, 5, 7, 19, 2531] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p5,p7,p19,p2531,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2216897 : Nat.Prime 2216897 :=
  verifiedPrime 2216897 3 [2, 2, 2, 2, 2, 2, 11, 47, 67] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p11,p47,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p17735177 : Nat.Prime 17735177 :=
  verifiedPrime 17735177 3 [2, 2, 2, 2216897] (by decide) (by decide)
    ⟨p2,p2,p2,p2216897,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p30327152671 : Nat.Prime 30327152671 :=
  verifiedPrime 30327152671 3 [2, 3, 3, 5, 19, 17735177] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p19,p17735177,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 := by norm_num
private theorem p59957 : Nat.Prime 59957 :=
  verifiedPrime 59957 2 [2, 2, 13, 1153] (by decide) (by decide)
    ⟨p2,p2,p13,p1153,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p983 : Nat.Prime 983 := by norm_num
private theorem p414991 : Nat.Prime 414991 :=
  verifiedPrime 414991 6 [2, 3, 3, 3, 5, 29, 53] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p5,p29,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2489947 : Nat.Prime 2489947 :=
  verifiedPrime 2489947 3 [2, 3, 414991] (by decide) (by decide)
    ⟨p2,p3,p414991,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p88114244437 : Nat.Prime 88114244437 :=
  verifiedPrime 88114244437 2 [2, 2, 3, 3, 983, 2489947] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p983,p2489947,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3011347479614249131 : Nat.Prime 3011347479614249131 :=
  verifiedPrime 3011347479614249131 11 [2, 3, 5, 19, 59957, 88114244437] (by decide) (by decide)
    ⟨p2,p3,p5,p19,p59957,p88114244437,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  verifiedPrime 1046183622564446793972631570534611069350392574077339085483 5 [2, 11, 31, 191, 2281, 174763, 524287, 420778751, 30327152671, 3011347479614249131] (by decide) (by decide)
    ⟨p2,p11,p31,p191,p2281,p174763,p524287,p420778751,p30327152671,p3011347479614249131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p769 : Nat.Prime 769 := by norm_num
private theorem p6563 : Nat.Prime 6563 := by norm_num
private theorem p1007441 : Nat.Prime 1007441 :=
  verifiedPrime 1007441 11 [2, 2, 2, 2, 5, 7, 7, 257] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p7,p7,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p197002597249 : Nat.Prime 197002597249 :=
  verifiedPrime 197002597249 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 59, 197, 14713] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p59,p197,p14713,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 := by norm_num
private theorem p20857 : Nat.Prime 20857 :=
  verifiedPrime 20857 10 [2, 2, 2, 3, 11, 79] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p11,p79,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p153649 : Nat.Prime 153649 :=
  verifiedPrime 153649 7 [2, 2, 2, 2, 3, 3, 11, 97] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p11,p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p599479 : Nat.Prime 599479 :=
  verifiedPrime 599479 6 [2, 3, 11, 31, 293] (by decide) (by decide)
    ⟨p2,p3,p11,p31,p293,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p757 : Nat.Prime 757 := by norm_num
private theorem p1451 : Nat.Prime 1451 := by norm_num
private theorem p220553 : Nat.Prime 220553 :=
  verifiedPrime 220553 3 [2, 2, 2, 19, 1451] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p1451,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p33057806959 : Nat.Prime 33057806959 :=
  verifiedPrime 33057806959 3 [2, 3, 3, 11, 757, 220553] (by decide) (by decide)
    ⟨p2,p3,p3,p11,p757,p220553,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p29527 : Nat.Prime 29527 :=
  verifiedPrime 29527 3 [2, 3, 7, 19, 37] (by decide) (by decide)
    ⟨p2,p3,p7,p19,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p81197 : Nat.Prime 81197 :=
  verifiedPrime 81197 2 [2, 2, 53, 383] (by decide) (by decide)
    ⟨p2,p2,p53,p383,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p71925114571 : Nat.Prime 71925114571 :=
  verifiedPrime 71925114571 2 [2, 3, 5, 29527, 81197] (by decide) (by decide)
    ⟨p2,p3,p5,p29527,p81197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p242099935645987 : Nat.Prime 242099935645987 :=
  verifiedPrime 242099935645987 3 [2, 3, 3, 11, 17, 71925114571] (by decide) (by decide)
    ⟨p2,p3,p3,p11,p17,p71925114571,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  verifiedPrime 267823007376498379256993682056860433753700498963798805883563 3 [2, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p19,p23,p67,p73,p89,p199,p683,p5347,p20857,p153649,p599479,p33057806959,p242099935645987,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 := by norm_num
private theorem p82471201 : Nat.Prime 82471201 :=
  verifiedPrime 82471201 11 [2, 2, 2, 2, 2, 3, 5, 5, 7, 4909] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p7,p4909,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 := by norm_num
private theorem p809 : Nat.Prime 809 := by norm_num
private theorem p41201 : Nat.Prime 41201 :=
  verifiedPrime 41201 3 [2, 2, 2, 2, 5, 5, 103] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p5,p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p709 : Nat.Prime 709 := by norm_num
private theorem p10487 : Nat.Prime 10487 :=
  verifiedPrime 10487 5 [2, 7, 7, 107] (by decide) (by decide)
    ⟨p2,p7,p7,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p18558466369 : Nat.Prime 18558466369 :=
  verifiedPrime 18558466369 37 [2, 2, 2, 2, 2, 2, 3, 13, 709, 10487] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p709,p10487,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 := by norm_num
private theorem p9878177 : Nat.Prime 9878177 :=
  verifiedPrime 9878177 3 [2, 2, 2, 2, 2, 7, 11, 19, 211] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p7,p11,p19,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 := by norm_num
private theorem p1692645313 : Nat.Prime 1692645313 :=
  verifiedPrime 1692645313 11 [2, 2, 2, 2, 2, 2, 3, 41, 53, 4057] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p41,p53,p4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p846322657 : Nat.Prime 846322657 :=
  verifiedPrime 846322657 5 [2, 2, 2, 2, 2, 3, 41, 53, 4057] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p41,p53,p4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p423161329 : Nat.Prime 423161329 :=
  verifiedPrime 423161329 11 [2, 2, 2, 2, 3, 41, 53, 4057] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p41,p53,p4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p17467 : Nat.Prime 17467 :=
  verifiedPrime 17467 3 [2, 3, 41, 71] (by decide) (by decide)
    ⟨p2,p3,p41,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p843589 : Nat.Prime 843589 :=
  verifiedPrime 843589 6 [2, 2, 3, 3, 3, 73, 107] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p73,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p9084611 : Nat.Prime 9084611 :=
  verifiedPrime 9084611 6 [2, 5, 37, 43, 571] (by decide) (by decide)
    ⟨p2,p5,p37,p43,p571,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p24421 : Nat.Prime 24421 :=
  verifiedPrime 24421 7 [2, 2, 3, 5, 11, 37] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p12211 : Nat.Prime 12211 :=
  verifiedPrime 12211 2 [2, 3, 5, 11, 37] (by decide) (by decide)
    ⟨p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 := by norm_num
private theorem p16233337 : Nat.Prime 16233337 :=
  verifiedPrime 16233337 5 [2, 2, 2, 3, 3, 7, 31, 1039] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p7,p31,p1039,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 := by norm_num
private theorem p4799 : Nat.Prime 4799 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p7297 : Nat.Prime 7297 := by norm_num
private theorem p1438370047 : Nat.Prime 1438370047 :=
  verifiedPrime 1438370047 3 [2, 3, 3, 47, 233, 7297] (by decide) (by decide)
    ⟨p2,p3,p3,p47,p233,p7297,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9070197542196643 : Nat.Prime 9070197542196643 :=
  verifiedPrime 9070197542196643 3 [2, 3, 3, 73, 4799, 1438370047] (by decide) (by decide)
    ⟨p2,p3,p3,p73,p4799,p1438370047,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p109121 : Nat.Prime 109121 :=
  verifiedPrime 109121 3 [2, 2, 2, 2, 2, 2, 5, 11, 31] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 := by norm_num
private theorem p3109 : Nat.Prime 3109 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p335567 : Nat.Prime 335567 :=
  verifiedPrime 335567 5 [2, 7, 11, 2179] (by decide) (by decide)
    ⟨p2,p7,p11,p2179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p219256122131 : Nat.Prime 219256122131 :=
  verifiedPrime 219256122131 6 [2, 5, 223, 293, 335567] (by decide) (by decide)
    ⟨p2,p5,p223,p293,p335567,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  verifiedPrime 20399 7 [2, 7, 31, 47] (by decide) (by decide)
    ⟨p2,p7,p31,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2030149279 : Nat.Prime 2030149279 :=
  verifiedPrime 2030149279 3 [2, 3, 3, 3, 19, 97, 20399] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p19,p97,p20399,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p58309 : Nat.Prime 58309 :=
  verifiedPrime 58309 6 [2, 2, 3, 43, 113] (by decide) (by decide)
    ⟨p2,p2,p3,p43,p113,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p297371 : Nat.Prime 297371 :=
  verifiedPrime 297371 6 [2, 5, 131, 227] (by decide) (by decide)
    ⟨p2,p5,p131,p227,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p24781 : Nat.Prime 24781 :=
  verifiedPrime 24781 2 [2, 2, 3, 5, 7, 59] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p7,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  verifiedPrime 12391 26 [2, 3, 5, 7, 59] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p40949 : Nat.Prime 40949 :=
  verifiedPrime 40949 2 [2, 2, 29, 353] (by decide) (by decide)
    ⟨p2,p2,p29,p353,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p18754643 : Nat.Prime 18754643 :=
  verifiedPrime 18754643 5 [2, 229, 40949] (by decide) (by decide)
    ⟨p2,p229,p40949,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 := by norm_num
private theorem p1562887 : Nat.Prime 1562887 :=
  verifiedPrime 1562887 3 [2, 3, 3, 13, 6679] (by decide) (by decide)
    ⟨p2,p3,p3,p13,p6679,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p929 : Nat.Prime 929 := by norm_num
private theorem p5569 : Nat.Prime 5569 := by norm_num
private theorem p27961 : Nat.Prime 27961 :=
  verifiedPrime 27961 13 [2, 2, 2, 3, 5, 233] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p233,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 := by norm_num
private theorem p11329 : Nat.Prime 11329 :=
  verifiedPrime 11329 7 [2, 2, 2, 2, 2, 2, 3, 59] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 := by norm_num
private theorem p13664473 : Nat.Prime 13664473 :=
  verifiedPrime 13664473 5 [2, 2, 2, 3, 79, 7207] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p79,p7207,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6832237 : Nat.Prime 6832237 :=
  verifiedPrime 6832237 2 [2, 2, 3, 79, 7207] (by decide) (by decide)
    ⟨p2,p2,p3,p79,p7207,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p180497 : Nat.Prime 180497 :=
  verifiedPrime 180497 3 [2, 2, 2, 2, 29, 389] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p29,p389,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 := by norm_num
private theorem p4429037 : Nat.Prime 4429037 :=
  verifiedPrime 4429037 2 [2, 2, 163, 6793] (by decide) (by decide)
    ⟨p2,p2,p163,p6793,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p79722667 : Nat.Prime 79722667 :=
  verifiedPrime 79722667 3 [2, 3, 3, 4429037] (by decide) (by decide)
    ⟨p2,p3,p3,p4429037,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p797226671 : Nat.Prime 797226671 :=
  verifiedPrime 797226671 13 [2, 5, 79722667] (by decide) (by decide)
    ⟨p2,p5,p79722667,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p842118471607630086011 : Nat.Prime 842118471607630086011 :=
  verifiedPrime 842118471607630086011 2 [2, 5, 599, 977, 180497, 797226671] (by decide) (by decide)
    ⟨p2,p5,p599,p977,p180497,p797226671,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p32605142983704221670173899 : Nat.Prime 32605142983704221670173899 :=
  verifiedPrime 32605142983704221670173899 3 [2, 3, 3, 3, 3, 239, 842118471607630086011] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p239,p842118471607630086011,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p71287 : Nat.Prime 71287 :=
  verifiedPrime 71287 3 [2, 3, 109, 109] (by decide) (by decide)
    ⟨p2,p3,p109,p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p10411181203 : Nat.Prime 10411181203 :=
  verifiedPrime 10411181203 3 [2, 3, 101, 241, 71287] (by decide) (by decide)
    ⟨p2,p3,p101,p241,p71287,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p839 : Nat.Prime 839 := by norm_num
private theorem p258521 : Nat.Prime 258521 :=
  verifiedPrime 258521 11 [2, 2, 2, 5, 23, 281] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p23,p281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p517043 : Nat.Prime 517043 :=
  verifiedPrime 517043 2 [2, 258521] (by decide) (by decide)
    ⟨p2,p258521,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3102259 : Nat.Prime 3102259 :=
  verifiedPrime 3102259 2 [2, 3, 517043] (by decide) (by decide)
    ⟨p2,p3,p517043,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 := by norm_num
private theorem p1459 : Nat.Prime 1459 := by norm_num
private theorem p37831175201 : Nat.Prime 37831175201 :=
  verifiedPrime 37831175201 3 [2, 2, 2, 2, 2, 5, 5, 7, 7, 13, 61, 1217] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p5,p7,p7,p13,p61,p1217,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 := by norm_num
private theorem p207481 : Nat.Prime 207481 :=
  verifiedPrime 207481 31 [2, 2, 2, 3, 5, 7, 13, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p7,p13,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p9431 : Nat.Prime 9431 := by norm_num
private theorem p8929 : Nat.Prime 8929 := by norm_num
private theorem p238451 : Nat.Prime 238451 :=
  verifiedPrime 238451 6 [2, 5, 5, 19, 251] (by decide) (by decide)
    ⟨p2,p5,p5,p19,p251,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p641 : Nat.Prime 641 := by norm_num


private theorem excl0 {P : Finset ℕ} (h : Rules 0 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.two S sub (by decide +kernel)

private theorem excl1 {P : Finset ℕ} (h : Rules 1 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.two S sub (by decide +kernel)

private theorem excl2 {P : Finset ℕ} (h : Rules 2 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.two S sub (by decide +kernel)

private theorem excl3 {P : Finset ℕ} (h : Rules 3 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  let S : Finset ℕ := {547,137}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.two S sub (by decide +kernel)

private theorem excl4 {P : Finset ℕ} (h : Rules 4 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  let S : Finset ℕ := {547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.two S sub (by decide +kernel)

private theorem excl5 {P : Finset ℕ} (h : Rules 5 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  let S : Finset ℕ := {547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.two S sub (by decide +kernel)

private theorem excl6 {P : Finset ℕ} (h : Rules 6 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  let S : Finset ℕ := {547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.two S sub (by decide +kernel)

private theorem excl7 {P : Finset ℕ} (h : Rules 7 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  let S : Finset ℕ := {43,547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.two S sub (by decide +kernel)

private theorem excl8 {P : Finset ℕ} (h : Rules 8 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 257 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  let S : Finset ℕ := {257,43,547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.two S sub (by decide +kernel)

private theorem excl9 {P : Finset ℕ} (h : Rules 9 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 5∈P := h.next 5 p5 (by decide) 19 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  let S : Finset ℕ := {19,5,547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.two S sub (by decide +kernel)

private theorem excl10 {P : Finset ℕ} (h : Rules 10 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl11 {P : Finset ℕ} (h : Rules 11 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  have z4 : 19∈P := h.next 19 p19 (by decide) 683 z3 (by decide +kernel)
  have z5 : 5∈P := h.next 5 p5 (by decide) 19 z4 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,683,19,5}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.two S sub (by decide +kernel)

private theorem excl12 {P : Finset ℕ} (h : Rules 12 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl13 {P : Finset ℕ} (h : Rules 13 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 2731∈P := h.initial 2731 p2731 (by decide) (by decide +kernel)
  have z4 : 683∈P := h.next 683 p683 (by decide) 2731 z3 (by decide +kernel)
  have z5 : 19∈P := h.next 19 p19 (by decide) 683 z4 (by decide +kernel)
  have z6 : 5∈P := h.next 5 p5 (by decide) 19 z5 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,2731,683,19,5}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.two S sub (by decide +kernel)

private theorem excl14 {P : Finset ℕ} (h : Rules 14 P) : False := by
  have z0 : 29∈P := h.initial 29 p29 (by decide) (by decide +kernel)
  let S : Finset ℕ := {29}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl15 {P : Finset ℕ} (h : Rules 15 P) : False := by
  have z0 : 11∈P := h.initial 11 p11 (by decide) (by decide +kernel)
  have z1 : 331∈P := h.initial 331 p331 (by decide) (by decide +kernel)
  have z2 : 83∈P := h.next 83 p83 (by decide) 331 z1 (by decide +kernel)
  have z3 : 7∈P := h.next 7 p7 (by decide) 83 z2 (by decide +kernel)
  have z4 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z5 : 137∈P := h.next 137 p137 (by decide) 547 z4 (by decide +kernel)
  have z6 : 23∈P := h.next 23 p23 (by decide) 137 z5 (by decide +kernel)
  let S : Finset ℕ := {11,331,83,7,547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.two S sub (by decide +kernel)

private theorem excl16 {P : Finset ℕ} (h : Rules 16 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 65537∈P := h.initial 65537 p65537 (by decide) (by decide +kernel)
  have z4 : 11∈P := h.next 11 p11 (by decide) 65537 z3 (by decide +kernel)
  have z5 : 331∈P := h.next 331 p331 (by decide) 65537 z3 (by decide +kernel)
  have z6 : 83∈P := h.next 83 p83 (by decide) 331 z5 (by decide +kernel)
  have z7 : 7∈P := h.next 7 p7 (by decide) 83 z6 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,65537,11,331,83,7}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.two S sub (by decide +kernel)

private theorem excl17 {P : Finset ℕ} (h : Rules 17 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 43691∈P := h.initial 43691 p43691 (by decide) (by decide +kernel)
  have z4 : 11∈P := h.next 11 p11 (by decide) 43691 z3 (by decide +kernel)
  have z5 : 331∈P := h.next 331 p331 (by decide) 43691 z3 (by decide +kernel)
  have z6 : 83∈P := h.next 83 p83 (by decide) 331 z5 (by decide +kernel)
  have z7 : 7∈P := h.next 7 p7 (by decide) 83 z6 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,43691,11,331,83,7}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.two S sub (by decide +kernel)

private theorem excl18 {P : Finset ℕ} (h : Rules 18 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl19 {P : Finset ℕ} (h : Rules 19 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 174763∈P := h.initial 174763 p174763 (by decide) (by decide +kernel)
  have z4 : 43691∈P := h.next 43691 p43691 (by decide) 174763 z3 (by decide +kernel)
  have z5 : 11∈P := h.next 11 p11 (by decide) 43691 z4 (by decide +kernel)
  have z6 : 331∈P := h.next 331 p331 (by decide) 43691 z4 (by decide +kernel)
  have z7 : 83∈P := h.next 83 p83 (by decide) 331 z6 (by decide +kernel)
  have z8 : 7∈P := h.next 7 p7 (by decide) 83 z7 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,174763,43691,11,331,83,7}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.two S sub (by decide +kernel)

private theorem excl20 {P : Finset ℕ} (h : Rules 20 P) : False := by
  have z0 : 61681∈P := h.initial 61681 p61681 (by decide) (by decide +kernel)
  have z1 : 30841∈P := h.next 30841 p30841 (by decide) 61681 z0 (by decide +kernel)
  have z2 : 2203∈P := h.next 2203 p2203 (by decide) 30841 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 2203 z2 (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 2203 z2 (by decide +kernel)
  let S : Finset ℕ := {61681,30841,2203,19,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl21 {P : Finset ℕ} (h : Rules 21 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  have z1 : 11∈P := h.next 11 p11 (by decide) 43 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  have z5 : 5419∈P := h.initial 5419 p5419 (by decide) (by decide +kernel)
  have z6 : 5∈P := h.next 5 p5 (by decide) 5419 z5 (by decide +kernel)
  have z7 : 271∈P := h.next 271 p271 (by decide) 5419 z5 (by decide +kernel)
  have z8 : 17∈P := h.next 17 p17 (by decide) 271 z7 (by decide +kernel)
  let S : Finset ℕ := {43,11,547,137,23,5419,5,271,17}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.three S sub (by decide +kernel)

private theorem excl22 {P : Finset ℕ} (h : Rules 22 P) : False := by
  have z0 : 397∈P := h.initial 397 p397 (by decide) (by decide +kernel)
  have z1 : 199∈P := h.next 199 p199 (by decide) 397 z0 (by decide +kernel)
  let S : Finset ℕ := {397,199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl23 {P : Finset ℕ} (h : Rules 23 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 2796203∈P := h.initial 2796203 p2796203 (by decide) (by decide +kernel)
  have z4 : 43∈P := h.next 43 p43 (by decide) 2796203 z3 (by decide +kernel)
  have z5 : 11∈P := h.next 11 p11 (by decide) 43 z4 (by decide +kernel)
  have z6 : 5419∈P := h.next 5419 p5419 (by decide) 2796203 z3 (by decide +kernel)
  have z7 : 5∈P := h.next 5 p5 (by decide) 5419 z6 (by decide +kernel)
  have z8 : 271∈P := h.next 271 p271 (by decide) 5419 z6 (by decide +kernel)
  have z9 : 17∈P := h.next 17 p17 (by decide) 271 z8 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,2796203,43,11,5419,5,271,17}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.insert_subset z8 (Finset.singleton_subset_iff.mpr z9))))))))))
  exact h.three S sub (by decide +kernel)

private theorem excl24 {P : Finset ℕ} (h : Rules 24 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl25 {P : Finset ℕ} (h : Rules 25 P) : False := by
  have z0 : 4051∈P := h.initial 4051 p4051 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z0 (by decide +kernel)
  let S : Finset ℕ := {4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl26 {P : Finset ℕ} (h : Rules 26 P) : False := by
  have z0 : 1613∈P := h.initial 1613 p1613 (by decide) (by decide +kernel)
  have z1 : 269∈P := h.next 269 p269 (by decide) 1613 z0 (by decide +kernel)
  let S : Finset ℕ := {1613,269}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl27 {P : Finset ℕ} (h : Rules 27 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 87211∈P := h.initial 87211 p87211 (by decide) (by decide +kernel)
  have z2 : 21803∈P := h.next 21803 p21803 (by decide) 87211 z1 (by decide +kernel)
  have z3 : 79∈P := h.next 79 p79 (by decide) 21803 z2 (by decide +kernel)
  let S : Finset ℕ := {19,87211,21803,79}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl28 {P : Finset ℕ} (h : Rules 28 P) : False := by
  have z0 : 15790321∈P := h.initial 15790321 p15790321 (by decide) (by decide +kernel)
  have z1 : 5801∈P := h.next 5801 p5801 (by decide) 15790321 z0 (by decide +kernel)
  have z2 : 967∈P := h.next 967 p967 (by decide) 5801 z1 (by decide +kernel)
  let S : Finset ℕ := {15790321,5801,967}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl29 {P : Finset ℕ} (h : Rules 29 P) : False := by
  have z0 : 59∈P := h.initial 59 p59 (by decide) (by decide +kernel)
  have z1 : 3033169∈P := h.initial 3033169 p3033169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl30 {P : Finset ℕ} (h : Rules 30 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl31 {P : Finset ℕ} (h : Rules 31 P) : False := by
  have z0 : 715827883∈P := h.initial 715827883 p715827883 (by decide) (by decide +kernel)
  have z1 : 59∈P := h.next 59 p59 (by decide) 715827883 z0 (by decide +kernel)
  have z2 : 3033169∈P := h.next 3033169 p3033169 (by decide) 715827883 z0 (by decide +kernel)
  let S : Finset ℕ := {715827883,59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl32 {P : Finset ℕ} (h : Rules 32 P) : False := by
  have z0 : 6700417∈P := h.initial 6700417 p6700417 (by decide) (by decide +kernel)
  have z1 : 3350209∈P := h.next 3350209 p3350209 (by decide) 6700417 z0 (by decide +kernel)
  have z2 : 335021∈P := h.next 335021 p335021 (by decide) 3350209 z1 (by decide +kernel)
  have z3 : 55837∈P := h.next 55837 p55837 (by decide) 335021 z2 (by decide +kernel)
  have z4 : 27919∈P := h.next 27919 p27919 (by decide) 55837 z3 (by decide +kernel)
  let S : Finset ℕ := {6700417,3350209,335021,55837,27919}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl33 {P : Finset ℕ} (h : Rules 33 P) : False := by
  have z0 : 67∈P := h.initial 67 p67 (by decide) (by decide +kernel)
  have z1 : 17∈P := h.next 17 p17 (by decide) 67 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  have z5 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  let S : Finset ℕ := {67,17,547,137,23,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.three S sub (by decide +kernel)

private theorem excl34 {P : Finset ℕ} (h : Rules 34 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 137 p137 (by decide) S sub (by decide +kernel)

private theorem excl35 {P : Finset ℕ} (h : Rules 35 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl36 {P : Finset ℕ} (h : Rules 36 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl37 {P : Finset ℕ} (h : Rules 37 P) : False := by
  have z0 : 1777∈P := h.initial 1777 p1777 (by decide) (by decide +kernel)
  have z1 : 25781083∈P := h.initial 25781083 p25781083 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1777,25781083}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl38 {P : Finset ℕ} (h : Rules 38 P) : False := by
  have z0 : 229∈P := h.initial 229 p229 (by decide) (by decide +kernel)
  let S : Finset ℕ := {229}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl39 {P : Finset ℕ} (h : Rules 39 P) : False := by
  have z0 : 2731∈P := h.initial 2731 p2731 (by decide) (by decide +kernel)
  have z1 : 683∈P := h.next 683 p683 (by decide) 2731 z0 (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 683 z1 (by decide +kernel)
  have z3 : 22366891∈P := h.initial 22366891 p22366891 (by decide) (by decide +kernel)
  have z4 : 10039∈P := h.next 10039 p10039 (by decide) 22366891 z3 (by decide +kernel)
  let S : Finset ℕ := {2731,683,19,22366891,10039}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl40 {P : Finset ℕ} (h : Rules 40 P) : False := by
  have z0 : 4278255361∈P := h.initial 4278255361 p4278255361 (by decide) (by decide +kernel)
  have z1 : 2139127681∈P := h.next 2139127681 p2139127681 (by decide) 4278255361 z0 (by decide +kernel)
  have z2 : 101∈P := h.next 101 p101 (by decide) 2139127681 z1 (by decide +kernel)
  have z3 : 10589741∈P := h.next 10589741 p10589741 (by decide) 2139127681 z1 (by decide +kernel)
  let S : Finset ℕ := {4278255361,2139127681,101,10589741}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl41 {P : Finset ℕ} (h : Rules 41 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 8831418697∈P := h.initial 8831418697 p8831418697 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,8831418697}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl42 {P : Finset ℕ} (h : Rules 42 P) : False := by
  have z0 : 1429∈P := h.initial 1429 p1429 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1429}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl43 {P : Finset ℕ} (h : Rules 43 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 2932031007403∈P := h.initial 2932031007403 p2932031007403 (by decide) (by decide +kernel)
  have z3 : 8831418697∈P := h.next 8831418697 p8831418697 (by decide) 2932031007403 z2 (by decide +kernel)
  let S : Finset ℕ := {547,137,2932031007403,8831418697}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl44 {P : Finset ℕ} (h : Rules 44 P) : False := by
  have z0 : 2931542417∈P := h.initial 2931542417 p2931542417 (by decide) (by decide +kernel)
  have z1 : 367∈P := h.next 367 p367 (by decide) 2931542417 z0 (by decide +kernel)
  let S : Finset ℕ := {2931542417,367}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl45 {P : Finset ℕ} (h : Rules 45 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 18837001∈P := h.initial 18837001 p18837001 (by decide) (by decide +kernel)
  have z2 : 139∈P := h.next 139 p139 (by decide) 18837001 z1 (by decide +kernel)
  let S : Finset ℕ := {19,18837001,139}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl46 {P : Finset ℕ} (h : Rules 46 P) : False := by
  have z0 : 1013∈P := h.initial 1013 p1013 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1013}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl47 {P : Finset ℕ} (h : Rules 47 P) : False := by
  have z0 : 165768537521∈P := h.initial 165768537521 p165768537521 (by decide) (by decide +kernel)
  let S : Finset ℕ := {165768537521}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl48 {P : Finset ℕ} (h : Rules 48 P) : False := by
  have z0 : 193∈P := h.initial 193 p193 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 193 z0 (by decide +kernel)
  let S : Finset ℕ := {193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl49 {P : Finset ℕ} (h : Rules 49 P) : False := by
  have z0 : 4363953127297∈P := h.initial 4363953127297 p4363953127297 (by decide) (by decide +kernel)
  let S : Finset ℕ := {4363953127297}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl50 {P : Finset ℕ} (h : Rules 50 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl51 {P : Finset ℕ} (h : Rules 51 P) : False := by
  have z0 : 2857∈P := h.initial 2857 p2857 (by decide) (by decide +kernel)
  have z1 : 1429∈P := h.next 1429 p1429 (by decide) 2857 z0 (by decide +kernel)
  have z2 : 6529∈P := h.initial 6529 p6529 (by decide) (by decide +kernel)
  let S : Finset ℕ := {2857,1429,6529}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl52 {P : Finset ℕ} (h : Rules 52 P) : False := by
  have z0 : 858001∈P := h.initial 858001 p858001 (by decide) (by decide +kernel)
  have z1 : 337∈P := h.next 337 p337 (by decide) 858001 z0 (by decide +kernel)
  let S : Finset ℕ := {858001,337}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl53 {P : Finset ℕ} (h : Rules 53 P) : False := by
  have z0 : 107∈P := h.initial 107 p107 (by decide) (by decide +kernel)
  have z1 : 28059810762433∈P := h.initial 28059810762433 p28059810762433 (by decide) (by decide +kernel)
  have z2 : 11∈P := h.next 11 p11 (by decide) 28059810762433 z1 (by decide +kernel)
  have z3 : 1275445943747∈P := h.next 1275445943747 p1275445943747 (by decide) 28059810762433 z1 (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 1275445943747 z3 (by decide +kernel)
  let S : Finset ℕ := {107,28059810762433,11,1275445943747,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem excl54 {P : Finset ℕ} (h : Rules 54 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl55 {P : Finset ℕ} (h : Rules 55 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl56 {P : Finset ℕ} (h : Rules 56 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 5153∈P := h.initial 5153 p5153 (by decide) (by decide +kernel)
  have z2 : 859∈P := h.next 859 p859 (by decide) 5153 z1 (by decide +kernel)
  let S : Finset ℕ := {257,5153,859}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 43 p43 (by decide) S sub (by decide +kernel)

private theorem excl57 {P : Finset ℕ} (h : Rules 57 P) : False := by
  have z0 : 160465489∈P := h.initial 160465489 p160465489 (by decide) (by decide +kernel)
  have z1 : 48479∈P := h.next 48479 p48479 (by decide) 160465489 z0 (by decide +kernel)
  let S : Finset ℕ := {160465489,48479}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl58 {P : Finset ℕ} (h : Rules 58 P) : False := by
  have z0 : 107367629∈P := h.initial 107367629 p107367629 (by decide) (by decide +kernel)
  let S : Finset ℕ := {107367629}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl59 {P : Finset ℕ} (h : Rules 59 P) : False := by
  have z0 : 37171∈P := h.initial 37171 p37171 (by decide) (by decide +kernel)
  have z1 : 9293∈P := h.next 9293 p9293 (by decide) 37171 z0 (by decide +kernel)
  have z2 : 1549∈P := h.next 1549 p1549 (by decide) 9293 z1 (by decide +kernel)
  let S : Finset ℕ := {37171,9293,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl60 {P : Finset ℕ} (h : Rules 60 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl61 {P : Finset ℕ} (h : Rules 61 P) : False := by
  have z0 : 768614336404564651∈P := h.initial 768614336404564651 p768614336404564651 (by decide) (by decide +kernel)
  have z1 : 37171∈P := h.next 37171 p37171 (by decide) 768614336404564651 z0 (by decide +kernel)
  have z2 : 9293∈P := h.next 9293 p9293 (by decide) 37171 z1 (by decide +kernel)
  have z3 : 1549∈P := h.next 1549 p1549 (by decide) 9293 z2 (by decide +kernel)
  let S : Finset ℕ := {768614336404564651,37171,9293,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl62 {P : Finset ℕ} (h : Rules 62 P) : False := by
  have z0 : 5581∈P := h.initial 5581 p5581 (by decide) (by decide +kernel)
  have z1 : 2791∈P := h.next 2791 p2791 (by decide) 5581 z0 (by decide +kernel)
  have z2 : 349∈P := h.next 349 p349 (by decide) 2791 z1 (by decide +kernel)
  let S : Finset ℕ := {5581,2791,349}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl63 {P : Finset ℕ} (h : Rules 63 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 5419∈P := h.initial 5419 p5419 (by decide) (by decide +kernel)
  let S : Finset ℕ := {19,5419}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl64 {P : Finset ℕ} (h : Rules 64 P) : False := by
  have z0 : 274177∈P := h.initial 274177 p274177 (by decide) (by decide +kernel)
  have z1 : 137089∈P := h.next 137089 p137089 (by decide) 274177 z0 (by decide +kernel)
  have z2 : 13709∈P := h.next 13709 p13709 (by decide) 137089 z1 (by decide +kernel)
  let S : Finset ℕ := {274177,137089,13709}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl65 {P : Finset ℕ} (h : Rules 65 P) : False := by
  have z0 : 131∈P := h.initial 131 p131 (by decide) (by decide +kernel)
  let S : Finset ℕ := {131}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl66 {P : Finset ℕ} (h : Rules 66 P) : False := by
  have z0 : 397∈P := h.initial 397 p397 (by decide) (by decide +kernel)
  have z1 : 199∈P := h.next 199 p199 (by decide) 397 z0 (by decide +kernel)
  let S : Finset ℕ := {397,199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl67 {P : Finset ℕ} (h : Rules 67 P) : False := by
  have z0 : 6713103182899∈P := h.initial 6713103182899 p6713103182899 (by decide) (by decide +kernel)
  let S : Finset ℕ := {6713103182899}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl68 {P : Finset ℕ} (h : Rules 68 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl69 {P : Finset ℕ} (h : Rules 69 P) : False := by
  have z0 : 139∈P := h.initial 139 p139 (by decide) (by decide +kernel)
  have z1 : 2796203∈P := h.initial 2796203 p2796203 (by decide) (by decide +kernel)
  have z2 : 5419∈P := h.next 5419 p5419 (by decide) 2796203 z1 (by decide +kernel)
  let S : Finset ℕ := {139,2796203,5419}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl70 {P : Finset ℕ} (h : Rules 70 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl71 {P : Finset ℕ} (h : Rules 71 P) : False := by
  have z0 : 56409643∈P := h.initial 56409643 p56409643 (by decide) (by decide +kernel)
  have z1 : 14102411∈P := h.next 14102411 p14102411 (by decide) 56409643 z0 (by decide +kernel)
  have z2 : 131∈P := h.next 131 p131 (by decide) 14102411 z1 (by decide +kernel)
  have z3 : 8971∈P := h.next 8971 p8971 (by decide) 14102411 z1 (by decide +kernel)
  have z4 : 2243∈P := h.next 2243 p2243 (by decide) 8971 z3 (by decide +kernel)
  let S : Finset ℕ := {56409643,14102411,131,8971,2243}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl72 {P : Finset ℕ} (h : Rules 72 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl73 {P : Finset ℕ} (h : Rules 73 P) : False := by
  have z0 : 1753∈P := h.initial 1753 p1753 (by decide) (by decide +kernel)
  have z1 : 877∈P := h.next 877 p877 (by decide) 1753 z0 (by decide +kernel)
  have z2 : 439∈P := h.next 439 p439 (by decide) 877 z1 (by decide +kernel)
  have z3 : 1795918038741070627∈P := h.initial 1795918038741070627 p1795918038741070627 (by decide) (by decide +kernel)
  have z4 : 448979509685267657∈P := h.next 448979509685267657 p448979509685267657 (by decide) 1795918038741070627 z3 (by decide +kernel)
  have z5 : 24943306093625981∈P := h.next 24943306093625981 p24943306093625981 (by decide) 448979509685267657 z4 (by decide +kernel)
  have z6 : 151∈P := h.next 151 p151 (by decide) 24943306093625981 z5 (by decide +kernel)
  have z7 : 19∈P := h.next 19 p19 (by decide) 151 z6 (by decide +kernel)
  let S : Finset ℕ := {1753,877,439,1795918038741070627,448979509685267657,24943306093625981,151,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl74 {P : Finset ℕ} (h : Rules 74 P) : False := by
  have z0 : 149∈P := h.initial 149 p149 (by decide) (by decide +kernel)
  let S : Finset ℕ := {149}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl75 {P : Finset ℕ} (h : Rules 75 P) : False := by
  have z0 : 4051∈P := h.initial 4051 p4051 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z0 (by decide +kernel)
  let S : Finset ℕ := {4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl76 {P : Finset ℕ} (h : Rules 76 P) : False := by
  have z0 : 1217∈P := h.initial 1217 p1217 (by decide) (by decide +kernel)
  have z1 : 29∈P := h.next 29 p29 (by decide) 1217 z0 (by decide +kernel)
  have z2 : 148961∈P := h.initial 148961 p148961 (by decide) (by decide +kernel)
  have z3 : 37∈P := h.next 37 p37 (by decide) 148961 z2 (by decide +kernel)
  have z4 : 19∈P := h.next 19 p19 (by decide) 37 z3 (by decide +kernel)
  let S : Finset ℕ := {1217,29,148961,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl77 {P : Finset ℕ} (h : Rules 77 P) : False := by
  have z0 : 617∈P := h.initial 617 p617 (by decide) (by decide +kernel)
  have z1 : 103∈P := h.next 103 p103 (by decide) 617 z0 (by decide +kernel)
  have z2 : 78233∈P := h.initial 78233 p78233 (by decide) (by decide +kernel)
  let S : Finset ℕ := {617,103,78233}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl78 {P : Finset ℕ} (h : Rules 78 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl79 {P : Finset ℕ} (h : Rules 79 P) : False := by
  have z0 : 201487636602438195784363∈P := h.initial 201487636602438195784363 p201487636602438195784363 (by decide) (by decide +kernel)
  have z1 : 617∈P := h.next 617 p617 (by decide) 201487636602438195784363 z0 (by decide +kernel)
  have z2 : 103∈P := h.next 103 p103 (by decide) 617 z1 (by decide +kernel)
  have z3 : 78233∈P := h.next 78233 p78233 (by decide) 201487636602438195784363 z0 (by decide +kernel)
  let S : Finset ℕ := {201487636602438195784363,617,103,78233}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl80 {P : Finset ℕ} (h : Rules 80 P) : False := by
  have z0 : 414721∈P := h.initial 414721 p414721 (by decide) (by decide +kernel)
  have z1 : 2693∈P := h.next 2693 p2693 (by decide) 414721 z0 (by decide +kernel)
  have z2 : 449∈P := h.next 449 p449 (by decide) 2693 z1 (by decide +kernel)
  let S : Finset ℕ := {414721,2693,449}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl81 {P : Finset ℕ} (h : Rules 81 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 5∈P := h.next 5 p5 (by decide) 19 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  let S : Finset ℕ := {19,5,547,137,23}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem excl82 {P : Finset ℕ} (h : Rules 82 P) : False := by
  have z0 : 10169∈P := h.initial 10169 p10169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {10169}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl83 {P : Finset ℕ} (h : Rules 83 P) : False := by
  have z0 : 499∈P := h.initial 499 p499 (by decide) (by decide +kernel)
  let S : Finset ℕ := {499}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl84 {P : Finset ℕ} (h : Rules 84 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl85 {P : Finset ℕ} (h : Rules 85 P) : False := by
  have z0 : 43691∈P := h.initial 43691 p43691 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43691}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl86 {P : Finset ℕ} (h : Rules 86 P) : False := by
  have z0 : 173∈P := h.initial 173 p173 (by decide) (by decide +kernel)
  have z1 : 29∈P := h.next 29 p29 (by decide) 173 z0 (by decide +kernel)
  let S : Finset ℕ := {173,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl87 {P : Finset ℕ} (h : Rules 87 P) : False := by
  have z0 : 59∈P := h.initial 59 p59 (by decide) (by decide +kernel)
  have z1 : 3033169∈P := h.initial 3033169 p3033169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl88 {P : Finset ℕ} (h : Rules 88 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 119782433∈P := h.initial 119782433 p119782433 (by decide) (by decide +kernel)
  let S : Finset ℕ := {257,119782433}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 43 p43 (by decide) S sub (by decide +kernel)

private theorem excl89 {P : Finset ℕ} (h : Rules 89 P) : False := by
  have z0 : 179∈P := h.initial 179 p179 (by decide) (by decide +kernel)
  have z1 : 62020897∈P := h.initial 62020897 p62020897 (by decide) (by decide +kernel)
  have z2 : 2459∈P := h.next 2459 p2459 (by decide) 62020897 z1 (by decide +kernel)
  let S : Finset ℕ := {179,62020897,2459}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl90 {P : Finset ℕ} (h : Rules 90 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl91 {P : Finset ℕ} (h : Rules 91 P) : False := by
  have z0 : 1210483∈P := h.initial 1210483 p1210483 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1210483}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl92 {P : Finset ℕ} (h : Rules 92 P) : False := by
  have z0 : 291280009243618888211558641∈P := h.initial 291280009243618888211558641 p291280009243618888211558641 (by decide) (by decide +kernel)
  have z1 : 97591777∈P := h.next 97591777 p97591777 (by decide) 291280009243618888211558641 z0 (by decide +kernel)
  have z2 : 48795889∈P := h.next 48795889 p48795889 (by decide) 97591777 z1 (by decide +kernel)
  let S : Finset ℕ := {291280009243618888211558641,97591777,48795889}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl93 {P : Finset ℕ} (h : Rules 93 P) : False := by
  have z0 : 529510939∈P := h.initial 529510939 p529510939 (by decide) (by decide +kernel)
  have z1 : 193∈P := h.next 193 p193 (by decide) 529510939 z0 (by decide +kernel)
  have z2 : 97∈P := h.next 97 p97 (by decide) 193 z1 (by decide +kernel)
  let S : Finset ℕ := {529510939,193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl94 {P : Finset ℕ} (h : Rules 94 P) : False := by
  have z0 : 3761∈P := h.initial 3761 p3761 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 3761 z0 (by decide +kernel)
  let S : Finset ℕ := {3761,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl95 {P : Finset ℕ} (h : Rules 95 P) : False := by
  have z0 : 2281∈P := h.initial 2281 p2281 (by decide) (by decide +kernel)
  have z1 : 163∈P := h.next 163 p163 (by decide) 2281 z0 (by decide +kernel)
  have z2 : 41∈P := h.next 41 p41 (by decide) 163 z1 (by decide +kernel)
  let S : Finset ℕ := {2281,163,41}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl96 {P : Finset ℕ} (h : Rules 96 P) : False := by
  have z0 : 6700417∈P := h.initial 6700417 p6700417 (by decide) (by decide +kernel)
  have z1 : 3350209∈P := h.next 3350209 p3350209 (by decide) 6700417 z0 (by decide +kernel)
  have z2 : 335021∈P := h.next 335021 p335021 (by decide) 3350209 z1 (by decide +kernel)
  have z3 : 55837∈P := h.next 55837 p55837 (by decide) 335021 z2 (by decide +kernel)
  have z4 : 27919∈P := h.next 27919 p27919 (by decide) 55837 z3 (by decide +kernel)
  let S : Finset ℕ := {6700417,3350209,335021,55837,27919}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl97 {P : Finset ℕ} (h : Rules 97 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 971∈P := h.initial 971 p971 (by decide) (by decide +kernel)
  have z3 : 1553∈P := h.initial 1553 p1553 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,971,1553}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.three S sub (by decide +kernel)

private theorem excl98 {P : Finset ℕ} (h : Rules 98 P) : False := by
  have z0 : 29∈P := h.initial 29 p29 (by decide) (by decide +kernel)
  let S : Finset ℕ := {29}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl99 {P : Finset ℕ} (h : Rules 99 P) : False := by
  have z0 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  let S : Finset ℕ := {683}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl100 {P : Finset ℕ} (h : Rules 100 P) : False := by
  have z0 : 401∈P := h.initial 401 p401 (by decide) (by decide +kernel)
  have z1 : 67∈P := h.next 67 p67 (by decide) 401 z0 (by decide +kernel)
  let S : Finset ℕ := {401,67}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl101 {P : Finset ℕ} (h : Rules 101 P) : False := by
  have z0 : 845100400152152934331135470251∈P := h.initial 845100400152152934331135470251 p845100400152152934331135470251 (by decide) (by decide +kernel)
  have z1 : 683∈P := h.next 683 p683 (by decide) 845100400152152934331135470251 z0 (by decide +kernel)
  let S : Finset ℕ := {845100400152152934331135470251,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl102 {P : Finset ℕ} (h : Rules 102 P) : False := by
  have z0 : 409∈P := h.initial 409 p409 (by decide) (by decide +kernel)
  let S : Finset ℕ := {409}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl103 {P : Finset ℕ} (h : Rules 103 P) : False := by
  have z0 : 415141630193∈P := h.initial 415141630193 p415141630193 (by decide) (by decide +kernel)
  have z1 : 974510869∈P := h.next 974510869 p974510869 (by decide) 415141630193 z0 (by decide +kernel)
  have z2 : 113∈P := h.next 113 p113 (by decide) 974510869 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 113 z2 (by decide +kernel)
  let S : Finset ℕ := {415141630193,974510869,113,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl104 {P : Finset ℕ} (h : Rules 104 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 257 z0 (by decide +kernel)
  have z2 : 78919881726271091143763623681∈P := h.initial 78919881726271091143763623681 p78919881726271091143763623681 (by decide) (by decide +kernel)
  have z3 : 39459940863135545571881811841∈P := h.next 39459940863135545571881811841 p39459940863135545571881811841 (by decide) 78919881726271091143763623681 z2 (by decide +kernel)
  have z4 : 19729970431567772785940905921∈P := h.next 19729970431567772785940905921 p19729970431567772785940905921 (by decide) 39459940863135545571881811841 z3 (by decide +kernel)
  have z5 : 9864985215783886392970452961∈P := h.next 9864985215783886392970452961 p9864985215783886392970452961 (by decide) 19729970431567772785940905921 z4 (by decide +kernel)
  let S : Finset ℕ := {257,43,78919881726271091143763623681,39459940863135545571881811841,19729970431567772785940905921,9864985215783886392970452961}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl105 {P : Finset ℕ} (h : Rules 105 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl106 {P : Finset ℕ} (h : Rules 106 P) : False := by
  have z0 : 15358129∈P := h.initial 15358129 p15358129 (by decide) (by decide +kernel)
  let S : Finset ℕ := {15358129}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl107 {P : Finset ℕ} (h : Rules 107 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 643∈P := h.initial 643 p643 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,643}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl108 {P : Finset ℕ} (h : Rules 108 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl109 {P : Finset ℕ} (h : Rules 109 P) : False := by
  have z0 : 104124649∈P := h.initial 104124649 p104124649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {104124649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl110 {P : Finset ℕ} (h : Rules 110 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl111 {P : Finset ℕ} (h : Rules 111 P) : False := by
  have z0 : 3331∈P := h.initial 3331 p3331 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3331}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl112 {P : Finset ℕ} (h : Rules 112 P) : False := by
  have z0 : 449∈P := h.initial 449 p449 (by decide) (by decide +kernel)
  let S : Finset ℕ := {449}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl113 {P : Finset ℕ} (h : Rules 113 P) : False := by
  have z0 : 48817∈P := h.initial 48817 p48817 (by decide) (by decide +kernel)
  have z1 : 636190001∈P := h.initial 636190001 p636190001 (by decide) (by decide +kernel)
  let S : Finset ℕ := {48817,636190001}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl114 {P : Finset ℕ} (h : Rules 114 P) : False := by
  have z0 : 229∈P := h.initial 229 p229 (by decide) (by decide +kernel)
  let S : Finset ℕ := {229}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl115 {P : Finset ℕ} (h : Rules 115 P) : False := by
  have z0 : 2796203∈P := h.initial 2796203 p2796203 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 2796203 z0 (by decide +kernel)
  let S : Finset ℕ := {2796203,43}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl116 {P : Finset ℕ} (h : Rules 116 P) : False := by
  have z0 : 59393∈P := h.initial 59393 p59393 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 59393 z0 (by decide +kernel)
  have z2 : 521∈P := h.next 521 p521 (by decide) 59393 z0 (by decide +kernel)
  have z3 : 29∈P := h.next 29 p29 (by decide) 521 z2 (by decide +kernel)
  let S : Finset ℕ := {59393,19,521,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl117 {P : Finset ℕ} (h : Rules 117 P) : False := by
  have z0 : 2731∈P := h.initial 2731 p2731 (by decide) (by decide +kernel)
  have z1 : 683∈P := h.next 683 p683 (by decide) 2731 z0 (by decide +kernel)
  let S : Finset ℕ := {2731,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl118 {P : Finset ℕ} (h : Rules 118 P) : False := by
  have z0 : 157649∈P := h.initial 157649 p157649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {157649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl119 {P : Finset ℕ} (h : Rules 119 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  have z1 : 43691∈P := h.initial 43691 p43691 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43,43691}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl120 {P : Finset ℕ} (h : Rules 120 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl121 {P : Finset ℕ} (h : Rules 121 P) : False := by
  have z0 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  have z1 : 117371∈P := h.initial 117371 p117371 (by decide) (by decide +kernel)
  have z2 : 9781∈P := h.next 9781 p9781 (by decide) 117371 z1 (by decide +kernel)
  have z3 : 73∈P := h.next 73 p73 (by decide) 9781 z2 (by decide +kernel)
  have z4 : 37∈P := h.next 37 p37 (by decide) 73 z3 (by decide +kernel)
  let S : Finset ℕ := {683,117371,9781,73,37}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl122 {P : Finset ℕ} (h : Rules 122 P) : False := by
  have z0 : 1709∈P := h.initial 1709 p1709 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1709}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl123 {P : Finset ℕ} (h : Rules 123 P) : False := by
  have z0 : 739∈P := h.initial 739 p739 (by decide) (by decide +kernel)
  have z1 : 37∈P := h.next 37 p37 (by decide) 739 z0 (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 37 z1 (by decide +kernel)
  let S : Finset ℕ := {739,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl124 {P : Finset ℕ} (h : Rules 124 P) : False := by
  have z0 : 3770202641∈P := h.initial 3770202641 p3770202641 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3770202641}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl125 {P : Finset ℕ} (h : Rules 125 P) : False := by
  have z0 : 4051∈P := h.initial 4051 p4051 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z0 (by decide +kernel)
  let S : Finset ℕ := {4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl126 {P : Finset ℕ} (h : Rules 126 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl127 {P : Finset ℕ} (h : Rules 127 P) : False := by
  have z0 : 56713727820156410577229101238628035243∈P := h.initial 56713727820156410577229101238628035243 p56713727820156410577229101238628035243 (by decide) (by decide +kernel)
  have z1 : 4051∈P := h.next 4051 p4051 (by decide) 56713727820156410577229101238628035243 z0 (by decide +kernel)
  have z2 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z1 (by decide +kernel)
  let S : Finset ℕ := {56713727820156410577229101238628035243,4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl128 {P : Finset ℕ} (h : Rules 128 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 59649589127497217∈P := h.initial 59649589127497217 p59649589127497217 (by decide) (by decide +kernel)
  have z3 : 733∈P := h.next 733 p733 (by decide) 59649589127497217 z2 (by decide +kernel)
  have z4 : 367∈P := h.next 367 p367 (by decide) 733 z3 (by decide +kernel)
  let S : Finset ℕ := {547,137,59649589127497217,733,367}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl129 {P : Finset ℕ} (h : Rules 129 P) : False := by
  have z0 : 1033∈P := h.initial 1033 p1033 (by decide) (by decide +kernel)
  have z1 : 15686603697451∈P := h.initial 15686603697451 p15686603697451 (by decide) (by decide +kernel)
  have z2 : 3541∈P := h.next 3541 p3541 (by decide) 15686603697451 z1 (by decide +kernel)
  let S : Finset ℕ := {1033,15686603697451,3541}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl130 {P : Finset ℕ} (h : Rules 130 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl131 {P : Finset ℕ} (h : Rules 131 P) : False := by
  have z0 : 1049∈P := h.initial 1049 p1049 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1049}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl132 {P : Finset ℕ} (h : Rules 132 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl133 {P : Finset ℕ} (h : Rules 133 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  have z1 : 174763∈P := h.initial 174763 p174763 (by decide) (by decide +kernel)
  have z2 : 43691∈P := h.next 43691 p43691 (by decide) 174763 z1 (by decide +kernel)
  let S : Finset ℕ := {43,174763,43691}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl134 {P : Finset ℕ} (h : Rules 134 P) : False := by
  have z0 : 269∈P := h.initial 269 p269 (by decide) (by decide +kernel)
  let S : Finset ℕ := {269}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl135 {P : Finset ℕ} (h : Rules 135 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 811∈P := h.initial 811 p811 (by decide) (by decide +kernel)
  have z2 : 29∈P := h.next 29 p29 (by decide) 811 z1 (by decide +kernel)
  let S : Finset ℕ := {19,811,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl136 {P : Finset ℕ} (h : Rules 136 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 257 z0 (by decide +kernel)
  have z2 : 2368179743873∈P := h.initial 2368179743873 p2368179743873 (by decide) (by decide +kernel)
  have z3 : 4441∈P := h.next 4441 p4441 (by decide) 2368179743873 z2 (by decide +kernel)
  have z4 : 2221∈P := h.next 2221 p2221 (by decide) 4441 z3 (by decide +kernel)
  let S : Finset ℕ := {257,43,2368179743873,4441,2221}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl137 {P : Finset ℕ} (h : Rules 137 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 1097∈P := h.initial 1097 p1097 (by decide) (by decide +kernel)
  have z3 : 15619∈P := h.initial 15619 p15619 (by decide) (by decide +kernel)
  have z4 : 5∈P := h.next 5 p5 (by decide) 15619 z3 (by decide +kernel)
  have z5 : 11∈P := h.next 11 p11 (by decide) 15619 z3 (by decide +kernel)
  have z6 : 71∈P := h.next 71 p71 (by decide) 15619 z3 (by decide +kernel)
  let S : Finset ℕ := {547,137,1097,15619,5,11,71}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem excl138 {P : Finset ℕ} (h : Rules 138 P) : False := by
  have z0 : 1013∈P := h.initial 1013 p1013 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1013}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl139 {P : Finset ℕ} (h : Rules 139 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 4506937∈P := h.initial 4506937 p4506937 (by decide) (by decide +kernel)
  have z3 : 17∈P := h.next 17 p17 (by decide) 4506937 z2 (by decide +kernel)
  have z4 : 71∈P := h.next 71 p71 (by decide) 4506937 z2 (by decide +kernel)
  have z5 : 1867∈P := h.next 1867 p1867 (by decide) 4506937 z2 (by decide +kernel)
  have z6 : 467∈P := h.next 467 p467 (by decide) 1867 z5 (by decide +kernel)
  let S : Finset ℕ := {547,137,4506937,17,71,1867,467}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem excl140 {P : Finset ℕ} (h : Rules 140 P) : False := by
  have z0 : 15790321∈P := h.initial 15790321 p15790321 (by decide) (by decide +kernel)
  have z1 : 5801∈P := h.next 5801 p5801 (by decide) 15790321 z0 (by decide +kernel)
  have z2 : 967∈P := h.next 967 p967 (by decide) 5801 z1 (by decide +kernel)
  let S : Finset ℕ := {15790321,5801,967}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl141 {P : Finset ℕ} (h : Rules 141 P) : False := by
  have z0 : 165768537521∈P := h.initial 165768537521 p165768537521 (by decide) (by decide +kernel)
  let S : Finset ℕ := {165768537521}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl142 {P : Finset ℕ} (h : Rules 142 P) : False := by
  have z0 : 569∈P := h.initial 569 p569 (by decide) (by decide +kernel)
  let S : Finset ℕ := {569}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl143 {P : Finset ℕ} (h : Rules 143 P) : False := by
  have z0 : 2731∈P := h.initial 2731 p2731 (by decide) (by decide +kernel)
  let S : Finset ℕ := {2731}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 683 p683 (by decide) S sub (by decide +kernel)

private theorem excl144 {P : Finset ℕ} (h : Rules 144 P) : False := by
  have z0 : 193∈P := h.initial 193 p193 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 193 z0 (by decide +kernel)
  let S : Finset ℕ := {193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl145 {P : Finset ℕ} (h : Rules 145 P) : False := by
  have z0 : 59∈P := h.initial 59 p59 (by decide) (by decide +kernel)
  have z1 : 3033169∈P := h.initial 3033169 p3033169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl146 {P : Finset ℕ} (h : Rules 146 P) : False := by
  have z0 : 9929∈P := h.initial 9929 p9929 (by decide) (by decide +kernel)
  let S : Finset ℕ := {9929}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl147 {P : Finset ℕ} (h : Rules 147 P) : False := by
  have z0 : 5419∈P := h.initial 5419 p5419 (by decide) (by decide +kernel)
  have z1 : 748819∈P := h.initial 748819 p748819 (by decide) (by decide +kernel)
  let S : Finset ℕ := {5419,748819}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl148 {P : Finset ℕ} (h : Rules 148 P) : False := by
  have z0 : 20988936657440586486151264256610222593863921∈P := h.initial 20988936657440586486151264256610222593863921 p20988936657440586486151264256610222593863921 (by decide) (by decide +kernel)
  have z1 : 212480658612043∈P := h.next 212480658612043 p212480658612043 (by decide) 20988936657440586486151264256610222593863921 z0 (by decide +kernel)
  have z2 : 4192399∈P := h.next 4192399 p4192399 (by decide) 212480658612043 z1 (by decide +kernel)
  let S : Finset ℕ := {20988936657440586486151264256610222593863921,212480658612043,4192399}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl149 {P : Finset ℕ} (h : Rules 149 P) : False := by
  have z0 : 1193∈P := h.initial 1193 p1193 (by decide) (by decide +kernel)
  have z1 : 199∈P := h.next 199 p199 (by decide) 1193 z0 (by decide +kernel)
  let S : Finset ℕ := {1193,199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl150 {P : Finset ℕ} (h : Rules 150 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl151 {P : Finset ℕ} (h : Rules 151 P) : False := by
  have z0 : 18717738334417∈P := h.initial 18717738334417 p18717738334417 (by decide) (by decide +kernel)
  have z1 : 2351∈P := h.next 2351 p2351 (by decide) 18717738334417 z0 (by decide +kernel)
  let S : Finset ℕ := {18717738334417,2351}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl152 {P : Finset ℕ} (h : Rules 152 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 257 z0 (by decide +kernel)
  have z2 : 27361∈P := h.initial 27361 p27361 (by decide) (by decide +kernel)
  have z3 : 13681∈P := h.next 13681 p13681 (by decide) 27361 z2 (by decide +kernel)
  have z4 : 6841∈P := h.next 6841 p6841 (by decide) 13681 z3 (by decide +kernel)
  let S : Finset ℕ := {257,43,27361,13681,6841}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl153 {P : Finset ℕ} (h : Rules 153 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 6529∈P := h.initial 6529 p6529 (by decide) (by decide +kernel)
  let S : Finset ℕ := {19,6529}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl154 {P : Finset ℕ} (h : Rules 154 P) : False := by
  have z0 : 29∈P := h.initial 29 p29 (by decide) (by decide +kernel)
  let S : Finset ℕ := {29}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl155 {P : Finset ℕ} (h : Rules 155 P) : False := by
  have z0 : 11161∈P := h.initial 11161 p11161 (by decide) (by decide +kernel)
  have z1 : 5581∈P := h.next 5581 p5581 (by decide) 11161 z0 (by decide +kernel)
  have z2 : 2791∈P := h.next 2791 p2791 (by decide) 5581 z1 (by decide +kernel)
  have z3 : 349∈P := h.next 349 p349 (by decide) 2791 z2 (by decide +kernel)
  let S : Finset ℕ := {11161,5581,2791,349}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl156 {P : Finset ℕ} (h : Rules 156 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl157 {P : Finset ℕ} (h : Rules 157 P) : False := by
  have z0 : 15073∈P := h.initial 15073 p15073 (by decide) (by decide +kernel)
  have z1 : 7537∈P := h.next 7537 p7537 (by decide) 15073 z0 (by decide +kernel)
  have z2 : 3769∈P := h.next 3769 p3769 (by decide) 7537 z1 (by decide +kernel)
  have z3 : 29∈P := h.next 29 p29 (by decide) 3769 z2 (by decide +kernel)
  let S : Finset ℕ := {15073,7537,3769,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl158 {P : Finset ℕ} (h : Rules 158 P) : False := by
  have z0 : 381364611866507317969∈P := h.initial 381364611866507317969 p381364611866507317969 (by decide) (by decide +kernel)
  let S : Finset ℕ := {381364611866507317969}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl159 {P : Finset ℕ} (h : Rules 159 P) : False := by
  have z0 : 107∈P := h.initial 107 p107 (by decide) (by decide +kernel)
  have z1 : 6043∈P := h.initial 6043 p6043 (by decide) (by decide +kernel)
  have z2 : 1511∈P := h.next 1511 p1511 (by decide) 6043 z1 (by decide +kernel)
  let S : Finset ℕ := {107,6043,1511}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.three S sub (by decide +kernel)

private theorem excl160 {P : Finset ℕ} (h : Rules 160 P) : False := by
  have z0 : 3602561∈P := h.initial 3602561 p3602561 (by decide) (by decide +kernel)
  have z1 : 419∈P := h.next 419 p419 (by decide) 3602561 z0 (by decide +kernel)
  have z2 : 1433∈P := h.next 1433 p1433 (by decide) 3602561 z0 (by decide +kernel)
  have z3 : 239∈P := h.next 239 p239 (by decide) 1433 z2 (by decide +kernel)
  let S : Finset ℕ := {3602561,419,1433,239}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl161 {P : Finset ℕ} (h : Rules 161 P) : False := by
  have z0 : 2796203∈P := h.initial 2796203 p2796203 (by decide) (by decide +kernel)
  let S : Finset ℕ := {2796203}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 43 p43 (by decide) S sub (by decide +kernel)

private theorem excl162 {P : Finset ℕ} (h : Rules 162 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl163 {P : Finset ℕ} (h : Rules 163 P) : False := by
  have z0 : 11281292593∈P := h.initial 11281292593 p11281292593 (by decide) (by decide +kernel)
  have z1 : 13∈P := h.next 13 p13 (by decide) 11281292593 z0 (by decide +kernel)
  have z2 : 419∈P := h.next 419 p419 (by decide) 11281292593 z0 (by decide +kernel)
  let S : Finset ℕ := {11281292593,13,419}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl164 {P : Finset ℕ} (h : Rules 164 P) : False := by
  have z0 : 13121∈P := h.initial 13121 p13121 (by decide) (by decide +kernel)
  let S : Finset ℕ := {13121}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.three S sub (by decide +kernel)

private theorem excl165 {P : Finset ℕ} (h : Rules 165 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl166 {P : Finset ℕ} (h : Rules 166 P) : False := by
  have z0 : 997∈P := h.initial 997 p997 (by decide) (by decide +kernel)
  have z1 : 499∈P := h.next 499 p499 (by decide) 997 z0 (by decide +kernel)
  let S : Finset ℕ := {997,499}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl167 {P : Finset ℕ} (h : Rules 167 P) : False := by
  have z0 : 62357403192785191176690552862561408838653121833643∈P := h.initial 62357403192785191176690552862561408838653121833643 p62357403192785191176690552862561408838653121833643 (by decide) (by decide +kernel)
  let S : Finset ℕ := {62357403192785191176690552862561408838653121833643}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl168 {P : Finset ℕ} (h : Rules 168 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl169 {P : Finset ℕ} (h : Rules 169 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 4929910764223610387∈P := h.initial 4929910764223610387 p4929910764223610387 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,4929910764223610387}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl170 {P : Finset ℕ} (h : Rules 170 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl171 {P : Finset ℕ} (h : Rules 171 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl172 {P : Finset ℕ} (h : Rules 172 P) : False := by
  have z0 : 3855260977∈P := h.initial 3855260977 p3855260977 (by decide) (by decide +kernel)
  have z1 : 517207∈P := h.next 517207 p517207 (by decide) 3855260977 z0 (by decide +kernel)
  let S : Finset ℕ := {3855260977,517207}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl173 {P : Finset ℕ} (h : Rules 173 P) : False := by
  have z0 : 347∈P := h.initial 347 p347 (by decide) (by decide +kernel)
  have z1 : 47635010587∈P := h.initial 47635010587 p47635010587 (by decide) (by decide +kernel)
  let S : Finset ℕ := {347,47635010587}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 29 p29 (by decide) S sub (by decide +kernel)

private theorem excl174 {P : Finset ℕ} (h : Rules 174 P) : False := by
  have z0 : 349∈P := h.initial 349 p349 (by decide) (by decide +kernel)
  let S : Finset ℕ := {349}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl175 {P : Finset ℕ} (h : Rules 175 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl176 {P : Finset ℕ} (h : Rules 176 P) : False := by
  have z0 : 5304641∈P := h.initial 5304641 p5304641 (by decide) (by decide +kernel)
  let S : Finset ℕ := {5304641}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl177 {P : Finset ℕ} (h : Rules 177 P) : False := by
  have z0 : 13099∈P := h.initial 13099 p13099 (by decide) (by decide +kernel)
  let S : Finset ℕ := {13099}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl178 {P : Finset ℕ} (h : Rules 178 P) : False := by
  have z0 : 1069∈P := h.initial 1069 p1069 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1069}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl179 {P : Finset ℕ} (h : Rules 179 P) : False := by
  have z0 : 58745093521∈P := h.initial 58745093521 p58745093521 (by decide) (by decide +kernel)
  have z1 : 359∈P := h.next 359 p359 (by decide) 58745093521 z0 (by decide +kernel)
  have z2 : 5∈P := h.next 5 p5 (by decide) 359 z1 (by decide +kernel)
  have z3 : 647∈P := h.next 647 p647 (by decide) 58745093521 z0 (by decide +kernel)
  let S : Finset ℕ := {58745093521,359,5,647}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.three S sub (by decide +kernel)

private theorem excl180 {P : Finset ℕ} (h : Rules 180 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl181 {P : Finset ℕ} (h : Rules 181 P) : False := by
  have z0 : 31675363∈P := h.initial 31675363 p31675363 (by decide) (by decide +kernel)
  let S : Finset ℕ := {31675363}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl182 {P : Finset ℕ} (h : Rules 182 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 1093 p1093 (by decide) S sub (by decide +kernel)

private theorem excl183 {P : Finset ℕ} (h : Rules 183 P) : False := by
  have z0 : 768614336404564651∈P := h.initial 768614336404564651 p768614336404564651 (by decide) (by decide +kernel)
  have z1 : 37171∈P := h.next 37171 p37171 (by decide) 768614336404564651 z0 (by decide +kernel)
  have z2 : 9293∈P := h.next 9293 p9293 (by decide) 37171 z1 (by decide +kernel)
  have z3 : 1549∈P := h.next 1549 p1549 (by decide) 9293 z2 (by decide +kernel)
  let S : Finset ℕ := {768614336404564651,37171,9293,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl184 {P : Finset ℕ} (h : Rules 184 P) : False := by
  have z0 : 43717618369∈P := h.initial 43717618369 p43717618369 (by decide) (by decide +kernel)
  have z1 : 937∈P := h.next 937 p937 (by decide) 43717618369 z0 (by decide +kernel)
  have z2 : 67∈P := h.next 67 p67 (by decide) 937 z1 (by decide +kernel)
  let S : Finset ℕ := {43717618369,937,67}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl185 {P : Finset ℕ} (h : Rules 185 P) : False := by
  have z0 : 1481∈P := h.initial 1481 p1481 (by decide) (by decide +kernel)
  have z1 : 13∈P := h.next 13 p13 (by decide) 1481 z0 (by decide +kernel)
  have z2 : 1777∈P := h.initial 1777 p1777 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1481,13,1777}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl186 {P : Finset ℕ} (h : Rules 186 P) : False := by
  have z0 : 49477∈P := h.initial 49477 p49477 (by decide) (by decide +kernel)
  let S : Finset ℕ := {49477}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl187 {P : Finset ℕ} (h : Rules 187 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  have z4 : 19∈P := h.next 19 p19 (by decide) 683 z3 (by decide +kernel)
  have z5 : 5∈P := h.next 5 p5 (by decide) 19 z4 (by decide +kernel)
  have z6 : 43691∈P := h.initial 43691 p43691 (by decide) (by decide +kernel)
  have z7 : 11∈P := h.next 11 p11 (by decide) 43691 z6 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,683,19,5,43691,11}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.three S sub (by decide +kernel)

private theorem excl188 {P : Finset ℕ} (h : Rules 188 P) : False := by
  have z0 : 23592342593∈P := h.initial 23592342593 p23592342593 (by decide) (by decide +kernel)
  have z1 : 7477∈P := h.next 7477 p7477 (by decide) 23592342593 z0 (by decide +kernel)
  have z2 : 3739∈P := h.next 3739 p3739 (by decide) 7477 z1 (by decide +kernel)
  let S : Finset ℕ := {23592342593,7477,3739}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl189 {P : Finset ℕ} (h : Rules 189 P) : False := by
  have z0 : 379∈P := h.initial 379 p379 (by decide) (by decide +kernel)
  let S : Finset ℕ := {379}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl190 {P : Finset ℕ} (h : Rules 190 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl191 {P : Finset ℕ} (h : Rules 191 P) : False := by
  have z0 : 1046183622564446793972631570534611069350392574077339085483∈P := h.initial 1046183622564446793972631570534611069350392574077339085483 p1046183622564446793972631570534611069350392574077339085483 (by decide) (by decide +kernel)
  have z1 : 379∈P := h.next 379 p379 (by decide) 1046183622564446793972631570534611069350392574077339085483 z0 (by decide +kernel)
  let S : Finset ℕ := {1046183622564446793972631570534611069350392574077339085483,379}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl192 {P : Finset ℕ} (h : Rules 192 P) : False := by
  have z0 : 769∈P := h.initial 769 p769 (by decide) (by decide +kernel)
  have z1 : 274177∈P := h.initial 274177 p274177 (by decide) (by decide +kernel)
  have z2 : 137089∈P := h.next 137089 p137089 (by decide) 274177 z1 (by decide +kernel)
  let S : Finset ℕ := {769,274177,137089}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl193 {P : Finset ℕ} (h : Rules 193 P) : False := by
  have z0 : 6563∈P := h.initial 6563 p6563 (by decide) (by decide +kernel)
  let S : Finset ℕ := {6563}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 547 p547 (by decide) S sub (by decide +kernel)

private theorem excl194 {P : Finset ℕ} (h : Rules 194 P) : False := by
  have z0 : 389∈P := h.initial 389 p389 (by decide) (by decide +kernel)
  let S : Finset ℕ := {389}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl195 {P : Finset ℕ} (h : Rules 195 P) : False := by
  have z0 : 131∈P := h.initial 131 p131 (by decide) (by decide +kernel)
  let S : Finset ℕ := {131}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl196 {P : Finset ℕ} (h : Rules 196 P) : False := by
  have z0 : 1007441∈P := h.initial 1007441 p1007441 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 1007441 z0 (by decide +kernel)
  let S : Finset ℕ := {1007441,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl197 {P : Finset ℕ} (h : Rules 197 P) : False := by
  have z0 : 197002597249∈P := h.initial 197002597249 p197002597249 (by decide) (by decide +kernel)
  let S : Finset ℕ := {197002597249}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl198 {P : Finset ℕ} (h : Rules 198 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl199 {P : Finset ℕ} (h : Rules 199 P) : False := by
  have z0 : 267823007376498379256993682056860433753700498963798805883563∈P := h.initial 267823007376498379256993682056860433753700498963798805883563 p267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide +kernel)
  have z1 : 197002597249∈P := h.next 197002597249 p197002597249 (by decide) 267823007376498379256993682056860433753700498963798805883563 z0 (by decide +kernel)
  let S : Finset ℕ := {267823007376498379256993682056860433753700498963798805883563,197002597249}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl200 {P : Finset ℕ} (h : Rules 200 P) : False := by
  have z0 : 82471201∈P := h.initial 82471201 p82471201 (by decide) (by decide +kernel)
  have z1 : 149∈P := h.next 149 p149 (by decide) 82471201 z0 (by decide +kernel)
  let S : Finset ℕ := {82471201,149}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl201 {P : Finset ℕ} (h : Rules 201 P) : False := by
  have z0 : 9649∈P := h.initial 9649 p9649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {9649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl202 {P : Finset ℕ} (h : Rules 202 P) : False := by
  have z0 : 809∈P := h.initial 809 p809 (by decide) (by decide +kernel)
  let S : Finset ℕ := {809}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl203 {P : Finset ℕ} (h : Rules 203 P) : False := by
  have z0 : 59∈P := h.initial 59 p59 (by decide) (by decide +kernel)
  have z1 : 3033169∈P := h.initial 3033169 p3033169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl204 {P : Finset ℕ} (h : Rules 204 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl205 {P : Finset ℕ} (h : Rules 205 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 8831418697∈P := h.initial 8831418697 p8831418697 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,8831418697}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl206 {P : Finset ℕ} (h : Rules 206 P) : False := by
  have z0 : 41201∈P := h.initial 41201 p41201 (by decide) (by decide +kernel)
  have z1 : 109∈P := h.next 109 p109 (by decide) 41201 z0 (by decide +kernel)
  let S : Finset ℕ := {41201,109}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl207 {P : Finset ℕ} (h : Rules 207 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 139∈P := h.initial 139 p139 (by decide) (by decide +kernel)
  let S : Finset ℕ := {19,139}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl208 {P : Finset ℕ} (h : Rules 208 P) : False := by
  have z0 : 18558466369∈P := h.initial 18558466369 p18558466369 (by decide) (by decide +kernel)
  have z1 : 1009∈P := h.next 1009 p1009 (by decide) 18558466369 z0 (by decide +kernel)
  let S : Finset ℕ := {18558466369,1009}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl209 {P : Finset ℕ} (h : Rules 209 P) : False := by
  have z0 : 419∈P := h.initial 419 p419 (by decide) (by decide +kernel)
  have z1 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 683 z1 (by decide +kernel)
  let S : Finset ℕ := {419,683,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl210 {P : Finset ℕ} (h : Rules 210 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl211 {P : Finset ℕ} (h : Rules 211 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 9878177∈P := h.initial 9878177 p9878177 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,9878177}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl212 {P : Finset ℕ} (h : Rules 212 P) : False := by
  have z0 : 1692645313∈P := h.initial 1692645313 p1692645313 (by decide) (by decide +kernel)
  have z1 : 846322657∈P := h.next 846322657 p846322657 (by decide) 1692645313 z0 (by decide +kernel)
  have z2 : 423161329∈P := h.next 423161329 p423161329 (by decide) 846322657 z1 (by decide +kernel)
  have z3 : 29∈P := h.next 29 p29 (by decide) 423161329 z2 (by decide +kernel)
  let S : Finset ℕ := {1692645313,846322657,423161329,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl213 {P : Finset ℕ} (h : Rules 213 P) : False := by
  have z0 : 17467∈P := h.initial 17467 p17467 (by decide) (by decide +kernel)
  have z1 : 397∈P := h.next 397 p397 (by decide) 17467 z0 (by decide +kernel)
  have z2 : 199∈P := h.next 199 p199 (by decide) 397 z1 (by decide +kernel)
  let S : Finset ℕ := {17467,397,199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl214 {P : Finset ℕ} (h : Rules 214 P) : False := by
  have z0 : 843589∈P := h.initial 843589 p843589 (by decide) (by decide +kernel)
  let S : Finset ℕ := {843589}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl215 {P : Finset ℕ} (h : Rules 215 P) : False := by
  have z0 : 9084611∈P := h.initial 9084611 p9084611 (by decide) (by decide +kernel)
  have z1 : 24421∈P := h.next 24421 p24421 (by decide) 9084611 z0 (by decide +kernel)
  have z2 : 12211∈P := h.next 12211 p12211 (by decide) 24421 z1 (by decide +kernel)
  have z3 : 43∈P := h.next 43 p43 (by decide) 12211 z2 (by decide +kernel)
  let S : Finset ℕ := {9084611,24421,12211,43}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl216 {P : Finset ℕ} (h : Rules 216 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl217 {P : Finset ℕ} (h : Rules 217 P) : False := by
  have z0 : 16233337∈P := h.initial 16233337 p16233337 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 16233337 z0 (by decide +kernel)
  let S : Finset ℕ := {16233337,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl218 {P : Finset ℕ} (h : Rules 218 P) : False := by
  have z0 : 5669∈P := h.initial 5669 p5669 (by decide) (by decide +kernel)
  let S : Finset ℕ := {5669}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl219 {P : Finset ℕ} (h : Rules 219 P) : False := by
  have z0 : 9070197542196643∈P := h.initial 9070197542196643 p9070197542196643 (by decide) (by decide +kernel)
  have z1 : 307∈P := h.next 307 p307 (by decide) 9070197542196643 z0 (by decide +kernel)
  let S : Finset ℕ := {9070197542196643,307}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl220 {P : Finset ℕ} (h : Rules 220 P) : False := by
  have z0 : 109121∈P := h.initial 109121 p109121 (by decide) (by decide +kernel)
  have z1 : 1399∈P := h.next 1399 p1399 (by decide) 109121 z0 (by decide +kernel)
  let S : Finset ℕ := {109121,1399}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl221 {P : Finset ℕ} (h : Rules 221 P) : False := by
  have z0 : 443∈P := h.initial 443 p443 (by decide) (by decide +kernel)
  have z1 : 37∈P := h.next 37 p37 (by decide) 443 z0 (by decide +kernel)
  have z2 : 2731∈P := h.initial 2731 p2731 (by decide) (by decide +kernel)
  have z3 : 683∈P := h.next 683 p683 (by decide) 2731 z2 (by decide +kernel)
  let S : Finset ℕ := {443,37,2731,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem excl222 {P : Finset ℕ} (h : Rules 222 P) : False := by
  have z0 : 3109∈P := h.initial 3109 p3109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl223 {P : Finset ℕ} (h : Rules 223 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 219256122131∈P := h.initial 219256122131 p219256122131 (by decide) (by decide +kernel)
  have z3 : 2030149279∈P := h.next 2030149279 p2030149279 (by decide) 219256122131 z2 (by decide +kernel)
  let S : Finset ℕ := {547,137,219256122131,2030149279}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem excl224 {P : Finset ℕ} (h : Rules 224 P) : False := by
  have z0 : 6700417∈P := h.initial 6700417 p6700417 (by decide) (by decide +kernel)
  have z1 : 3350209∈P := h.next 3350209 p3350209 (by decide) 6700417 z0 (by decide +kernel)
  have z2 : 335021∈P := h.next 335021 p335021 (by decide) 3350209 z1 (by decide +kernel)
  have z3 : 55837∈P := h.next 55837 p55837 (by decide) 335021 z2 (by decide +kernel)
  have z4 : 27919∈P := h.next 27919 p27919 (by decide) 55837 z3 (by decide +kernel)
  let S : Finset ℕ := {6700417,3350209,335021,55837,27919}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl225 {P : Finset ℕ} (h : Rules 225 P) : False := by
  have z0 : 4051∈P := h.initial 4051 p4051 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z0 (by decide +kernel)
  let S : Finset ℕ := {4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl226 {P : Finset ℕ} (h : Rules 226 P) : False := by
  have z0 : 58309∈P := h.initial 58309 p58309 (by decide) (by decide +kernel)
  let S : Finset ℕ := {58309}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl227 {P : Finset ℕ} (h : Rules 227 P) : False := by
  have z0 : 297371∈P := h.initial 297371 p297371 (by decide) (by decide +kernel)
  have z1 : 24781∈P := h.next 24781 p24781 (by decide) 297371 z0 (by decide +kernel)
  have z2 : 12391∈P := h.next 12391 p12391 (by decide) 24781 z1 (by decide +kernel)
  have z3 : 1549∈P := h.next 1549 p1549 (by decide) 12391 z2 (by decide +kernel)
  let S : Finset ℕ := {297371,24781,12391,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl228 {P : Finset ℕ} (h : Rules 228 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl229 {P : Finset ℕ} (h : Rules 229 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 18754643∈P := h.initial 18754643 p18754643 (by decide) (by decide +kernel)
  have z4 : 1562887∈P := h.next 1562887 p1562887 (by decide) 18754643 z3 (by decide +kernel)
  have z5 : 347∈P := h.next 347 p347 (by decide) 1562887 z4 (by decide +kernel)
  have z6 : 29∈P := h.next 29 p29 (by decide) 347 z5 (by decide +kernel)
  have z7 : 5∈P := h.next 5 p5 (by decide) 29 z6 (by decide +kernel)
  have z8 : 563∈P := h.next 563 p563 (by decide) 1562887 z4 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,18754643,1562887,347,29,5,563}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.three S sub (by decide +kernel)

private theorem excl230 {P : Finset ℕ} (h : Rules 230 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl231 {P : Finset ℕ} (h : Rules 231 P) : False := by
  have z0 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 683 z0 (by decide +kernel)
  have z2 : 5419∈P := h.initial 5419 p5419 (by decide) (by decide +kernel)
  let S : Finset ℕ := {683,19,5419}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl232 {P : Finset ℕ} (h : Rules 232 P) : False := by
  have z0 : 929∈P := h.initial 929 p929 (by decide) (by decide +kernel)
  have z1 : 5569∈P := h.initial 5569 p5569 (by decide) (by decide +kernel)
  let S : Finset ℕ := {929,5569}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl233 {P : Finset ℕ} (h : Rules 233 P) : False := by
  have z0 : 467∈P := h.initial 467 p467 (by decide) (by decide +kernel)
  have z1 : 13∈P := h.next 13 p13 (by decide) 467 z0 (by decide +kernel)
  have z2 : 27961∈P := h.initial 27961 p27961 (by decide) (by decide +kernel)
  have z3 : 41∈P := h.next 41 p41 (by decide) 27961 z2 (by decide +kernel)
  let S : Finset ℕ := {467,13,27961,41}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl234 {P : Finset ℕ} (h : Rules 234 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem excl235 {P : Finset ℕ} (h : Rules 235 P) : False := by
  have z0 : 165768537521∈P := h.initial 165768537521 p165768537521 (by decide) (by decide +kernel)
  let S : Finset ℕ := {165768537521}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl236 {P : Finset ℕ} (h : Rules 236 P) : False := by
  have z0 : 1889∈P := h.initial 1889 p1889 (by decide) (by decide +kernel)
  have z1 : 11329∈P := h.initial 11329 p11329 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1889,11329}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl237 {P : Finset ℕ} (h : Rules 237 P) : False := by
  have z0 : 13664473∈P := h.initial 13664473 p13664473 (by decide) (by decide +kernel)
  have z1 : 6832237∈P := h.next 6832237 p6832237 (by decide) 13664473 z0 (by decide +kernel)
  have z2 : 1217∈P := h.next 1217 p1217 (by decide) 6832237 z1 (by decide +kernel)
  let S : Finset ℕ := {13664473,6832237,1217}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl238 {P : Finset ℕ} (h : Rules 238 P) : False := by
  have z0 : 29∈P := h.initial 29 p29 (by decide) (by decide +kernel)
  let S : Finset ℕ := {29}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl239 {P : Finset ℕ} (h : Rules 239 P) : False := by
  have z0 : 32605142983704221670173899∈P := h.initial 32605142983704221670173899 p32605142983704221670173899 (by decide) (by decide +kernel)
  let S : Finset ℕ := {32605142983704221670173899}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl240 {P : Finset ℕ} (h : Rules 240 P) : False := by
  have z0 : 193∈P := h.initial 193 p193 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 193 z0 (by decide +kernel)
  let S : Finset ℕ := {193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl241 {P : Finset ℕ} (h : Rules 241 P) : False := by
  have z0 : 10411181203∈P := h.initial 10411181203 p10411181203 (by decide) (by decide +kernel)
  have z1 : 839∈P := h.next 839 p839 (by decide) 10411181203 z0 (by decide +kernel)
  have z2 : 3102259∈P := h.next 3102259 p3102259 (by decide) 10411181203 z0 (by decide +kernel)
  let S : Finset ℕ := {10411181203,839,3102259}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl242 {P : Finset ℕ} (h : Rules 242 P) : False := by
  have z0 : 3389∈P := h.initial 3389 p3389 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3389}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl243 {P : Finset ℕ} (h : Rules 243 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 1459∈P := h.initial 1459 p1459 (by decide) (by decide +kernel)
  let S : Finset ℕ := {19,1459}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl244 {P : Finset ℕ} (h : Rules 244 P) : False := by
  have z0 : 37831175201∈P := h.initial 37831175201 p37831175201 (by decide) (by decide +kernel)
  have z1 : 67∈P := h.next 67 p67 (by decide) 37831175201 z0 (by decide +kernel)
  let S : Finset ℕ := {37831175201,67}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem excl245 {P : Finset ℕ} (h : Rules 245 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl246 {P : Finset ℕ} (h : Rules 246 P) : False := by
  have z0 : 13∈P := h.initial 13 p13 (by decide) (by decide +kernel)
  have z1 : 2953∈P := h.initial 2953 p2953 (by decide) (by decide +kernel)
  let S : Finset ℕ := {13,2953}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem excl247 {P : Finset ℕ} (h : Rules 247 P) : False := by
  have z0 : 207481∈P := h.initial 207481 p207481 (by decide) (by decide +kernel)
  have z1 : 9431∈P := h.next 9431 p9431 (by decide) 207481 z0 (by decide +kernel)
  have z2 : 131∈P := h.next 131 p131 (by decide) 9431 z1 (by decide +kernel)
  let S : Finset ℕ := {207481,9431,131}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl248 {P : Finset ℕ} (h : Rules 248 P) : False := by
  have z0 : 8929∈P := h.initial 8929 p8929 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 8929 z0 (by decide +kernel)
  let S : Finset ℕ := {8929,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl249 {P : Finset ℕ} (h : Rules 249 P) : False := by
  have z0 : 499∈P := h.initial 499 p499 (by decide) (by decide +kernel)
  let S : Finset ℕ := {499}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl250 {P : Finset ℕ} (h : Rules 250 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl251 {P : Finset ℕ} (h : Rules 251 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 238451∈P := h.initial 238451 p238451 (by decide) (by decide +kernel)
  have z4 : 641∈P := h.next 641 p641 (by decide) 238451 z3 (by decide +kernel)
  have z5 : 107∈P := h.next 107 p107 (by decide) 641 z4 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,238451,641,107}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.three S sub (by decide +kernel)

private theorem excl252 {P : Finset ℕ} (h : Rules 252 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem excl253 {P : Finset ℕ} (h : Rules 253 P) : False := by
  have z0 : 4049∈P := h.initial 4049 p4049 (by decide) (by decide +kernel)
  let S : Finset ℕ := {4049}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl254 {P : Finset ℕ} (h : Rules 254 P) : False := by
  have z0 : 509∈P := h.initial 509 p509 (by decide) (by decide +kernel)
  let S : Finset ℕ := {509}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem excl255 {P : Finset ℕ} (h : Rules 255 P) : False := by
  have z0 : 307∈P := h.initial 307 p307 (by decide) (by decide +kernel)
  let S : Finset ℕ := {307}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 5000000 in
/-- Every hypothetical balance has exponent of two strictly greater than 255. -/
theorem balance_exponent {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (E : (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*∏p∈P,p) : 255 < m := by
  by_contra! bound
  have h := rules pr E
  interval_cases m
  · exact excl0 h
  · exact excl1 h
  · exact excl2 h
  · exact excl3 h
  · exact excl4 h
  · exact excl5 h
  · exact excl6 h
  · exact excl7 h
  · exact excl8 h
  · exact excl9 h
  · exact excl10 h
  · exact excl11 h
  · exact excl12 h
  · exact excl13 h
  · exact excl14 h
  · exact excl15 h
  · exact excl16 h
  · exact excl17 h
  · exact excl18 h
  · exact excl19 h
  · exact excl20 h
  · exact excl21 h
  · exact excl22 h
  · exact excl23 h
  · exact excl24 h
  · exact excl25 h
  · exact excl26 h
  · exact excl27 h
  · exact excl28 h
  · exact excl29 h
  · exact excl30 h
  · exact excl31 h
  · exact excl32 h
  · exact excl33 h
  · exact excl34 h
  · exact excl35 h
  · exact excl36 h
  · exact excl37 h
  · exact excl38 h
  · exact excl39 h
  · exact excl40 h
  · exact excl41 h
  · exact excl42 h
  · exact excl43 h
  · exact excl44 h
  · exact excl45 h
  · exact excl46 h
  · exact excl47 h
  · exact excl48 h
  · exact excl49 h
  · exact excl50 h
  · exact excl51 h
  · exact excl52 h
  · exact excl53 h
  · exact excl54 h
  · exact excl55 h
  · exact excl56 h
  · exact excl57 h
  · exact excl58 h
  · exact excl59 h
  · exact excl60 h
  · exact excl61 h
  · exact excl62 h
  · exact excl63 h
  · exact excl64 h
  · exact excl65 h
  · exact excl66 h
  · exact excl67 h
  · exact excl68 h
  · exact excl69 h
  · exact excl70 h
  · exact excl71 h
  · exact excl72 h
  · exact excl73 h
  · exact excl74 h
  · exact excl75 h
  · exact excl76 h
  · exact excl77 h
  · exact excl78 h
  · exact excl79 h
  · exact excl80 h
  · exact excl81 h
  · exact excl82 h
  · exact excl83 h
  · exact excl84 h
  · exact excl85 h
  · exact excl86 h
  · exact excl87 h
  · exact excl88 h
  · exact excl89 h
  · exact excl90 h
  · exact excl91 h
  · exact excl92 h
  · exact excl93 h
  · exact excl94 h
  · exact excl95 h
  · exact excl96 h
  · exact excl97 h
  · exact excl98 h
  · exact excl99 h
  · exact excl100 h
  · exact excl101 h
  · exact excl102 h
  · exact excl103 h
  · exact excl104 h
  · exact excl105 h
  · exact excl106 h
  · exact excl107 h
  · exact excl108 h
  · exact excl109 h
  · exact excl110 h
  · exact excl111 h
  · exact excl112 h
  · exact excl113 h
  · exact excl114 h
  · exact excl115 h
  · exact excl116 h
  · exact excl117 h
  · exact excl118 h
  · exact excl119 h
  · exact excl120 h
  · exact excl121 h
  · exact excl122 h
  · exact excl123 h
  · exact excl124 h
  · exact excl125 h
  · exact excl126 h
  · exact excl127 h
  · exact excl128 h
  · exact excl129 h
  · exact excl130 h
  · exact excl131 h
  · exact excl132 h
  · exact excl133 h
  · exact excl134 h
  · exact excl135 h
  · exact excl136 h
  · exact excl137 h
  · exact excl138 h
  · exact excl139 h
  · exact excl140 h
  · exact excl141 h
  · exact excl142 h
  · exact excl143 h
  · exact excl144 h
  · exact excl145 h
  · exact excl146 h
  · exact excl147 h
  · exact excl148 h
  · exact excl149 h
  · exact excl150 h
  · exact excl151 h
  · exact excl152 h
  · exact excl153 h
  · exact excl154 h
  · exact excl155 h
  · exact excl156 h
  · exact excl157 h
  · exact excl158 h
  · exact excl159 h
  · exact excl160 h
  · exact excl161 h
  · exact excl162 h
  · exact excl163 h
  · exact excl164 h
  · exact excl165 h
  · exact excl166 h
  · exact excl167 h
  · exact excl168 h
  · exact excl169 h
  · exact excl170 h
  · exact excl171 h
  · exact excl172 h
  · exact excl173 h
  · exact excl174 h
  · exact excl175 h
  · exact excl176 h
  · exact excl177 h
  · exact excl178 h
  · exact excl179 h
  · exact excl180 h
  · exact excl181 h
  · exact excl182 h
  · exact excl183 h
  · exact excl184 h
  · exact excl185 h
  · exact excl186 h
  · exact excl187 h
  · exact excl188 h
  · exact excl189 h
  · exact excl190 h
  · exact excl191 h
  · exact excl192 h
  · exact excl193 h
  · exact excl194 h
  · exact excl195 h
  · exact excl196 h
  · exact excl197 h
  · exact excl198 h
  · exact excl199 h
  · exact excl200 h
  · exact excl201 h
  · exact excl202 h
  · exact excl203 h
  · exact excl204 h
  · exact excl205 h
  · exact excl206 h
  · exact excl207 h
  · exact excl208 h
  · exact excl209 h
  · exact excl210 h
  · exact excl211 h
  · exact excl212 h
  · exact excl213 h
  · exact excl214 h
  · exact excl215 h
  · exact excl216 h
  · exact excl217 h
  · exact excl218 h
  · exact excl219 h
  · exact excl220 h
  · exact excl221 h
  · exact excl222 h
  · exact excl223 h
  · exact excl224 h
  · exact excl225 h
  · exact excl226 h
  · exact excl227 h
  · exact excl228 h
  · exact excl229 h
  · exact excl230 h
  · exact excl231 h
  · exact excl232 h
  · exact excl233 h
  · exact excl234 h
  · exact excl235 h
  · exact excl236 h
  · exact excl237 h
  · exact excl238 h
  · exact excl239 h
  · exact excl240 h
  · exact excl241 h
  · exact excl242 h
  · exact excl243 h
  · exact excl244 h
  · exact excl245 h
  · exact excl246 h
  · exact excl247 h
  · exact excl248 h
  · exact excl249 h
  · exact excl250 h
  · exact excl251 h
  · exact excl252 h
  · exact excl253 h
  · exact excl254 h
  · exact excl255 h

theorem unitary_exponent {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7) :
    255<padicValNat 2 n := by
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance perfect onlyThree exp
  apply balance_exponent (P:=P) ?_ E
  intro p hp
  have ⟨prime,notTwo⟩ := pr p hp
  have notThree : p≠3 := fun eq => no3 (eq ▸ hp)
  have lower := prime.two_le
  exact ⟨prime,by omega⟩


set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

/- The additional seed factors are drawn from the Cunningham Project and from a bounded search. Known factorizations from FactorDB supply further hints. Each fact used below is re-proved in Lean. -/

namespace LargerPrimes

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

theorem verifiedPrime (p a : ℕ) (factors : List ℕ) (bound : p<2^512)
    (factorization : factors.prod=p-1) (primeFactors : certified factors)
    (full : squarePower (a : ZMod p) (p-1) 512=1)
    (properPowers : factors.all (fun q => decide (squarePower (a : ZMod p) ((p-1)/q) 512≠1))=true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [squarePower_eq _ (by omega)] at full
  · intro q hq dv
    have m := member_of_prime_dvd hq primeFactors (factorization ▸ dv)
    have chk := of_decide_eq_true (List.all_eq_true.mp properPowers q m)
    have small := Nat.div_le_self (p-1) q
    rwa [squarePower_eq _ (by omega)] at chk

end LargerPrimes
private structure OddRules (d : ℕ) (P : Finset ℕ) : Prop where
  initial : ∀q, q.Prime → 3<q → q∣seed d → q∈P
  next : ∀q, q.Prime → 3<q → ∀p∈P,q∣p+1 → q∈P
  three : ∀S⊆P, ¬3^8∣mass d S
  square : ∀q, q.Prime → 3<q → ∀S⊆P, ¬q*q∣mass d S

private theorem descend {d w : ℕ} {P : Finset ℕ} (hw : Odd w)
    (h : Rules (d*w) P) : OddRules d P := by
  have base : 2^d+1 ∣ 2^(d*w)+1 := by
    simpa only [pow_mul,one_pow] using hw.nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1
  have sd : seed d ∣ seed (d*w) := Nat.mul_dvd_mul base (dvd_refl _)
  have md (S : Finset ℕ) : mass d S ∣ mass (d*w) S := Nat.mul_dvd_mul sd (dvd_refl _)
  exact ⟨fun q pq gt dv => h.initial q pq gt (dv.trans sd),h.next,
    fun S sub dv => h.three S sub (dv.trans (md S)),
    fun q pq gt S sub dv => h.square q pq gt S sub (dv.trans (md S))⟩

private theorem p719 : Nat.Prime 719 := by norm_num

private theorem p16747 : Nat.Prime 16747 :=
  LargerPrimes.verifiedPrime 16747 2 [2, 3, 2791] (by decide) (by decide)
    ⟨p2,p3,p2791,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3853149761 : Nat.Prime 3853149761 :=
  LargerPrimes.verifiedPrime 3853149761 6 [2, 2, 2, 2, 2, 2, 5, 719, 16747] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p719,p16747,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1238926361552897 : Nat.Prime 1238926361552897 :=
  LargerPrimes.verifiedPrime 1238926361552897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 157, 3853149761] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p157,p3853149761,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18773 : Nat.Prime 18773 :=
  LargerPrimes.verifiedPrime 18773 2 [2, 2, 13, 19, 19] (by decide) (by decide)
    ⟨p2,p2,p13,p19,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p75403 : Nat.Prime 75403 :=
  LargerPrimes.verifiedPrime 75403 3 [2, 3, 3, 59, 71] (by decide) (by decide)
    ⟨p2,p3,p3,p59,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p611065913 : Nat.Prime 611065913 :=
  LargerPrimes.verifiedPrime 611065913 3 [2, 2, 2, 1013, 75403] (by decide) (by decide)
    ⟨p2,p2,p2,p1013,p75403,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p206487726925483 : Nat.Prime 206487726925483 :=
  LargerPrimes.verifiedPrime 206487726925483 2 [2, 3, 3, 18773, 611065913] (by decide) (by decide)
    ⟨p2,p3,p3,p18773,p611065913,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11621 : Nat.Prime 11621 :=
  LargerPrimes.verifiedPrime 11621 2 [2, 2, 5, 7, 83] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p11903 : Nat.Prime 11903 :=
  LargerPrimes.verifiedPrime 11903 5 [2, 11, 541] (by decide) (by decide)
    ⟨p2,p11,p541,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p71419 : Nat.Prime 71419 :=
  LargerPrimes.verifiedPrime 71419 2 [2, 3, 11903] (by decide) (by decide)
    ⟨p2,p3,p11903,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p857029 : Nat.Prime 857029 :=
  LargerPrimes.verifiedPrime 857029 6 [2, 2, 3, 71419] (by decide) (by decide)
    ⟨p2,p2,p3,p71419,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p37239639534523 : Nat.Prime 37239639534523 :=
  LargerPrimes.verifiedPrime 37239639534523 3 [2, 3, 3, 3, 31, 101, 257, 857029] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p31,p101,p257,p857029,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3433 : Nat.Prime 3433 := by norm_num

private theorem p1283 : Nat.Prime 1283 := by norm_num

private theorem p71849 : Nat.Prime 71849 :=
  LargerPrimes.verifiedPrime 71849 3 [2, 2, 2, 7, 1283] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p1283,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p143699 : Nat.Prime 143699 :=
  LargerPrimes.verifiedPrime 143699 2 [2, 71849] (by decide) (by decide)
    ⟨p2,p71849,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1329987126233 : Nat.Prime 1329987126233 :=
  LargerPrimes.verifiedPrime 1329987126233 3 [2, 2, 2, 337, 3433, 143699] (by decide) (by decide)
    ⟨p2,p2,p2,p337,p3433,p143699,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p28151 : Nat.Prime 28151 :=
  LargerPrimes.verifiedPrime 28151 7 [2, 5, 5, 563] (by decide) (by decide)
    ⟨p2,p5,p5,p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p302851 : Nat.Prime 302851 :=
  LargerPrimes.verifiedPrime 302851 2 [2, 3, 3, 5, 5, 673] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p5,p673,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p17051117003 : Nat.Prime 17051117003 :=
  LargerPrimes.verifiedPrime 17051117003 2 [2, 28151, 302851] (by decide) (by decide)
    ⟨p2,p28151,p302851,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8147 : Nat.Prime 8147 := by norm_num

private theorem p128657 : Nat.Prime 128657 :=
  LargerPrimes.verifiedPrime 128657 6 [2, 2, 2, 2, 11, 17, 43] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p11,p17,p43,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p269665073 : Nat.Prime 269665073 :=
  LargerPrimes.verifiedPrime 269665073 3 [2, 2, 2, 2, 131, 128657] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p131,p128657,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3313 : Nat.Prime 3313 := by norm_num

private theorem p2140199 : Nat.Prime 2140199 :=
  LargerPrimes.verifiedPrime 2140199 19 [2, 17, 19, 3313] (by decide) (by decide)
    ⟨p2,p17,p19,p3313,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1579 : Nat.Prime 1579 := by norm_num

private theorem p75041 : Nat.Prime 75041 :=
  LargerPrimes.verifiedPrime 75041 3 [2, 2, 2, 2, 2, 5, 7, 67] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p7,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p32873221 : Nat.Prime 32873221 :=
  LargerPrimes.verifiedPrime 32873221 6 [2, 2, 3, 3, 5, 181, 1009] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p5,p181,p1009,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2081 : Nat.Prime 2081 := by norm_num

private theorem p4220269 : Nat.Prime 4220269 :=
  LargerPrimes.verifiedPrime 4220269 14 [2, 2, 3, 13, 13, 2081] (by decide) (by decide)
    ⟨p2,p2,p3,p13,p13,p2081,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p369054083513 : Nat.Prime 369054083513 :=
  LargerPrimes.verifiedPrime 369054083513 3 [2, 2, 2, 17, 643, 4220269] (by decide) (by decide)
    ⟨p2,p2,p2,p17,p643,p4220269,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p424255915796187428893811 : Nat.Prime 424255915796187428893811 :=
  LargerPrimes.verifiedPrime 424255915796187428893811 7 [2, 5, 13, 269, 32873221, 369054083513] (by decide) (by decide)
    ⟨p2,p5,p13,p269,p32873221,p369054083513,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13513 : Nat.Prime 13513 :=
  LargerPrimes.verifiedPrime 13513 5 [2, 2, 2, 3, 563] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4259 : Nat.Prime 4259 := by norm_num

private theorem p232513 : Nat.Prime 232513 :=
  LargerPrimes.verifiedPrime 232513 10 [2, 2, 2, 2, 2, 2, 3, 7, 173] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p446424961 : Nat.Prime 446424961 :=
  LargerPrimes.verifiedPrime 446424961 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 232513] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p232513,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p115417966565804897 : Nat.Prime 115417966565804897 :=
  LargerPrimes.verifiedPrime 115417966565804897 3 [2, 2, 2, 2, 2, 7, 271, 4259, 446424961] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p7,p271,p4259,p446424961,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5197 : Nat.Prime 5197 := by norm_num

private theorem p5881 : Nat.Prime 5881 := by norm_num

private theorem p1620174156571 : Nat.Prime 1620174156571 :=
  LargerPrimes.verifiedPrime 1620174156571 11 [2, 3, 3, 5, 19, 31, 5197, 5881] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p19,p31,p5197,p5881,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20707 : Nat.Prime 20707 :=
  LargerPrimes.verifiedPrime 20707 5 [2, 3, 7, 17, 29] (by decide) (by decide)
    ⟨p2,p3,p7,p17,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11399 : Nat.Prime 11399 :=
  LargerPrimes.verifiedPrime 11399 11 [2, 41, 139] (by decide) (by decide)
    ⟨p2,p41,p139,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p889123 : Nat.Prime 889123 :=
  LargerPrimes.verifiedPrime 889123 2 [2, 3, 13, 11399] (by decide) (by decide)
    ⟨p2,p3,p13,p11399,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p405043539143 : Nat.Prime 405043539143 :=
  LargerPrimes.verifiedPrime 405043539143 5 [2, 11, 20707, 889123] (by decide) (by decide)
    ⟨p2,p11,p20707,p889123,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5441 : Nat.Prime 5441 := by norm_num

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p189061 : Nat.Prime 189061 :=
  LargerPrimes.verifiedPrime 189061 10 [2, 2, 3, 5, 23, 137] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p23,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p94531 : Nat.Prime 94531 :=
  LargerPrimes.verifiedPrime 94531 10 [2, 3, 5, 23, 137] (by decide) (by decide)
    ⟨p2,p3,p5,p23,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p23633 : Nat.Prime 23633 :=
  LargerPrimes.verifiedPrime 23633 5 [2, 2, 2, 2, 7, 211] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p7,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p4703 : Nat.Prime 4703 := by norm_num

private theorem p16417 : Nat.Prime 16417 :=
  LargerPrimes.verifiedPrime 16417 10 [2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p25792643401363 : Nat.Prime 25792643401363 :=
  LargerPrimes.verifiedPrime 25792643401363 3 [2, 3, 3, 67, 277, 4703, 16417] (by decide) (by decide)
    ⟨p2,p3,p3,p67,p277,p4703,p16417,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5051 : Nat.Prime 5051 := by norm_num

private theorem p62228321 : Nat.Prime 62228321 :=
  LargerPrimes.verifiedPrime 62228321 3 [2, 2, 2, 2, 2, 5, 7, 11, 5051] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p7,p11,p5051,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1408349 : Nat.Prime 1408349 :=
  LargerPrimes.verifiedPrime 1408349 3 [2, 2, 17, 139, 149] (by decide) (by decide)
    ⟨p2,p2,p17,p139,p149,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9258961 : Nat.Prime 9258961 :=
  LargerPrimes.verifiedPrime 9258961 14 [2, 2, 2, 2, 3, 5, 173, 223] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p173,p223,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5203536083 : Nat.Prime 5203536083 :=
  LargerPrimes.verifiedPrime 5203536083 5 [2, 281, 9258961] (by decide) (by decide)
    ⟨p2,p281,p9258961,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p94349 : Nat.Prime 94349 :=
  LargerPrimes.verifiedPrime 94349 2 [2, 2, 103, 229] (by decide) (by decide)
    ⟨p2,p2,p103,p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p144542669 : Nat.Prime 144542669 :=
  LargerPrimes.verifiedPrime 144542669 2 [2, 2, 383, 94349] (by decide) (by decide)
    ⟨p2,p2,p383,p94349,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1699 : Nat.Prime 1699 := by norm_num

private theorem p2273 : Nat.Prime 2273 := by norm_num

private theorem p79187 : Nat.Prime 79187 :=
  LargerPrimes.verifiedPrime 79187 5 [2, 17, 17, 137] (by decide) (by decide)
    ⟨p2,p17,p17,p137,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6599 : Nat.Prime 6599 := by norm_num

private theorem p2347 : Nat.Prime 2347 := by norm_num

private theorem p26717 : Nat.Prime 26717 :=
  LargerPrimes.verifiedPrime 26717 2 [2, 2, 6679] (by decide) (by decide)
    ⟨p2,p2,p6679,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9973 : Nat.Prime 9973 := by norm_num

private theorem p1416167 : Nat.Prime 1416167 :=
  LargerPrimes.verifiedPrime 1416167 5 [2, 71, 9973] (by decide) (by decide)
    ⟨p2,p71,p9973,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p19602880710043505617 : Nat.Prime 19602880710043505617 :=
  LargerPrimes.verifiedPrime 19602880710043505617 11 [2, 2, 2, 2, 3, 3, 3, 7, 73, 2347, 26717, 1416167] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p3,p7,p73,p2347,p26717,p1416167,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p587 : Nat.Prime 587 := by norm_num

private theorem p80513 : Nat.Prime 80513 :=
  LargerPrimes.verifiedPrime 80513 3 [2, 2, 2, 2, 2, 2, 2, 17, 37] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1789 : Nat.Prime 1789 := by norm_num

private theorem p362953 : Nat.Prime 362953 :=
  LargerPrimes.verifiedPrime 362953 5 [2, 2, 2, 3, 3, 71, 71] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p71,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p2309 : Nat.Prime 2309 := by norm_num

private theorem p1445711081 : Nat.Prime 1445711081 :=
  LargerPrimes.verifiedPrime 1445711081 3 [2, 2, 2, 5, 11, 1423, 2309] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p11,p1423,p2309,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1049450347964387 : Nat.Prime 1049450347964387 :=
  LargerPrimes.verifiedPrime 1049450347964387 2 [2, 362953, 1445711081] (by decide) (by decide)
    ⟨p2,p362953,p1445711081,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  LargerPrimes.verifiedPrime 4373689270176379261201 31 [2, 2, 2, 2, 3, 5, 5, 23, 151, 1049450347964387] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p5,p23,p151,p1049450347964387,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p228223 : Nat.Prime 228223 :=
  LargerPrimes.verifiedPrime 228223 5 [2, 3, 3, 31, 409] (by decide) (by decide)
    ⟨p2,p3,p3,p31,p409,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p214561 : Nat.Prime 214561 :=
  LargerPrimes.verifiedPrime 214561 19 [2, 2, 2, 2, 2, 3, 3, 5, 149] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p149,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p973248697 : Nat.Prime 973248697 :=
  LargerPrimes.verifiedPrime 973248697 10 [2, 2, 2, 3, 3, 3, 3, 7, 214561] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p3,p7,p214561,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8069537398849408231 : Nat.Prime 8069537398849408231 :=
  LargerPrimes.verifiedPrime 8069537398849408231 3 [2, 3, 5, 7, 173, 228223, 973248697] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p173,p228223,p973248697,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p4481 : Nat.Prime 4481 := by norm_num

private theorem p349519 : Nat.Prime 349519 :=
  LargerPrimes.verifiedPrime 349519 6 [2, 3, 13, 4481] (by decide) (by decide)
    ⟨p2,p3,p13,p4481,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p179781388993 : Nat.Prime 179781388993 :=
  LargerPrimes.verifiedPrime 179781388993 5 [2, 2, 2, 2, 2, 2, 3, 3, 19, 47, 349519] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p19,p47,p349519,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4999 : Nat.Prime 4999 := by norm_num

private theorem p5538893 : Nat.Prime 5538893 :=
  LargerPrimes.verifiedPrime 5538893 2 [2, 2, 277, 4999] (by decide) (by decide)
    ⟨p2,p2,p277,p4999,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p70183 : Nat.Prime 70183 :=
  LargerPrimes.verifiedPrime 70183 3 [2, 3, 3, 7, 557] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p557,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1249678499 : Nat.Prime 1249678499 :=
  LargerPrimes.verifiedPrime 1249678499 6 [2, 29, 307, 70183] (by decide) (by decide)
    ⟨p2,p29,p307,p70183,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p39439 : Nat.Prime 39439 :=
  LargerPrimes.verifiedPrime 39439 3 [2, 3, 3, 7, 313] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p313,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6203 : Nat.Prime 6203 := by norm_num

private theorem p148873 : Nat.Prime 148873 :=
  LargerPrimes.verifiedPrime 148873 11 [2, 2, 2, 3, 6203] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p6203,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p88079 : Nat.Prime 88079 :=
  LargerPrimes.verifiedPrime 88079 31 [2, 47, 937] (by decide) (by decide)
    ⟨p2,p47,p937,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p516319099 : Nat.Prime 516319099 :=
  LargerPrimes.verifiedPrime 516319099 2 [2, 3, 977, 88079] (by decide) (by decide)
    ⟨p2,p3,p977,p88079,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p441710011 : Nat.Prime 441710011 :=
  LargerPrimes.verifiedPrime 441710011 2 [2, 3, 3, 3, 3, 5, 7, 7, 31, 359] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p5,p7,p7,p31,p359,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p104179 : Nat.Prime 104179 :=
  LargerPrimes.verifiedPrime 104179 2 [2, 3, 97, 179] (by decide) (by decide)
    ⟨p2,p3,p97,p179,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6667457 : Nat.Prime 6667457 :=
  LargerPrimes.verifiedPrime 6667457 3 [2, 2, 2, 2, 2, 2, 104179] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p104179,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p17670495028872163 : Nat.Prime 17670495028872163 :=
  LargerPrimes.verifiedPrime 17670495028872163 2 [2, 3, 441710011, 6667457] (by decide) (by decide)
    ⟨p2,p3,p441710011,p6667457,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p32027 : Nat.Prime 32027 :=
  LargerPrimes.verifiedPrime 32027 2 [2, 67, 239] (by decide) (by decide)
    ⟨p2,p67,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4871 : Nat.Prime 4871 := by norm_num

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p126311 : Nat.Prime 126311 :=
  LargerPrimes.verifiedPrime 126311 23 [2, 5, 17, 743] (by decide) (by decide)
    ⟨p2,p5,p17,p743,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p406072181461 : Nat.Prime 406072181461 :=
  LargerPrimes.verifiedPrime 406072181461 2 [2, 2, 3, 5, 11, 4871, 126311] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p11,p4871,p126311,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p42007034230754173811 : Nat.Prime 42007034230754173811 :=
  LargerPrimes.verifiedPrime 42007034230754173811 2 [2, 5, 17, 19, 32027, 406072181461] (by decide) (by decide)
    ⟨p2,p5,p17,p19,p32027,p406072181461,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p2063 : Nat.Prime 2063 := by norm_num

private theorem p337837 : Nat.Prime 337837 :=
  LargerPrimes.verifiedPrime 337837 5 [2, 2, 3, 47, 599] (by decide) (by decide)
    ⟨p2,p2,p3,p47,p599,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1393915463 : Nat.Prime 1393915463 :=
  LargerPrimes.verifiedPrime 1393915463 5 [2, 2063, 337837] (by decide) (by decide)
    ⟨p2,p2063,p337837,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1262887409479 : Nat.Prime 1262887409479 :=
  LargerPrimes.verifiedPrime 1262887409479 6 [2, 3, 151, 1393915463] (by decide) (by decide)
    ⟨p2,p3,p151,p1393915463,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2671 : Nat.Prime 2671 := by norm_num

private theorem p363257 : Nat.Prime 363257 :=
  LargerPrimes.verifiedPrime 363257 3 [2, 2, 2, 17, 2671] (by decide) (by decide)
    ⟨p2,p2,p2,p17,p2671,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p810861401403659 : Nat.Prime 810861401403659 :=
  LargerPrimes.verifiedPrime 810861401403659 2 [2, 11, 11, 31, 67, 4441, 363257] (by decide) (by decide)
    ⟨p2,p11,p11,p31,p67,p4441,p363257,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 :=
  LargerPrimes.verifiedPrime 1292321638187455252994177180183 5 [2, 631, 1262887409479, 810861401403659] (by decide) (by decide)
    ⟨p2,p631,p1262887409479,p810861401403659,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 :=
  LargerPrimes.verifiedPrime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 7 [2, 2, 2, 3, 311, 39439, 148873, 516319099, 17670495028872163, 42007034230754173811, 1292321638187455252994177180183] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p311,p39439,p148873,p516319099,p17670495028872163,p42007034230754173811,p1292321638187455252994177180183,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p3121 : Nat.Prime 3121 := by norm_num

private theorem p21841 : Nat.Prime 21841 :=
  LargerPrimes.verifiedPrime 21841 11 [2, 2, 2, 2, 3, 5, 7, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p7,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1237 : Nat.Prime 1237 := by norm_num

private theorem p49481 : Nat.Prime 49481 :=
  LargerPrimes.verifiedPrime 49481 3 [2, 2, 2, 5, 1237] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p1237,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p308761441 : Nat.Prime 308761441 :=
  LargerPrimes.verifiedPrime 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p5,p13,p49481,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p90841 : Nat.Prime 90841 :=
  LargerPrimes.verifiedPrime 90841 17 [2, 2, 2, 3, 5, 757] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p757,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 :=
  LargerPrimes.verifiedPrime 84159375948762099254554456081 83 [2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 90841, 137089] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p257,p421,p673,p859,p90841,p137089,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  LargerPrimes.verifiedPrime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 7 [2, 3, 5, 7, 13, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 121369, 858001, 22366891, 308761441, 84159375948762099254554456081] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p13,p13,p17,p53,p79,p157,p241,p313,p1249,p1613,p2731,p3121,p8191,p21841,p121369,p858001,p22366891,p308761441,p84159375948762099254554456081,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2790467761 : Nat.Prime 2790467761 :=
  LargerPrimes.verifiedPrime 2790467761 41 [2, 2, 2, 2, 3, 5, 103, 157, 719] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p103,p157,p719,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1493 : Nat.Prime 1493 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p934517 : Nat.Prime 934517 :=
  LargerPrimes.verifiedPrime 934517 2 [2, 2, 11, 67, 317] (by decide) (by decide)
    ⟨p2,p2,p11,p67,p317,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p787 : Nat.Prime 787 := by norm_num

private theorem p994769 : Nat.Prime 994769 :=
  LargerPrimes.verifiedPrime 994769 3 [2, 2, 2, 2, 79, 787] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p79,p787,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p326330579 : Nat.Prime 326330579 :=
  LargerPrimes.verifiedPrime 326330579 7 [2, 7, 23, 23, 139, 317] (by decide) (by decide)
    ⟨p2,p7,p23,p23,p139,p317,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p653 : Nat.Prime 653 := by norm_num

private theorem p70313 : Nat.Prime 70313 :=
  LargerPrimes.verifiedPrime 70313 3 [2, 2, 2, 11, 17, 47] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p17,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p140627 : Nat.Prime 140627 :=
  LargerPrimes.verifiedPrime 140627 2 [2, 70313] (by decide) (by decide)
    ⟨p2,p70313,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p12239719573537 : Nat.Prime 12239719573537 :=
  LargerPrimes.verifiedPrime 12239719573537 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13, 41, 140627] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p7,p13,p41,p140627,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p797 : Nat.Prime 797 := by norm_num

private theorem p14347 : Nat.Prime 14347 :=
  LargerPrimes.verifiedPrime 14347 3 [2, 3, 3, 797] (by decide) (by decide)
    ⟨p2,p3,p3,p797,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p260541521 : Nat.Prime 260541521 :=
  LargerPrimes.verifiedPrime 260541521 3 [2, 2, 2, 2, 5, 227, 14347] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p227,p14347,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p27259 : Nat.Prime 27259 :=
  LargerPrimes.verifiedPrime 27259 2 [2, 3, 7, 11, 59] (by decide) (by decide)
    ⟨p2,p3,p7,p11,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2983001129 : Nat.Prime 2983001129 :=
  LargerPrimes.verifiedPrime 2983001129 3 [2, 2, 2, 103, 331, 10937] (by decide) (by decide)
    ⟨p2,p2,p2,p103,p331,p10937,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p10909 : Nat.Prime 10909 :=
  LargerPrimes.verifiedPrime 10909 2 [2, 2, 3, 3, 3, 101] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11717 : Nat.Prime 11717 :=
  LargerPrimes.verifiedPrime 11717 2 [2, 2, 29, 101] (by decide) (by decide)
    ⟨p2,p2,p29,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p490520489 : Nat.Prime 490520489 :=
  LargerPrimes.verifiedPrime 490520489 3 [2, 2, 2, 5233, 11717] (by decide) (by decide)
    ⟨p2,p2,p2,p5233,p11717,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p580837 : Nat.Prime 580837 :=
  LargerPrimes.verifiedPrime 580837 5 [2, 2, 3, 97, 499] (by decide) (by decide)
    ⟨p2,p2,p3,p97,p499,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p859638761 : Nat.Prime 859638761 :=
  LargerPrimes.verifiedPrime 859638761 3 [2, 2, 2, 5, 37, 580837] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p37,p580837,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6877110089 : Nat.Prime 6877110089 :=
  LargerPrimes.verifiedPrime 6877110089 3 [2, 2, 2, 859638761] (by decide) (by decide)
    ⟨p2,p2,p2,p859638761,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p715219449257 : Nat.Prime 715219449257 :=
  LargerPrimes.verifiedPrime 715219449257 3 [2, 2, 2, 13, 6877110089] (by decide) (by decide)
    ⟨p2,p2,p2,p13,p6877110089,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p659 : Nat.Prime 659 := by norm_num

private theorem p226697 : Nat.Prime 226697 :=
  LargerPrimes.verifiedPrime 226697 3 [2, 2, 2, 43, 659] (by decide) (by decide)
    ⟨p2,p2,p2,p43,p659,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p53807065687951 : Nat.Prime 53807065687951 :=
  LargerPrimes.verifiedPrime 53807065687951 6 [2, 3, 5, 5, 47, 131, 257, 226697] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p47,p131,p257,p226697,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p692709477974487648734443327 : Nat.Prime 692709477974487648734443327 :=
  LargerPrimes.verifiedPrime 692709477974487648734443327 3 [2, 3, 3, 715219449257, 53807065687951] (by decide) (by decide)
    ⟨p2,p3,p3,p715219449257,p53807065687951,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 :=
  LargerPrimes.verifiedPrime 14767689550320172808742174828062347720350769 7 [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p83,p10909,p490520489,p692709477974487648734443327,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3119 : Nat.Prime 3119 := by norm_num

private theorem p75005713 : Nat.Prime 75005713 :=
  LargerPrimes.verifiedPrime 75005713 5 [2, 2, 2, 2, 3, 3, 167, 3119] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p167,p3119,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21569 : Nat.Prime 21569 :=
  LargerPrimes.verifiedPrime 21569 3 [2, 2, 2, 2, 2, 2, 337] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p337,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4129 : Nat.Prime 4129 := by norm_num

private theorem p13625405957 : Nat.Prime 13625405957 :=
  LargerPrimes.verifiedPrime 13625405957 3 [2, 2, 17, 59, 67, 173, 293] (by decide) (by decide)
    ⟨p2,p2,p17,p59,p67,p173,p293,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1361 : Nat.Prime 1361 := by norm_num

private theorem p10889 : Nat.Prime 10889 :=
  LargerPrimes.verifiedPrime 10889 3 [2, 2, 2, 1361] (by decide) (by decide)
    ⟨p2,p2,p2,p1361,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p52811651 : Nat.Prime 52811651 :=
  LargerPrimes.verifiedPrime 52811651 2 [2, 5, 5, 97, 10889] (by decide) (by decide)
    ⟨p2,p5,p5,p97,p10889,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4153 : Nat.Prime 4153 := by norm_num

private theorem p730753 : Nat.Prime 730753 :=
  LargerPrimes.verifiedPrime 730753 5 [2, 2, 2, 2, 2, 2, 2, 3, 11, 173] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p11,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1505447 : Nat.Prime 1505447 :=
  LargerPrimes.verifiedPrime 1505447 5 [2, 19, 173, 229] (by decide) (by decide)
    ⟨p2,p19,p173,p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p31751 : Nat.Prime 31751 :=
  LargerPrimes.verifiedPrime 31751 11 [2, 5, 5, 5, 127] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p635021 : Nat.Prime 635021 :=
  LargerPrimes.verifiedPrime 635021 2 [2, 2, 5, 31751] (by decide) (by decide)
    ⟨p2,p2,p5,p31751,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p35374479827 : Nat.Prime 35374479827 :=
  LargerPrimes.verifiedPrime 35374479827 7 [2, 7, 23, 173, 635021] (by decide) (by decide)
    ⟨p2,p7,p23,p173,p635021,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3181 : Nat.Prime 3181 := by norm_num

private theorem p487 : Nat.Prime 487 := by norm_num

private theorem p37987 : Nat.Prime 37987 :=
  LargerPrimes.verifiedPrime 37987 5 [2, 3, 13, 487] (by decide) (by decide)
    ⟨p2,p3,p13,p487,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1676281 : Nat.Prime 1676281 :=
  LargerPrimes.verifiedPrime 1676281 7 [2, 2, 2, 3, 5, 61, 229] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p61,p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p70084436712553223 : Nat.Prime 70084436712553223 :=
  LargerPrimes.verifiedPrime 70084436712553223 5 [2, 173, 3181, 37987, 1676281] (by decide) (by decide)
    ⟨p2,p173,p3181,p37987,p1676281,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p179299534877 : Nat.Prime 179299534877 :=
  LargerPrimes.verifiedPrime 179299534877 2 [2, 2, 7, 11, 53, 73, 379, 397] (by decide) (by decide)
    ⟨p2,p2,p7,p11,p53,p73,p379,p397,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  LargerPrimes.verifiedPrime 155285743288572277679887 7 [2, 3, 7, 37, 37, 83, 173, 1049, 179299534877] (by decide) (by decide)
    ⟨p2,p3,p7,p37,p37,p83,p173,p1049,p179299534877,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p22541 : Nat.Prime 22541 :=
  LargerPrimes.verifiedPrime 22541 3 [2, 2, 5, 7, 7, 23] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p7,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p110491 : Nat.Prime 110491 :=
  LargerPrimes.verifiedPrime 110491 2 [2, 3, 5, 29, 127] (by decide) (by decide)
    ⟨p2,p3,p5,p29,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p39041 : Nat.Prime 39041 :=
  LargerPrimes.verifiedPrime 39041 3 [2, 2, 2, 2, 2, 2, 2, 5, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p28046273581 : Nat.Prime 28046273581 :=
  LargerPrimes.verifiedPrime 28046273581 2 [2, 2, 3, 3, 5, 13, 307, 39041] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p5,p13,p307,p39041,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1643464247728189221623609 : Nat.Prime 1643464247728189221623609 :=
  LargerPrimes.verifiedPrime 1643464247728189221623609 3 [2, 2, 2, 17, 173, 22541, 110491, 28046273581] (by decide) (by decide)
    ⟨p2,p2,p2,p17,p173,p22541,p110491,p28046273581,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 :=
  LargerPrimes.verifiedPrime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 5 [2, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609] (by decide) (by decide)
    ⟨p2,p347,p4153,p730753,p1505447,p35374479827,p47635010587,p70084436712553223,p155285743288572277679887,p1643464247728189221623609,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p3617 : Nat.Prime 3617 := by norm_num

private theorem p131282633 : Nat.Prime 131282633 :=
  LargerPrimes.verifiedPrime 131282633 3 [2, 2, 2, 13, 349, 3617] (by decide) (by decide)
    ⟨p2,p2,p2,p13,p349,p3617,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3125777 : Nat.Prime 3125777 :=
  LargerPrimes.verifiedPrime 3125777 3 [2, 2, 2, 2, 347, 563] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p347,p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p520963 : Nat.Prime 520963 :=
  LargerPrimes.verifiedPrime 520963 2 [2, 3, 13, 6679] (by decide) (by decide)
    ⟨p2,p3,p13,p6679,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p130241 : Nat.Prime 130241 :=
  LargerPrimes.verifiedPrime 130241 3 [2, 2, 2, 2, 2, 2, 5, 11, 37] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p37,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1325771 : Nat.Prime 1325771 :=
  LargerPrimes.verifiedPrime 1325771 2 [2, 5, 233, 569] (by decide) (by decide)
    ⟨p2,p5,p233,p569,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p947 : Nat.Prime 947 := by norm_num

private theorem p431833 : Nat.Prime 431833 :=
  LargerPrimes.verifiedPrime 431833 5 [2, 2, 2, 3, 19, 947] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p19,p947,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p22165207135937 : Nat.Prime 22165207135937 :=
  LargerPrimes.verifiedPrime 22165207135937 3 [2, 2, 2, 2, 2, 2, 659, 1217, 431833] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p659,p1217,p431833,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20390349929234344504446761 : Nat.Prime 20390349929234344504446761 :=
  LargerPrimes.verifiedPrime 20390349929234344504446761 15 [2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p11,p19,p83,p1325771,p22165207135937,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 :=
  LargerPrimes.verifiedPrime 3803909572078746837295094051706948091 10 [2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761] (by decide) (by decide)
    ⟨p2,p3,p5,p23,p31,p31,p353,p797,p20390349929234344504446761,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p229153 : Nat.Prime 229153 :=
  LargerPrimes.verifiedPrime 229153 15 [2, 2, 2, 2, 2, 3, 7, 11, 31] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p7,p11,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4951 : Nat.Prime 4951 := by norm_num

private theorem p43872038849 : Nat.Prime 43872038849 :=
  LargerPrimes.verifiedPrime 43872038849 3 [2, 2, 2, 2, 2, 2, 11, 41, 307, 4951] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p11,p41,p307,p4951,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9767 : Nat.Prime 9767 := by norm_num

private theorem p414570151 : Nat.Prime 414570151 :=
  LargerPrimes.verifiedPrime 414570151 3 [2, 3, 3, 3, 3, 3, 5, 5, 149, 229] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p3,p5,p5,p149,p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1150846739177 : Nat.Prime 1150846739177 :=
  LargerPrimes.verifiedPrime 1150846739177 3 [2, 2, 2, 347, 414570151] (by decide) (by decide)
    ⟨p2,p2,p2,p347,p414570151,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11701 : Nat.Prime 11701 :=
  LargerPrimes.verifiedPrime 11701 6 [2, 2, 3, 3, 5, 5, 13] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p5,p5,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4603 : Nat.Prime 4603 := by norm_num

private theorem p21211 : Nat.Prime 21211 :=
  LargerPrimes.verifiedPrime 21211 2 [2, 3, 5, 7, 101] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1562147729 : Nat.Prime 1562147729 :=
  LargerPrimes.verifiedPrime 1562147729 3 [2, 2, 2, 2, 4603, 21211] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p4603,p21211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2543176502813 : Nat.Prime 2543176502813 :=
  LargerPrimes.verifiedPrime 2543176502813 2 [2, 2, 11, 37, 1562147729] (by decide) (by decide)
    ⟨p2,p2,p11,p37,p1562147729,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p661225890731381 : Nat.Prime 661225890731381 :=
  LargerPrimes.verifiedPrime 661225890731381 2 [2, 2, 5, 13, 2543176502813] (by decide) (by decide)
    ⟨p2,p2,p5,p13,p2543176502813,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p99183883609707151 : Nat.Prime 99183883609707151 :=
  LargerPrimes.verifiedPrime 99183883609707151 15 [2, 3, 5, 5, 661225890731381] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p661225890731381,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6963303732703100243107 : Nat.Prime 6963303732703100243107 :=
  LargerPrimes.verifiedPrime 6963303732703100243107 5 [2, 3, 11701, 99183883609707151] (by decide) (by decide)
    ⟨p2,p3,p11701,p99183883609707151,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 :=
  LargerPrimes.verifiedPrime 275509565477848842604777623828011666349761 3 [2, 2, 2, 2, 2, 2, 5, 11, 9767, 1150846739177, 6963303732703100243107] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p9767,p1150846739177,p6963303732703100243107,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 :=
  LargerPrimes.verifiedPrime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 29 [2, 2, 2, 2, 3, 5, 23, 89, 257, 353, 397, 683, 2113, 65537, 229153, 5304641, 119782433, 2931542417, 43872038849, 275509565477848842604777623828011666349761] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p23,p89,p257,p353,p397,p683,p2113,p65537,p229153,p5304641,p119782433,p2931542417,p43872038849,p275509565477848842604777623828011666349761,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5879 : Nat.Prime 5879 := by norm_num

private theorem p33811 : Nat.Prime 33811 :=
  LargerPrimes.verifiedPrime 33811 15 [2, 3, 5, 7, 7, 23] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p7,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p393492419 : Nat.Prime 393492419 :=
  LargerPrimes.verifiedPrime 393492419 2 [2, 11, 23, 23, 33811] (by decide) (by decide)
    ⟨p2,p11,p23,p23,p33811,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4111 : Nat.Prime 4111 := by norm_num

private theorem p3299 : Nat.Prime 3299 := by norm_num

private theorem p26393 : Nat.Prime 26393 :=
  LargerPrimes.verifiedPrime 26393 3 [2, 2, 2, 3299] (by decide) (by decide)
    ⟨p2,p2,p2,p3299,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p651009739 : Nat.Prime 651009739 :=
  LargerPrimes.verifiedPrime 651009739 2 [2, 3, 4111, 26393] (by decide) (by decide)
    ⟨p2,p3,p4111,p26393,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p61099 : Nat.Prime 61099 :=
  LargerPrimes.verifiedPrime 61099 2 [2, 3, 17, 599] (by decide) (by decide)
    ⟨p2,p3,p17,p599,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p19429483 : Nat.Prime 19429483 :=
  LargerPrimes.verifiedPrime 19429483 2 [2, 3, 53, 61099] (by decide) (by decide)
    ⟨p2,p3,p53,p61099,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7673 : Nat.Prime 7673 := by norm_num

private theorem p1471 : Nat.Prime 1471 := by norm_num

private theorem p52957 : Nat.Prime 52957 :=
  LargerPrimes.verifiedPrime 52957 5 [2, 2, 3, 3, 1471] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p1471,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p317743 : Nat.Prime 317743 :=
  LargerPrimes.verifiedPrime 317743 5 [2, 3, 52957] (by decide) (by decide)
    ⟨p2,p3,p52957,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4876084079 : Nat.Prime 4876084079 :=
  LargerPrimes.verifiedPrime 4876084079 11 [2, 7673, 317743] (by decide) (by decide)
    ⟨p2,p7673,p317743,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p470856769815920750291 : Nat.Prime 470856769815920750291 :=
  LargerPrimes.verifiedPrime 470856769815920750291 2 [2, 5, 7, 71, 19429483, 4876084079] (by decide) (by decide)
    ⟨p2,p5,p7,p71,p19429483,p4876084079,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2949914747333884307380876436458243889577835841 : Nat.Prime 2949914747333884307380876436458243889577835841 :=
  LargerPrimes.verifiedPrime 2949914747333884307380876436458243889577835841 6 [2, 2, 2, 2, 2, 2, 5, 13, 5879, 393492419, 651009739, 470856769815920750291] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p13,p5879,p393492419,p651009739,p470856769815920750291,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 := by norm_num

private theorem p8887 : Nat.Prime 8887 := by norm_num

private theorem p31815461 : Nat.Prime 31815461 :=
  LargerPrimes.verifiedPrime 31815461 7 [2, 2, 5, 179, 8887] (by decide) (by decide)
    ⟨p2,p2,p5,p179,p8887,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9967 : Nat.Prime 9967 := by norm_num

private theorem p39869 : Nat.Prime 39869 :=
  LargerPrimes.verifiedPrime 39869 2 [2, 2, 9967] (by decide) (by decide)
    ⟨p2,p2,p9967,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14153 : Nat.Prime 14153 :=
  LargerPrimes.verifiedPrime 14153 3 [2, 2, 2, 29, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p29,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p28307 : Nat.Prime 28307 :=
  LargerPrimes.verifiedPrime 28307 2 [2, 14153] (by decide) (by decide)
    ⟨p2,p14153,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4925419 : Nat.Prime 4925419 :=
  LargerPrimes.verifiedPrime 4925419 2 [2, 3, 29, 28307] (by decide) (by decide)
    ⟨p2,p3,p29,p28307,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3536450843 : Nat.Prime 3536450843 :=
  LargerPrimes.verifiedPrime 3536450843 5 [2, 359, 4925419] (by decide) (by decide)
    ⟨p2,p359,p4925419,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1601 : Nat.Prime 1601 := by norm_num

private theorem p168449 : Nat.Prime 168449 :=
  LargerPrimes.verifiedPrime 168449 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 47] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p336899 : Nat.Prime 336899 :=
  LargerPrimes.verifiedPrime 336899 2 [2, 168449] (by decide) (by decide)
    ⟨p2,p168449,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p79811 : Nat.Prime 79811 :=
  LargerPrimes.verifiedPrime 79811 2 [2, 5, 23, 347] (by decide) (by decide)
    ⟨p2,p5,p23,p347,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p98011 : Nat.Prime 98011 :=
  LargerPrimes.verifiedPrime 98011 10 [2, 3, 3, 3, 3, 5, 11, 11] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p5,p11,p11,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p62578847369 : Nat.Prime 62578847369 :=
  LargerPrimes.verifiedPrime 62578847369 3 [2, 2, 2, 79811, 98011] (by decide) (by decide)
    ⟨p2,p2,p2,p79811,p98011,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p3701 : Nat.Prime 3701 := by norm_num

private theorem p111031 : Nat.Prime 111031 :=
  LargerPrimes.verifiedPrime 111031 15 [2, 3, 5, 3701] (by decide) (by decide)
    ⟨p2,p3,p5,p3701,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1998559 : Nat.Prime 1998559 :=
  LargerPrimes.verifiedPrime 1998559 3 [2, 3, 3, 111031] (by decide) (by decide)
    ⟨p2,p3,p3,p111031,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p4327 : Nat.Prime 4327 := by norm_num

private theorem p74684021 : Nat.Prime 74684021 :=
  LargerPrimes.verifiedPrime 74684021 2 [2, 2, 5, 863, 4327] (by decide) (by decide)
    ⟨p2,p2,p5,p863,p4327,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p192605609117741 : Nat.Prime 192605609117741 :=
  LargerPrimes.verifiedPrime 192605609117741 3 [2, 2, 5, 7, 13, 13, 109, 74684021] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p13,p13,p109,p74684021,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p415629265040157301061355035794457 : Nat.Prime 415629265040157301061355035794457 :=
  LargerPrimes.verifiedPrime 415629265040157301061355035794457 3 [2, 2, 2, 19, 19, 193, 1213, 1597, 1998559, 192605609117741] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p19,p193,p1213,p1597,p1998559,p192605609117741,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1303254116461108697268759335821585860897008415946720083246259 : Nat.Prime 1303254116461108697268759335821585860897008415946720083246259 :=
  LargerPrimes.verifiedPrime 1303254116461108697268759335821585860897008415946720083246259 7 [2, 3, 7, 11, 19, 19, 557, 1601, 336899, 62578847369, 415629265040157301061355035794457] (by decide) (by decide)
    ⟨p2,p3,p7,p11,p19,p19,p557,p1601,p336899,p62578847369,p415629265040157301061355035794457,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1470213697 : Nat.Prime 1470213697 :=
  LargerPrimes.verifiedPrime 1470213697 10 [2, 2, 2, 2, 2, 2, 3, 7, 29, 67, 563] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p29,p67,p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p28739737348957 : Nat.Prime 28739737348957 :=
  LargerPrimes.verifiedPrime 28739737348957 5 [2, 2, 3, 3, 3, 181, 1470213697] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p181,p1470213697,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14369868674479 : Nat.Prime 14369868674479 :=
  LargerPrimes.verifiedPrime 14369868674479 13 [2, 3, 3, 3, 181, 1470213697] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p181,p1470213697,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p42379 : Nat.Prime 42379 :=
  LargerPrimes.verifiedPrime 42379 2 [2, 3, 7, 1009] (by decide) (by decide)
    ⟨p2,p3,p7,p1009,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3475079 : Nat.Prime 3475079 :=
  LargerPrimes.verifiedPrime 3475079 11 [2, 41, 42379] (by decide) (by decide)
    ⟨p2,p41,p42379,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p4362569 : Nat.Prime 4362569 :=
  LargerPrimes.verifiedPrime 4362569 3 [2, 2, 2, 7, 7, 31, 359] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p7,p31,p359,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8725139 : Nat.Prime 8725139 :=
  LargerPrimes.verifiedPrime 8725139 2 [2, 4362569] (by decide) (by decide)
    ⟨p2,p4362569,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p51897126773 : Nat.Prime 51897126773 :=
  LargerPrimes.verifiedPrime 51897126773 2 [2, 2, 1487, 8725139] (by decide) (by decide)
    ⟨p2,p2,p1487,p8725139,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p76392570609857 : Nat.Prime 76392570609857 :=
  LargerPrimes.verifiedPrime 76392570609857 3 [2, 2, 2, 2, 2, 2, 23, 51897126773] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p23,p51897126773,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p60427 : Nat.Prime 60427 :=
  LargerPrimes.verifiedPrime 60427 3 [2, 3, 3, 3, 3, 373] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p373,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p15107 : Nat.Prime 15107 :=
  LargerPrimes.verifiedPrime 15107 2 [2, 7, 13, 83] (by decide) (by decide)
    ⟨p2,p7,p13,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1259 : Nat.Prime 1259 := by norm_num

private theorem p1571 : Nat.Prime 1571 := by norm_num

private theorem p887 : Nat.Prime 887 := by norm_num

private theorem p600109 : Nat.Prime 600109 :=
  LargerPrimes.verifiedPrime 600109 7 [2, 2, 3, 43, 1163] (by decide) (by decide)
    ⟨p2,p2,p3,p43,p1163,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p790943663 : Nat.Prime 790943663 :=
  LargerPrimes.verifiedPrime 790943663 5 [2, 659, 600109] (by decide) (by decide)
    ⟨p2,p659,p600109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1581887327 : Nat.Prime 1581887327 :=
  LargerPrimes.verifiedPrime 1581887327 5 [2, 790943663] (by decide) (by decide)
    ⟨p2,p790943663,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p505568951 : Nat.Prime 505568951 :=
  LargerPrimes.verifiedPrime 505568951 58 [2, 5, 5, 17, 41, 89, 163] (by decide) (by decide)
    ⟨p2,p5,p5,p17,p41,p89,p163,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6066827413 : Nat.Prime 6066827413 :=
  LargerPrimes.verifiedPrime 6066827413 5 [2, 2, 3, 505568951] (by decide) (by decide)
    ⟨p2,p2,p3,p505568951,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p17005950272305426030373 : Nat.Prime 17005950272305426030373 :=
  LargerPrimes.verifiedPrime 17005950272305426030373 2 [2, 2, 443, 1581887327, 6066827413] (by decide) (by decide)
    ⟨p2,p2,p443,p1581887327,p6066827413,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1564547425052099194794317 : Nat.Prime 1564547425052099194794317 :=
  LargerPrimes.verifiedPrime 1564547425052099194794317 2 [2, 2, 23, 17005950272305426030373] (by decide) (by decide)
    ⟨p2,p2,p23,p17005950272305426030373,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p707754318670818112749105181291 : Nat.Prime 707754318670818112749105181291 :=
  LargerPrimes.verifiedPrime 707754318670818112749105181291 10 [2, 3, 5, 17, 887, 1564547425052099194794317] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p887,p1564547425052099194794317,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1687225393452108756895264691696893909451 : Nat.Prime 1687225393452108756895264691696893909451 :=
  LargerPrimes.verifiedPrime 1687225393452108756895264691696893909451 2 [2, 5, 5, 11, 31, 89, 1571, 707754318670818112749105181291] (by decide) (by decide)
    ⟨p2,p5,p5,p11,p31,p89,p1571,p707754318670818112749105181291,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p694579497316894264425661243659806371972188318857 : Nat.Prime 694579497316894264425661243659806371972188318857 :=
  LargerPrimes.verifiedPrime 694579497316894264425661243659806371972188318857 3 [2, 2, 2, 19, 53, 137, 373, 1687225393452108756895264691696893909451] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p53,p137,p373,p1687225393452108756895264691696893909451,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3853249 : Nat.Prime 3853249 :=
  LargerPrimes.verifiedPrime 3853249 29 [2, 2, 2, 2, 2, 2, 3, 7, 47, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p47,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p60457 : Nat.Prime 60457 :=
  LargerPrimes.verifiedPrime 60457 13 [2, 2, 2, 3, 11, 229] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p11,p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9068551 : Nat.Prime 9068551 :=
  LargerPrimes.verifiedPrime 9068551 6 [2, 3, 5, 5, 60457] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p60457,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p15012732261073 : Nat.Prime 15012732261073 :=
  LargerPrimes.verifiedPrime 15012732261073 5 [2, 2, 2, 2, 3, 7, 13, 379, 9068551] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p7,p13,p379,p9068551,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p33791 : Nat.Prime 33791 :=
  LargerPrimes.verifiedPrime 33791 7 [2, 5, 31, 109] (by decide) (by decide)
    ⟨p2,p5,p31,p109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1492616053 : Nat.Prime 1492616053 :=
  LargerPrimes.verifiedPrime 1492616053 2 [2, 2, 3, 3, 3, 409, 33791] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p409,p33791,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7245709 : Nat.Prime 7245709 :=
  LargerPrimes.verifiedPrime 7245709 6 [2, 2, 3, 29, 47, 443] (by decide) (by decide)
    ⟨p2,p2,p3,p29,p47,p443,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3821 : Nat.Prime 3821 := by norm_num

private theorem p382709 : Nat.Prime 382709 :=
  LargerPrimes.verifiedPrime 382709 2 [2, 2, 241, 397] (by decide) (by decide)
    ⟨p2,p2,p241,p397,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p15791 : Nat.Prime 15791 :=
  LargerPrimes.verifiedPrime 15791 29 [2, 5, 1579] (by decide) (by decide)
    ⟨p2,p5,p1579,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p94747 : Nat.Prime 94747 :=
  LargerPrimes.verifiedPrime 94747 2 [2, 3, 15791] (by decide) (by decide)
    ⟨p2,p3,p15791,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p169046589102427 : Nat.Prime 169046589102427 :=
  LargerPrimes.verifiedPrime 169046589102427 5 [2, 3, 3, 7, 37, 382709, 94747] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p37,p382709,p94747,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p239369970169036633 : Nat.Prime 239369970169036633 :=
  LargerPrimes.verifiedPrime 239369970169036633 7 [2, 2, 2, 3, 59, 169046589102427] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p59,p169046589102427,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1351710731785981752792617 : Nat.Prime 1351710731785981752792617 :=
  LargerPrimes.verifiedPrime 1351710731785981752792617 3 [2, 2, 2, 19, 97, 383, 239369970169036633] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p97,p383,p239369970169036633,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7949 : Nat.Prime 7949 := by norm_num

private theorem p39475274533 : Nat.Prime 39475274533 :=
  LargerPrimes.verifiedPrime 39475274533 2 [2, 2, 3, 19, 23, 947, 7949] (by decide) (by decide)
    ⟨p2,p2,p3,p19,p23,p947,p7949,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p17957 : Nat.Prime 17957 :=
  LargerPrimes.verifiedPrime 17957 2 [2, 2, 67, 67] (by decide) (by decide)
    ⟨p2,p2,p67,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p538711 : Nat.Prime 538711 :=
  LargerPrimes.verifiedPrime 538711 3 [2, 3, 5, 17957] (by decide) (by decide)
    ⟨p2,p3,p5,p17957,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6464533 : Nat.Prime 6464533 :=
  LargerPrimes.verifiedPrime 6464533 2 [2, 2, 3, 538711] (by decide) (by decide)
    ⟨p2,p2,p3,p538711,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p10808699177 : Nat.Prime 10808699177 :=
  LargerPrimes.verifiedPrime 10808699177 3 [2, 2, 2, 11, 19, 6464533] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p19,p6464533,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5120116408280233912093 : Nat.Prime 5120116408280233912093 :=
  LargerPrimes.verifiedPrime 5120116408280233912093 2 [2, 2, 3, 39475274533, 10808699177] (by decide) (by decide)
    ⟨p2,p2,p3,p39475274533,p10808699177,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20480465633120935648373 : Nat.Prime 20480465633120935648373 :=
  LargerPrimes.verifiedPrime 20480465633120935648373 2 [2, 2, 5120116408280233912093] (by decide) (by decide)
    ⟨p2,p2,p5120116408280233912093,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1669 : Nat.Prime 1669 := by norm_num

private theorem p2069 : Nat.Prime 2069 := by norm_num

private theorem p360007 : Nat.Prime 360007 :=
  LargerPrimes.verifiedPrime 360007 31 [2, 3, 29, 2069] (by decide) (by decide)
    ⟨p2,p3,p29,p2069,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p73441429 : Nat.Prime 73441429 :=
  LargerPrimes.verifiedPrime 73441429 2 [2, 2, 3, 17, 360007] (by decide) (by decide)
    ⟨p2,p2,p3,p17,p360007,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p72649 : Nat.Prime 72649 :=
  LargerPrimes.verifiedPrime 72649 7 [2, 2, 2, 3, 3, 1009] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p1009,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p994564811 : Nat.Prime 994564811 :=
  LargerPrimes.verifiedPrime 994564811 2 [2, 5, 37, 37, 72649] (by decide) (by decide)
    ⟨p2,p5,p37,p37,p72649,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p243815067060963519623 : Nat.Prime 243815067060963519623 :=
  LargerPrimes.verifiedPrime 243815067060963519623 5 [2, 1669, 73441429, 994564811] (by decide) (by decide)
    ⟨p2,p1669,p73441429,p994564811,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p487630134121927039247 : Nat.Prime 487630134121927039247 :=
  LargerPrimes.verifiedPrime 487630134121927039247 5 [2, 243815067060963519623] (by decide) (by decide)
    ⟨p2,p243815067060963519623,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3359 : Nat.Prime 3359 := by norm_num

private theorem p3089 : Nat.Prime 3089 := by norm_num

private theorem p25507121 : Nat.Prime 25507121 :=
  LargerPrimes.verifiedPrime 25507121 3 [2, 2, 2, 2, 5, 19, 97, 173] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p19,p97,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p16937 : Nat.Prime 16937 :=
  LargerPrimes.verifiedPrime 16937 3 [2, 2, 2, 29, 73] (by decide) (by decide)
    ⟨p2,p2,p2,p29,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2411 : Nat.Prime 2411 := by norm_num

private theorem p48221 : Nat.Prime 48221 :=
  LargerPrimes.verifiedPrime 48221 2 [2, 2, 5, 2411] (by decide) (by decide)
    ⟨p2,p2,p5,p2411,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1074456464321 : Nat.Prime 1074456464321 :=
  LargerPrimes.verifiedPrime 1074456464321 13 [2, 2, 2, 2, 2, 2, 5, 179, 389, 48221] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p179,p389,p48221,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p175737073 : Nat.Prime 175737073 :=
  LargerPrimes.verifiedPrime 175737073 5 [2, 2, 2, 2, 3, 7, 563, 929] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p7,p563,p929,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4729 : Nat.Prime 4729 := by norm_num

private theorem p13499 : Nat.Prime 13499 :=
  LargerPrimes.verifiedPrime 13499 6 [2, 17, 397] (by decide) (by decide)
    ⟨p2,p17,p397,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20441 : Nat.Prime 20441 :=
  LargerPrimes.verifiedPrime 20441 3 [2, 2, 2, 5, 7, 73] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p7,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p40883 : Nat.Prime 40883 :=
  LargerPrimes.verifiedPrime 40883 2 [2, 20441] (by decide) (by decide)
    ⟨p2,p20441,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18885983617 : Nat.Prime 18885983617 :=
  LargerPrimes.verifiedPrime 18885983617 15 [2, 2, 2, 2, 2, 2, 2, 3, 3, 401, 40883] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p401,p40883,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p124739 : Nat.Prime 124739 :=
  LargerPrimes.verifiedPrime 124739 2 [2, 47, 1327] (by decide) (by decide)
    ⟨p2,p47,p1327,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p304612639 : Nat.Prime 304612639 :=
  LargerPrimes.verifiedPrime 304612639 7 [2, 3, 11, 37, 124739] (by decide) (by decide)
    ⟨p2,p3,p11,p37,p124739,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p40507 : Nat.Prime 40507 :=
  LargerPrimes.verifiedPrime 40507 2 [2, 3, 43, 157] (by decide) (by decide)
    ⟨p2,p3,p43,p157,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p25301 : Nat.Prime 25301 :=
  LargerPrimes.verifiedPrime 25301 3 [2, 2, 5, 5, 11, 23] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p11,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p31393 : Nat.Prime 31393 :=
  LargerPrimes.verifiedPrime 31393 5 [2, 2, 2, 2, 2, 3, 3, 109] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7829 : Nat.Prime 7829 := by norm_num

private theorem p1831987 : Nat.Prime 1831987 :=
  LargerPrimes.verifiedPrime 1831987 3 [2, 3, 3, 13, 7829] (by decide) (by decide)
    ⟨p2,p3,p3,p13,p7829,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p813402229 : Nat.Prime 813402229 :=
  LargerPrimes.verifiedPrime 813402229 6 [2, 2, 3, 37, 1831987] (by decide) (by decide)
    ⟨p2,p2,p3,p37,p1831987,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2523228945996153559 : Nat.Prime 2523228945996153559 :=
  LargerPrimes.verifiedPrime 2523228945996153559 3 [2, 3, 43, 383, 31393, 813402229] (by decide) (by decide)
    ⟨p2,p3,p43,p383,p31393,p813402229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 :=
  LargerPrimes.verifiedPrime 4126631533969610752526181761 3 [2, 2, 2, 2, 2, 2, 2, 5, 101, 25301, 2523228945996153559] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p101,p25301,p2523228945996153559,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p594023 : Nat.Prime 594023 :=
  LargerPrimes.verifiedPrime 594023 5 [2, 11, 13, 31, 67] (by decide) (by decide)
    ⟨p2,p11,p13,p31,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p52859 : Nat.Prime 52859 :=
  LargerPrimes.verifiedPrime 52859 6 [2, 13, 19, 107] (by decide) (by decide)
    ⟨p2,p13,p19,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p153701 : Nat.Prime 153701 :=
  LargerPrimes.verifiedPrime 153701 3 [2, 2, 5, 5, 29, 53] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p29,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p31267 : Nat.Prime 31267 :=
  LargerPrimes.verifiedPrime 31267 2 [2, 3, 3, 3, 3, 193] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p193,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p29390981 : Nat.Prime 29390981 :=
  LargerPrimes.verifiedPrime 29390981 10 [2, 2, 5, 47, 31267] (by decide) (by decide)
    ⟨p2,p2,p5,p47,p31267,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p477572942758053959 : Nat.Prime 477572942758053959 :=
  LargerPrimes.verifiedPrime 477572942758053959 11 [2, 52859, 153701, 29390981] (by decide) (by decide)
    ⟨p2,p52859,p153701,p29390981,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p176596029450915408652219208387 : Nat.Prime 176596029450915408652219208387 :=
  LargerPrimes.verifiedPrime 176596029450915408652219208387 5 [2, 409, 761, 594023, 477572942758053959] (by decide) (by decide)
    ⟨p2,p409,p761,p594023,p477572942758053959,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p729301 : Nat.Prime 729301 :=
  LargerPrimes.verifiedPrime 729301 7 [2, 2, 3, 5, 5, 11, 13, 17] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p5,p11,p13,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p55624103 : Nat.Prime 55624103 :=
  LargerPrimes.verifiedPrime 55624103 5 [2, 17, 73, 73, 307] (by decide) (by decide)
    ⟨p2,p17,p73,p73,p307,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p76757 : Nat.Prime 76757 :=
  LargerPrimes.verifiedPrime 76757 2 [2, 2, 31, 619] (by decide) (by decide)
    ⟨p2,p2,p31,p619,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1303947917 : Nat.Prime 1303947917 :=
  LargerPrimes.verifiedPrime 1303947917 2 [2, 2, 31, 137, 76757] (by decide) (by decide)
    ⟨p2,p2,p31,p137,p76757,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1481112700037870778417029 : Nat.Prime 1481112700037870778417029 :=
  LargerPrimes.verifiedPrime 1481112700037870778417029 2 [2, 2, 7, 729301, 55624103, 1303947917] (by decide) (by decide)
    ⟨p2,p2,p7,p729301,p55624103,p1303947917,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p26660028600681674011506523 : Nat.Prime 26660028600681674011506523 :=
  LargerPrimes.verifiedPrime 26660028600681674011506523 2 [2, 3, 3, 1481112700037870778417029] (by decide) (by decide)
    ⟨p2,p3,p3,p1481112700037870778417029,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4905445262525428018117200233 : Nat.Prime 4905445262525428018117200233 :=
  LargerPrimes.verifiedPrime 4905445262525428018117200233 3 [2, 2, 2, 23, 26660028600681674011506523] (by decide) (by decide)
    ⟨p2,p2,p2,p23,p26660028600681674011506523,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p454849 : Nat.Prime 454849 :=
  LargerPrimes.verifiedPrime 454849 7 [2, 2, 2, 2, 2, 2, 3, 23, 103] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p23,p103,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p29389 : Nat.Prime 29389 :=
  LargerPrimes.verifiedPrime 29389 2 [2, 2, 3, 31, 79] (by decide) (by decide)
    ⟨p2,p2,p3,p31,p79,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1847 : Nat.Prime 1847 := by norm_num

private theorem p48023 : Nat.Prime 48023 :=
  LargerPrimes.verifiedPrime 48023 5 [2, 13, 1847] (by decide) (by decide)
    ⟨p2,p13,p1847,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p523 : Nat.Prime 523 := by norm_num

private theorem p3719 : Nat.Prime 3719 := by norm_num

private theorem p29753 : Nat.Prime 29753 :=
  LargerPrimes.verifiedPrime 29753 3 [2, 2, 2, 3719] (by decide) (by decide)
    ⟨p2,p2,p2,p3719,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p124486553 : Nat.Prime 124486553 :=
  LargerPrimes.verifiedPrime 124486553 3 [2, 2, 2, 523, 29753] (by decide) (by decide)
    ⟨p2,p2,p2,p523,p29753,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3909754398506227 : Nat.Prime 3909754398506227 :=
  LargerPrimes.verifiedPrime 3909754398506227 3 [2, 3, 109, 48023, 124486553] (by decide) (by decide)
    ⟨p2,p3,p109,p48023,p124486553,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p548560489336890960473978059 : Nat.Prime 548560489336890960473978059 :=
  LargerPrimes.verifiedPrime 548560489336890960473978059 10 [2, 3, 3, 3, 211, 419, 29389, 3909754398506227] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p211,p419,p29389,p3909754398506227,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7702069 : Nat.Prime 7702069 :=
  LargerPrimes.verifiedPrime 7702069 2 [2, 2, 3, 11, 19, 37, 83] (by decide) (by decide)
    ⟨p2,p2,p3,p11,p19,p37,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5651 : Nat.Prime 5651 := by norm_num

private theorem p113021 : Nat.Prime 113021 :=
  LargerPrimes.verifiedPrime 113021 2 [2, 2, 5, 5651] (by decide) (by decide)
    ⟨p2,p2,p5,p5651,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p32983076027612611 : Nat.Prime 32983076027612611 :=
  LargerPrimes.verifiedPrime 32983076027612611 14 [2, 3, 3, 5, 421, 7702069, 113021] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p421,p7702069,p113021,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p95110361 : Nat.Prime 95110361 :=
  LargerPrimes.verifiedPrime 95110361 3 [2, 2, 2, 5, 59, 191, 211] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p59,p191,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p587101 : Nat.Prime 587101 :=
  LargerPrimes.verifiedPrime 587101 14 [2, 2, 3, 5, 5, 19, 103] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p5,p19,p103,True.intro⟩ (by decide +kernel) (by decide +kernel)


private theorem oddCase10 {P : Finset ℕ} (h : OddRules 10 P) : False := by
  let S : Finset ℕ := ∅
  have sub : S⊆P := Finset.empty_subset _
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase12 {P : Finset ℕ} (h : OddRules 12 P) : False := by
  have z0 : 241∈P := h.initial 241 p241 (by decide) (by decide +kernel)
  let S : Finset ℕ := {241}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem oddCase14 {P : Finset ℕ} (h : OddRules 14 P) : False := by
  have z0 : 29∈P := h.initial 29 p29 (by decide) (by decide +kernel)
  let S : Finset ℕ := {29}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase18 {P : Finset ℕ} (h : OddRules 18 P) : False := by
  have z0 : 109∈P := h.initial 109 p109 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase20 {P : Finset ℕ} (h : OddRules 20 P) : False := by
  have z0 : 61681∈P := h.initial 61681 p61681 (by decide) (by decide +kernel)
  have z1 : 30841∈P := h.next 30841 p30841 (by decide) 61681 z0 (by decide +kernel)
  have z2 : 2203∈P := h.next 2203 p2203 (by decide) 30841 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 2203 z2 (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 2203 z2 (by decide +kernel)
  let S : Finset ℕ := {61681,30841,2203,19,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase21 {P : Finset ℕ} (h : OddRules 21 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  have z1 : 11∈P := h.next 11 p11 (by decide) 43 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  have z5 : 5419∈P := h.initial 5419 p5419 (by decide) (by decide +kernel)
  have z6 : 5∈P := h.next 5 p5 (by decide) 5419 z5 (by decide +kernel)
  have z7 : 271∈P := h.next 271 p271 (by decide) 5419 z5 (by decide +kernel)
  have z8 : 17∈P := h.next 17 p17 (by decide) 271 z7 (by decide +kernel)
  let S : Finset ℕ := {43,11,547,137,23,5419,5,271,17}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase22 {P : Finset ℕ} (h : OddRules 22 P) : False := by
  have z0 : 397∈P := h.initial 397 p397 (by decide) (by decide +kernel)
  have z1 : 199∈P := h.next 199 p199 (by decide) 397 z0 (by decide +kernel)
  let S : Finset ℕ := {397,199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase23 {P : Finset ℕ} (h : OddRules 23 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 2796203∈P := h.initial 2796203 p2796203 (by decide) (by decide +kernel)
  have z4 : 43∈P := h.next 43 p43 (by decide) 2796203 z3 (by decide +kernel)
  have z5 : 11∈P := h.next 11 p11 (by decide) 43 z4 (by decide +kernel)
  have z6 : 5419∈P := h.next 5419 p5419 (by decide) 2796203 z3 (by decide +kernel)
  have z7 : 5∈P := h.next 5 p5 (by decide) 5419 z6 (by decide +kernel)
  have z8 : 271∈P := h.next 271 p271 (by decide) 5419 z6 (by decide +kernel)
  have z9 : 17∈P := h.next 17 p17 (by decide) 271 z8 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,2796203,43,11,5419,5,271,17}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.insert_subset z8 (Finset.singleton_subset_iff.mpr z9))))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase24 {P : Finset ℕ} (h : OddRules 24 P) : False := by
  have z0 : 97∈P := h.initial 97 p97 (by decide) (by decide +kernel)
  let S : Finset ℕ := {97}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase25 {P : Finset ℕ} (h : OddRules 25 P) : False := by
  have z0 : 4051∈P := h.initial 4051 p4051 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z0 (by decide +kernel)
  let S : Finset ℕ := {4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem oddCase26 {P : Finset ℕ} (h : OddRules 26 P) : False := by
  have z0 : 1613∈P := h.initial 1613 p1613 (by decide) (by decide +kernel)
  have z1 : 269∈P := h.next 269 p269 (by decide) 1613 z0 (by decide +kernel)
  let S : Finset ℕ := {1613,269}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase27 {P : Finset ℕ} (h : OddRules 27 P) : False := by
  have z0 : 19∈P := h.initial 19 p19 (by decide) (by decide +kernel)
  have z1 : 87211∈P := h.initial 87211 p87211 (by decide) (by decide +kernel)
  have z2 : 21803∈P := h.next 21803 p21803 (by decide) 87211 z1 (by decide +kernel)
  have z3 : 79∈P := h.next 79 p79 (by decide) 21803 z2 (by decide +kernel)
  let S : Finset ℕ := {19,87211,21803,79}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase28 {P : Finset ℕ} (h : OddRules 28 P) : False := by
  have z0 : 15790321∈P := h.initial 15790321 p15790321 (by decide) (by decide +kernel)
  have z1 : 5801∈P := h.next 5801 p5801 (by decide) 15790321 z0 (by decide +kernel)
  have z2 : 967∈P := h.next 967 p967 (by decide) 5801 z1 (by decide +kernel)
  let S : Finset ℕ := {15790321,5801,967}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem oddCase29 {P : Finset ℕ} (h : OddRules 29 P) : False := by
  have z0 : 59∈P := h.initial 59 p59 (by decide) (by decide +kernel)
  have z1 : 3033169∈P := h.initial 3033169 p3033169 (by decide) (by decide +kernel)
  let S : Finset ℕ := {59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase31 {P : Finset ℕ} (h : OddRules 31 P) : False := by
  have z0 : 715827883∈P := h.initial 715827883 p715827883 (by decide) (by decide +kernel)
  have z1 : 59∈P := h.next 59 p59 (by decide) 715827883 z0 (by decide +kernel)
  have z2 : 3033169∈P := h.next 3033169 p3033169 (by decide) 715827883 z0 (by decide +kernel)
  let S : Finset ℕ := {715827883,59,3033169}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase32 {P : Finset ℕ} (h : OddRules 32 P) : False := by
  have z0 : 6700417∈P := h.initial 6700417 p6700417 (by decide) (by decide +kernel)
  have z1 : 3350209∈P := h.next 3350209 p3350209 (by decide) 6700417 z0 (by decide +kernel)
  have z2 : 335021∈P := h.next 335021 p335021 (by decide) 3350209 z1 (by decide +kernel)
  have z3 : 55837∈P := h.next 55837 p55837 (by decide) 335021 z2 (by decide +kernel)
  have z4 : 27919∈P := h.next 27919 p27919 (by decide) 55837 z3 (by decide +kernel)
  let S : Finset ℕ := {6700417,3350209,335021,55837,27919}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase33 {P : Finset ℕ} (h : OddRules 33 P) : False := by
  have z0 : 67∈P := h.initial 67 p67 (by decide) (by decide +kernel)
  have z1 : 17∈P := h.next 17 p17 (by decide) 67 z0 (by decide +kernel)
  have z2 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z3 : 137∈P := h.next 137 p137 (by decide) 547 z2 (by decide +kernel)
  have z4 : 23∈P := h.next 23 p23 (by decide) 137 z3 (by decide +kernel)
  have z5 : 683∈P := h.initial 683 p683 (by decide) (by decide +kernel)
  let S : Finset ℕ := {67,17,547,137,23,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase35 {P : Finset ℕ} (h : OddRules 35 P) : False := by
  have z0 : 43∈P := h.initial 43 p43 (by decide) (by decide +kernel)
  let S : Finset ℕ := {43}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem oddCase37 {P : Finset ℕ} (h : OddRules 37 P) : False := by
  have z0 : 1777∈P := h.initial 1777 p1777 (by decide) (by decide +kernel)
  have z1 : 25781083∈P := h.initial 25781083 p25781083 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1777,25781083}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase40 {P : Finset ℕ} (h : OddRules 40 P) : False := by
  have z0 : 4278255361∈P := h.initial 4278255361 p4278255361 (by decide) (by decide +kernel)
  have z1 : 2139127681∈P := h.next 2139127681 p2139127681 (by decide) 4278255361 z0 (by decide +kernel)
  have z2 : 101∈P := h.next 101 p101 (by decide) 2139127681 z1 (by decide +kernel)
  have z3 : 10589741∈P := h.next 10589741 p10589741 (by decide) 2139127681 z1 (by decide +kernel)
  let S : Finset ℕ := {4278255361,2139127681,101,10589741}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase41 {P : Finset ℕ} (h : OddRules 41 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 8831418697∈P := h.initial 8831418697 p8831418697 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,8831418697}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase43 {P : Finset ℕ} (h : OddRules 43 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 2932031007403∈P := h.initial 2932031007403 p2932031007403 (by decide) (by decide +kernel)
  have z3 : 8831418697∈P := h.next 8831418697 p8831418697 (by decide) 2932031007403 z2 (by decide +kernel)
  let S : Finset ℕ := {547,137,2932031007403,8831418697}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase47 {P : Finset ℕ} (h : OddRules 47 P) : False := by
  have z0 : 165768537521∈P := h.initial 165768537521 p165768537521 (by decide) (by decide +kernel)
  let S : Finset ℕ := {165768537521}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase48 {P : Finset ℕ} (h : OddRules 48 P) : False := by
  have z0 : 193∈P := h.initial 193 p193 (by decide) (by decide +kernel)
  have z1 : 97∈P := h.next 97 p97 (by decide) 193 z0 (by decide +kernel)
  let S : Finset ℕ := {193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase49 {P : Finset ℕ} (h : OddRules 49 P) : False := by
  have z0 : 4363953127297∈P := h.initial 4363953127297 p4363953127297 (by decide) (by decide +kernel)
  let S : Finset ℕ := {4363953127297}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem oddCase53 {P : Finset ℕ} (h : OddRules 53 P) : False := by
  have z0 : 107∈P := h.initial 107 p107 (by decide) (by decide +kernel)
  have z1 : 28059810762433∈P := h.initial 28059810762433 p28059810762433 (by decide) (by decide +kernel)
  have z2 : 11∈P := h.next 11 p11 (by decide) 28059810762433 z1 (by decide +kernel)
  have z3 : 1275445943747∈P := h.next 1275445943747 p1275445943747 (by decide) 28059810762433 z1 (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 1275445943747 z3 (by decide +kernel)
  let S : Finset ℕ := {107,28059810762433,11,1275445943747,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase56 {P : Finset ℕ} (h : OddRules 56 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 5153∈P := h.initial 5153 p5153 (by decide) (by decide +kernel)
  have z2 : 859∈P := h.next 859 p859 (by decide) 5153 z1 (by decide +kernel)
  let S : Finset ℕ := {257,5153,859}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 43 p43 (by decide) S sub (by decide +kernel)

private theorem oddCase57 {P : Finset ℕ} (h : OddRules 57 P) : False := by
  have z0 : 160465489∈P := h.initial 160465489 p160465489 (by decide) (by decide +kernel)
  have z1 : 48479∈P := h.next 48479 p48479 (by decide) 160465489 z0 (by decide +kernel)
  let S : Finset ℕ := {160465489,48479}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase59 {P : Finset ℕ} (h : OddRules 59 P) : False := by
  have z0 : 37171∈P := h.initial 37171 p37171 (by decide) (by decide +kernel)
  have z1 : 9293∈P := h.next 9293 p9293 (by decide) 37171 z0 (by decide +kernel)
  have z2 : 1549∈P := h.next 1549 p1549 (by decide) 9293 z1 (by decide +kernel)
  let S : Finset ℕ := {37171,9293,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase61 {P : Finset ℕ} (h : OddRules 61 P) : False := by
  have z0 : 768614336404564651∈P := h.initial 768614336404564651 p768614336404564651 (by decide) (by decide +kernel)
  have z1 : 37171∈P := h.next 37171 p37171 (by decide) 768614336404564651 z0 (by decide +kernel)
  have z2 : 9293∈P := h.next 9293 p9293 (by decide) 37171 z1 (by decide +kernel)
  have z3 : 1549∈P := h.next 1549 p1549 (by decide) 9293 z2 (by decide +kernel)
  let S : Finset ℕ := {768614336404564651,37171,9293,1549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase64 {P : Finset ℕ} (h : OddRules 64 P) : False := by
  have z0 : 274177∈P := h.initial 274177 p274177 (by decide) (by decide +kernel)
  have z1 : 137089∈P := h.next 137089 p137089 (by decide) 274177 z0 (by decide +kernel)
  have z2 : 13709∈P := h.next 13709 p13709 (by decide) 137089 z1 (by decide +kernel)
  let S : Finset ℕ := {274177,137089,13709}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase67 {P : Finset ℕ} (h : OddRules 67 P) : False := by
  have z0 : 6713103182899∈P := h.initial 6713103182899 p6713103182899 (by decide) (by decide +kernel)
  let S : Finset ℕ := {6713103182899}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase71 {P : Finset ℕ} (h : OddRules 71 P) : False := by
  have z0 : 56409643∈P := h.initial 56409643 p56409643 (by decide) (by decide +kernel)
  have z1 : 14102411∈P := h.next 14102411 p14102411 (by decide) 56409643 z0 (by decide +kernel)
  have z2 : 131∈P := h.next 131 p131 (by decide) 14102411 z1 (by decide +kernel)
  have z3 : 8971∈P := h.next 8971 p8971 (by decide) 14102411 z1 (by decide +kernel)
  have z4 : 2243∈P := h.next 2243 p2243 (by decide) 8971 z3 (by decide +kernel)
  let S : Finset ℕ := {56409643,14102411,131,8971,2243}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem oddCase73 {P : Finset ℕ} (h : OddRules 73 P) : False := by
  have z0 : 1753∈P := h.initial 1753 p1753 (by decide) (by decide +kernel)
  have z1 : 877∈P := h.next 877 p877 (by decide) 1753 z0 (by decide +kernel)
  have z2 : 439∈P := h.next 439 p439 (by decide) 877 z1 (by decide +kernel)
  have z3 : 1795918038741070627∈P := h.initial 1795918038741070627 p1795918038741070627 (by decide) (by decide +kernel)
  have z4 : 448979509685267657∈P := h.next 448979509685267657 p448979509685267657 (by decide) 1795918038741070627 z3 (by decide +kernel)
  have z5 : 24943306093625981∈P := h.next 24943306093625981 p24943306093625981 (by decide) 448979509685267657 z4 (by decide +kernel)
  have z6 : 151∈P := h.next 151 p151 (by decide) 24943306093625981 z5 (by decide +kernel)
  have z7 : 19∈P := h.next 19 p19 (by decide) 151 z6 (by decide +kernel)
  let S : Finset ℕ := {1753,877,439,1795918038741070627,448979509685267657,24943306093625981,151,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase79 {P : Finset ℕ} (h : OddRules 79 P) : False := by
  have z0 : 201487636602438195784363∈P := h.initial 201487636602438195784363 p201487636602438195784363 (by decide) (by decide +kernel)
  have z1 : 617∈P := h.next 617 p617 (by decide) 201487636602438195784363 z0 (by decide +kernel)
  have z2 : 103∈P := h.next 103 p103 (by decide) 617 z1 (by decide +kernel)
  have z3 : 78233∈P := h.next 78233 p78233 (by decide) 201487636602438195784363 z0 (by decide +kernel)
  let S : Finset ℕ := {201487636602438195784363,617,103,78233}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem oddCase80 {P : Finset ℕ} (h : OddRules 80 P) : False := by
  have z0 : 414721∈P := h.initial 414721 p414721 (by decide) (by decide +kernel)
  have z1 : 2693∈P := h.next 2693 p2693 (by decide) 414721 z0 (by decide +kernel)
  have z2 : 449∈P := h.next 449 p449 (by decide) 2693 z1 (by decide +kernel)
  let S : Finset ℕ := {414721,2693,449}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase83 {P : Finset ℕ} (h : OddRules 83 P) : False := by
  have z0 : 499∈P := h.initial 499 p499 (by decide) (by decide +kernel)
  let S : Finset ℕ := {499}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase86 {P : Finset ℕ} (h : OddRules 86 P) : False := by
  have z0 : 173∈P := h.initial 173 p173 (by decide) (by decide +kernel)
  have z1 : 29∈P := h.next 29 p29 (by decide) 173 z0 (by decide +kernel)
  let S : Finset ℕ := {173,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase89 {P : Finset ℕ} (h : OddRules 89 P) : False := by
  have z0 : 179∈P := h.initial 179 p179 (by decide) (by decide +kernel)
  have z1 : 62020897∈P := h.initial 62020897 p62020897 (by decide) (by decide +kernel)
  have z2 : 2459∈P := h.next 2459 p2459 (by decide) 62020897 z1 (by decide +kernel)
  let S : Finset ℕ := {179,62020897,2459}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase94 {P : Finset ℕ} (h : OddRules 94 P) : False := by
  have z0 : 3761∈P := h.initial 3761 p3761 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 3761 z0 (by decide +kernel)
  let S : Finset ℕ := {3761,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase97 {P : Finset ℕ} (h : OddRules 97 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 971∈P := h.initial 971 p971 (by decide) (by decide +kernel)
  have z3 : 1553∈P := h.initial 1553 p1553 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,971,1553}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase101 {P : Finset ℕ} (h : OddRules 101 P) : False := by
  have z0 : 845100400152152934331135470251∈P := h.initial 845100400152152934331135470251 p845100400152152934331135470251 (by decide) (by decide +kernel)
  have z1 : 683∈P := h.next 683 p683 (by decide) 845100400152152934331135470251 z0 (by decide +kernel)
  let S : Finset ℕ := {845100400152152934331135470251,683}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem oddCase103 {P : Finset ℕ} (h : OddRules 103 P) : False := by
  have z0 : 415141630193∈P := h.initial 415141630193 p415141630193 (by decide) (by decide +kernel)
  have z1 : 974510869∈P := h.next 974510869 p974510869 (by decide) 415141630193 z0 (by decide +kernel)
  have z2 : 113∈P := h.next 113 p113 (by decide) 974510869 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 113 z2 (by decide +kernel)
  let S : Finset ℕ := {415141630193,974510869,113,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase106 {P : Finset ℕ} (h : OddRules 106 P) : False := by
  have z0 : 15358129∈P := h.initial 15358129 p15358129 (by decide) (by decide +kernel)
  let S : Finset ℕ := {15358129}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase107 {P : Finset ℕ} (h : OddRules 107 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 643∈P := h.initial 643 p643 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,643}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase109 {P : Finset ℕ} (h : OddRules 109 P) : False := by
  have z0 : 104124649∈P := h.initial 104124649 p104124649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {104124649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase113 {P : Finset ℕ} (h : OddRules 113 P) : False := by
  have z0 : 48817∈P := h.initial 48817 p48817 (by decide) (by decide +kernel)
  have z1 : 636190001∈P := h.initial 636190001 p636190001 (by decide) (by decide +kernel)
  let S : Finset ℕ := {48817,636190001}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase118 {P : Finset ℕ} (h : OddRules 118 P) : False := by
  have z0 : 157649∈P := h.initial 157649 p157649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {157649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase122 {P : Finset ℕ} (h : OddRules 122 P) : False := by
  have z0 : 1709∈P := h.initial 1709 p1709 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1709}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase127 {P : Finset ℕ} (h : OddRules 127 P) : False := by
  have z0 : 56713727820156410577229101238628035243∈P := h.initial 56713727820156410577229101238628035243 p56713727820156410577229101238628035243 (by decide) (by decide +kernel)
  have z1 : 4051∈P := h.next 4051 p4051 (by decide) 56713727820156410577229101238628035243 z0 (by decide +kernel)
  have z2 : 1013∈P := h.next 1013 p1013 (by decide) 4051 z1 (by decide +kernel)
  let S : Finset ℕ := {56713727820156410577229101238628035243,4051,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem oddCase128 {P : Finset ℕ} (h : OddRules 128 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 59649589127497217∈P := h.initial 59649589127497217 p59649589127497217 (by decide) (by decide +kernel)
  have z3 : 733∈P := h.next 733 p733 (by decide) 59649589127497217 z2 (by decide +kernel)
  have z4 : 367∈P := h.next 367 p367 (by decide) 733 z3 (by decide +kernel)
  let S : Finset ℕ := {547,137,59649589127497217,733,367}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase131 {P : Finset ℕ} (h : OddRules 131 P) : False := by
  have z0 : 1049∈P := h.initial 1049 p1049 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1049}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase134 {P : Finset ℕ} (h : OddRules 134 P) : False := by
  have z0 : 269∈P := h.initial 269 p269 (by decide) (by decide +kernel)
  let S : Finset ℕ := {269}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase137 {P : Finset ℕ} (h : OddRules 137 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 1097∈P := h.initial 1097 p1097 (by decide) (by decide +kernel)
  have z3 : 15619∈P := h.initial 15619 p15619 (by decide) (by decide +kernel)
  have z4 : 5∈P := h.next 5 p5 (by decide) 15619 z3 (by decide +kernel)
  have z5 : 11∈P := h.next 11 p11 (by decide) 15619 z3 (by decide +kernel)
  have z6 : 71∈P := h.next 71 p71 (by decide) 15619 z3 (by decide +kernel)
  let S : Finset ℕ := {547,137,1097,15619,5,11,71}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase139 {P : Finset ℕ} (h : OddRules 139 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 4506937∈P := h.initial 4506937 p4506937 (by decide) (by decide +kernel)
  have z3 : 17∈P := h.next 17 p17 (by decide) 4506937 z2 (by decide +kernel)
  have z4 : 71∈P := h.next 71 p71 (by decide) 4506937 z2 (by decide +kernel)
  have z5 : 1867∈P := h.next 1867 p1867 (by decide) 4506937 z2 (by decide +kernel)
  have z6 : 467∈P := h.next 467 p467 (by decide) 1867 z5 (by decide +kernel)
  let S : Finset ℕ := {547,137,4506937,17,71,1867,467}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase256 {P : Finset ℕ} (h : OddRules 256 P) : False := by
  have z0 : 1238926361552897∈P := h.initial 1238926361552897 p1238926361552897 (by decide) (by decide +kernel)
  have z1 : 206487726925483∈P := h.next 206487726925483 p206487726925483 (by decide) 1238926361552897 z0 (by decide +kernel)
  have z2 : 11621∈P := h.next 11621 p11621 (by decide) 206487726925483 z1 (by decide +kernel)
  have z3 : 149∈P := h.next 149 p149 (by decide) 11621 z2 (by decide +kernel)
  let S : Finset ℕ := {1238926361552897,206487726925483,11621,149}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase257 {P : Finset ℕ} (h : OddRules 257 P) : False := by
  have z0 : 37239639534523∈P := h.initial 37239639534523 p37239639534523 (by decide) (by decide +kernel)
  have z1 : 1329987126233∈P := h.next 1329987126233 p1329987126233 (by decide) 37239639534523 z0 (by decide +kernel)
  have z2 : 17051117003∈P := h.next 17051117003 p17051117003 (by decide) 1329987126233 z1 (by decide +kernel)
  have z3 : 8147∈P := h.next 8147 p8147 (by decide) 17051117003 z2 (by decide +kernel)
  have z4 : 97∈P := h.next 97 p97 (by decide) 8147 z3 (by decide +kernel)
  let S : Finset ℕ := {37239639534523,1329987126233,17051117003,8147,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase262 {P : Finset ℕ} (h : OddRules 262 P) : False := by
  have z0 : 269665073∈P := h.initial 269665073 p269665073 (by decide) (by decide +kernel)
  have z1 : 2140199∈P := h.next 2140199 p2140199 (by decide) 269665073 z0 (by decide +kernel)
  let S : Finset ℕ := {269665073,2140199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase263 {P : Finset ℕ} (h : OddRules 263 P) : False := by
  have z0 : 1579∈P := h.initial 1579 p1579 (by decide) (by decide +kernel)
  have z1 : 79∈P := h.next 79 p79 (by decide) 1579 z0 (by decide +kernel)
  let S : Finset ℕ := {1579,79}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase268 {P : Finset ℕ} (h : OddRules 268 P) : False := by
  have z0 : 75041∈P := h.initial 75041 p75041 (by decide) (by decide +kernel)
  have z1 : 379∈P := h.next 379 p379 (by decide) 75041 z0 (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 379 z1 (by decide +kernel)
  let S : Finset ℕ := {75041,379,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase269 {P : Finset ℕ} (h : OddRules 269 P) : False := by
  have z0 : 424255915796187428893811∈P := h.initial 424255915796187428893811 p424255915796187428893811 (by decide) (by decide +kernel)
  have z1 : 13513∈P := h.next 13513 p13513 (by decide) 424255915796187428893811 z0 (by decide +kernel)
  let S : Finset ℕ := {424255915796187428893811,13513}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 233 p233 (by decide) S sub (by decide +kernel)

private theorem oddCase271 {P : Finset ℕ} (h : OddRules 271 P) : False := by
  have z0 : 115417966565804897∈P := h.initial 115417966565804897 p115417966565804897 (by decide) (by decide +kernel)
  have z1 : 1620174156571∈P := h.next 1620174156571 p1620174156571 (by decide) 115417966565804897 z0 (by decide +kernel)
  have z2 : 405043539143∈P := h.next 405043539143 p405043539143 (by decide) 1620174156571 z1 (by decide +kernel)
  have z3 : 139∈P := h.next 139 p139 (by decide) 405043539143 z2 (by decide +kernel)
  have z4 : 163∈P := h.next 163 p163 (by decide) 405043539143 z2 (by decide +kernel)
  have z5 : 41∈P := h.next 41 p41 (by decide) 163 z4 (by decide +kernel)
  let S : Finset ℕ := {115417966565804897,1620174156571,405043539143,139,163,41}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase272 {P : Finset ℕ} (h : OddRules 272 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 5441∈P := h.initial 5441 p5441 (by decide) (by decide +kernel)
  have z4 : 907∈P := h.next 907 p907 (by decide) 5441 z3 (by decide +kernel)
  have z5 : 227∈P := h.next 227 p227 (by decide) 907 z4 (by decide +kernel)
  have z6 : 65537∈P := h.initial 65537 p65537 (by decide) (by decide +kernel)
  have z7 : 11∈P := h.next 11 p11 (by decide) 65537 z6 (by decide +kernel)
  have z8 : 331∈P := h.next 331 p331 (by decide) 65537 z6 (by decide +kernel)
  have z9 : 83∈P := h.next 83 p83 (by decide) 331 z8 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,5441,907,227,65537,11,331,83}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.insert_subset z8 (Finset.singleton_subset_iff.mpr z9))))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase274 {P : Finset ℕ} (h : OddRules 274 P) : False := by
  have z0 : 5∈P := h.initial 5 p5 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 189061∈P := h.initial 189061 p189061 (by decide) (by decide +kernel)
  have z5 : 94531∈P := h.next 94531 p94531 (by decide) 189061 z4 (by decide +kernel)
  have z6 : 23633∈P := h.next 23633 p23633 (by decide) 94531 z5 (by decide +kernel)
  have z7 : 101∈P := h.next 101 p101 (by decide) 23633 z6 (by decide +kernel)
  have z8 : 17∈P := h.next 17 p17 (by decide) 101 z7 (by decide +kernel)
  let S : Finset ℕ := {5,547,137,23,189061,94531,23633,101,17}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase277 {P : Finset ℕ} (h : OddRules 277 P) : False := by
  have z0 : 25792643401363∈P := h.initial 25792643401363 p25792643401363 (by decide) (by decide +kernel)
  have z1 : 62228321∈P := h.next 62228321 p62228321 (by decide) 25792643401363 z0 (by decide +kernel)
  have z2 : 13∈P := h.next 13 p13 (by decide) 62228321 z1 (by decide +kernel)
  let S : Finset ℕ := {25792643401363,62228321,13}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase278 {P : Finset ℕ} (h : OddRules 278 P) : False := by
  have z0 : 1408349∈P := h.initial 1408349 p1408349 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1408349}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase281 {P : Finset ℕ} (h : OddRules 281 P) : False := by
  have z0 : 5203536083∈P := h.initial 5203536083 p5203536083 (by decide) (by decide +kernel)
  have z1 : 144542669∈P := h.next 144542669 p144542669 (by decide) 5203536083 z0 (by decide +kernel)
  let S : Finset ℕ := {5203536083,144542669}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 29 p29 (by decide) S sub (by decide +kernel)

private theorem oddCase283 {P : Finset ℕ} (h : OddRules 283 P) : False := by
  have z0 : 1699∈P := h.initial 1699 p1699 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1699}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase284 {P : Finset ℕ} (h : OddRules 284 P) : False := by
  have z0 : 2273∈P := h.initial 2273 p2273 (by decide) (by decide +kernel)
  have z1 : 379∈P := h.next 379 p379 (by decide) 2273 z0 (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 379 z1 (by decide +kernel)
  let S : Finset ℕ := {2273,379,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase289 {P : Finset ℕ} (h : OddRules 289 P) : False := by
  have z0 : 79187∈P := h.initial 79187 p79187 (by decide) (by decide +kernel)
  have z1 : 6599∈P := h.next 6599 p6599 (by decide) 79187 z0 (by decide +kernel)
  let S : Finset ℕ := {79187,6599}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase292 {P : Finset ℕ} (h : OddRules 292 P) : False := by
  have z0 : 19602880710043505617∈P := h.initial 19602880710043505617 p19602880710043505617 (by decide) (by decide +kernel)
  let S : Finset ℕ := {19602880710043505617}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase293 {P : Finset ℕ} (h : OddRules 293 P) : False := by
  have z0 : 587∈P := h.initial 587 p587 (by decide) (by decide +kernel)
  let S : Finset ℕ := {587}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase296 {P : Finset ℕ} (h : OddRules 296 P) : False := by
  have z0 : 257∈P := h.initial 257 p257 (by decide) (by decide +kernel)
  have z1 : 43∈P := h.next 43 p43 (by decide) 257 z0 (by decide +kernel)
  have z2 : 11∈P := h.next 11 p11 (by decide) 43 z1 (by decide +kernel)
  have z3 : 80513∈P := h.initial 80513 p80513 (by decide) (by decide +kernel)
  have z4 : 71∈P := h.next 71 p71 (by decide) 80513 z3 (by decide +kernel)
  let S : Finset ℕ := {257,43,11,80513,71}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase298 {P : Finset ℕ} (h : OddRules 298 P) : False := by
  have z0 : 1789∈P := h.initial 1789 p1789 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1789}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase302 {P : Finset ℕ} (h : OddRules 302 P) : False := by
  have z0 : 5∈P := h.initial 5 p5 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 4373689270176379261201∈P := h.initial 4373689270176379261201 p4373689270176379261201 (by decide) (by decide +kernel)
  have z5 : 8069537398849408231∈P := h.next 8069537398849408231 p8069537398849408231 (by decide) 4373689270176379261201 z4 (by decide +kernel)
  have z6 : 29∈P := h.next 29 p29 (by decide) 8069537398849408231 z5 (by decide +kernel)
  have z7 : 107∈P := h.next 107 p107 (by decide) 8069537398849408231 z5 (by decide +kernel)
  have z8 : 461∈P := h.next 461 p461 (by decide) 8069537398849408231 z5 (by decide +kernel)
  let S : Finset ℕ := {5,547,137,23,4373689270176379261201,8069537398849408231,29,107,461}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.singleton_subset_iff.mpr z8)))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase304 {P : Finset ℕ} (h : OddRules 304 P) : False := by
  have z0 : 65537∈P := h.initial 65537 p65537 (by decide) (by decide +kernel)
  have z1 : 179781388993∈P := h.initial 179781388993 p179781388993 (by decide) (by decide +kernel)
  have z2 : 5538893∈P := h.next 5538893 p5538893 (by decide) 179781388993 z1 (by decide +kernel)
  have z3 : 307∈P := h.next 307 p307 (by decide) 5538893 z2 (by decide +kernel)
  let S : Finset ℕ := {65537,179781388993,5538893,307}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private theorem oddCase307 {P : Finset ℕ} (h : OddRules 307 P) : False := by
  have z0 : 1249678499∈P := h.initial 1249678499 p1249678499 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1249678499}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase311 {P : Finset ℕ} (h : OddRules 311 P) : False := by
  have z0 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249∈P := h.initial 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (by decide +kernel)
  let S : Finset ℕ := {21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase313 {P : Finset ℕ} (h : OddRules 313 P) : False := by
  have z0 : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731∈P := h.initial 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 p5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide +kernel)
  have z1 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249∈P := h.next 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 z0 (by decide +kernel)
  let S : Finset ℕ := {5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731,21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase314 {P : Finset ℕ} (h : OddRules 314 P) : False := by
  have z0 : 2790467761∈P := h.initial 2790467761 p2790467761 (by decide) (by decide +kernel)
  have z1 : 1493∈P := h.next 1493 p1493 (by decide) 2790467761 z0 (by decide +kernel)
  have z2 : 83∈P := h.next 83 p83 (by decide) 1493 z1 (by decide +kernel)
  have z3 : 934517∈P := h.next 934517 p934517 (by decide) 2790467761 z0 (by decide +kernel)
  have z4 : 13∈P := h.next 13 p13 (by decide) 934517 z3 (by decide +kernel)
  let S : Finset ℕ := {2790467761,1493,83,934517,13}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase316 {P : Finset ℕ} (h : OddRules 316 P) : False := by
  have z0 : 994769∈P := h.initial 994769 p994769 (by decide) (by decide +kernel)
  have z1 : 1579∈P := h.next 1579 p1579 (by decide) 994769 z0 (by decide +kernel)
  let S : Finset ℕ := {994769,1579}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase317 {P : Finset ℕ} (h : OddRules 317 P) : False := by
  have z0 : 326330579∈P := h.initial 326330579 p326330579 (by decide) (by decide +kernel)
  have z1 : 337∈P := h.next 337 p337 (by decide) 326330579 z0 (by decide +kernel)
  let S : Finset ℕ := {326330579,337}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem oddCase323 {P : Finset ℕ} (h : OddRules 323 P) : False := by
  have z0 : 174763∈P := h.initial 174763 p174763 (by decide) (by decide +kernel)
  let S : Finset ℕ := {174763}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 43691 p43691 (by decide) S sub (by decide +kernel)

private theorem oddCase326 {P : Finset ℕ} (h : OddRules 326 P) : False := by
  have z0 : 653∈P := h.initial 653 p653 (by decide) (by decide +kernel)
  have z1 : 109∈P := h.next 109 p109 (by decide) 653 z0 (by decide +kernel)
  let S : Finset ℕ := {653,109}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase328 {P : Finset ℕ} (h : OddRules 328 P) : False := by
  have z0 : 12239719573537∈P := h.initial 12239719573537 p12239719573537 (by decide) (by decide +kernel)
  have z1 : 260541521∈P := h.next 260541521 p260541521 (by decide) 12239719573537 z0 (by decide +kernel)
  have z2 : 59∈P := h.next 59 p59 (by decide) 260541521 z1 (by decide +kernel)
  have z3 : 27259∈P := h.next 27259 p27259 (by decide) 260541521 z1 (by decide +kernel)
  let S : Finset ℕ := {12239719573537,260541521,59,27259}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase331 {P : Finset ℕ} (h : OddRules 331 P) : False := by
  have z0 : 2983001129∈P := h.initial 2983001129 p2983001129 (by decide) (by decide +kernel)
  have z1 : 521∈P := h.next 521 p521 (by decide) 2983001129 z0 (by decide +kernel)
  have z2 : 29∈P := h.next 29 p29 (by decide) 521 z1 (by decide +kernel)
  let S : Finset ℕ := {2983001129,521,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase332 {P : Finset ℕ} (h : OddRules 332 P) : False := by
  have z0 : 14767689550320172808742174828062347720350769∈P := h.initial 14767689550320172808742174828062347720350769 p14767689550320172808742174828062347720350769 (by decide) (by decide +kernel)
  have z1 : 67∈P := h.next 67 p67 (by decide) 14767689550320172808742174828062347720350769 z0 (by decide +kernel)
  let S : Finset ℕ := {14767689550320172808742174828062347720350769,67}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase334 {P : Finset ℕ} (h : OddRules 334 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 75005713∈P := h.initial 75005713 p75005713 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,75005713}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase337 {P : Finset ℕ} (h : OddRules 337 P) : False := by
  have z0 : 21569∈P := h.initial 21569 p21569 (by decide) (by decide +kernel)
  have z1 : 719∈P := h.next 719 p719 (by decide) 21569 z0 (by decide +kernel)
  let S : Finset ℕ := {21569,719}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase344 {P : Finset ℕ} (h : OddRules 344 P) : False := by
  have z0 : 4129∈P := h.initial 4129 p4129 (by decide) (by decide +kernel)
  have z1 : 59∈P := h.next 59 p59 (by decide) 4129 z0 (by decide +kernel)
  let S : Finset ℕ := {4129,59}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase346 {P : Finset ℕ} (h : OddRules 346 P) : False := by
  have z0 : 5∈P := h.initial 5 p5 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 13625405957∈P := h.initial 13625405957 p13625405957 (by decide) (by decide +kernel)
  have z5 : 43∈P := h.next 43 p43 (by decide) 13625405957 z4 (by decide +kernel)
  have z6 : 11∈P := h.next 11 p11 (by decide) 43 z5 (by decide +kernel)
  have z7 : 52811651∈P := h.next 52811651 p52811651 (by decide) 13625405957 z4 (by decide +kernel)
  have z8 : 563∈P := h.next 563 p563 (by decide) 52811651 z7 (by decide +kernel)
  have z9 : 47∈P := h.next 47 p47 (by decide) 563 z8 (by decide +kernel)
  let S : Finset ℕ := {5,547,137,23,13625405957,43,11,52811651,563,47}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.insert_subset z7 (Finset.insert_subset z8 (Finset.singleton_subset_iff.mpr z9))))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase347 {P : Finset ℕ} (h : OddRules 347 P) : False := by
  have z0 : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443∈P := h.initial 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 p95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by decide) (by decide +kernel)
  have z1 : 139∈P := h.next 139 p139 (by decide) 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 z0 (by decide +kernel)
  have z2 : 691∈P := h.next 691 p691 (by decide) 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 z0 (by decide +kernel)
  have z3 : 173∈P := h.next 173 p173 (by decide) 691 z2 (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 173 z3 (by decide +kernel)
  let S : Finset ℕ := {95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443,139,691,173,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase349 {P : Finset ℕ} (h : OddRules 349 P) : False := by
  have z0 : 131282633∈P := h.initial 131282633 p131282633 (by decide) (by decide +kernel)
  have z1 : 3125777∈P := h.next 3125777 p3125777 (by decide) 131282633 z0 (by decide +kernel)
  have z2 : 520963∈P := h.next 520963 p520963 (by decide) 3125777 z1 (by decide +kernel)
  have z3 : 130241∈P := h.next 130241 p130241 (by decide) 520963 z2 (by decide +kernel)
  let S : Finset ℕ := {131282633,3125777,520963,130241}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase353 {P : Finset ℕ} (h : OddRules 353 P) : False := by
  have z0 : 3803909572078746837295094051706948091∈P := h.initial 3803909572078746837295094051706948091 p3803909572078746837295094051706948091 (by decide) (by decide +kernel)
  have z1 : 113∈P := h.next 113 p113 (by decide) 3803909572078746837295094051706948091 z0 (by decide +kernel)
  have z2 : 19∈P := h.next 19 p19 (by decide) 113 z1 (by decide +kernel)
  have z3 : 419∈P := h.next 419 p419 (by decide) 3803909572078746837295094051706948091 z0 (by decide +kernel)
  let S : Finset ℕ := {3803909572078746837295094051706948091,113,19,419}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase356 {P : Finset ℕ} (h : OddRules 356 P) : False := by
  have z0 : 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761∈P := h.initial 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 p8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 (by decide) (by decide +kernel)
  have z1 : 2949914747333884307380876436458243889577835841∈P := h.next 2949914747333884307380876436458243889577835841 p2949914747333884307380876436458243889577835841 (by decide) 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 z0 (by decide +kernel)
  have z2 : 1597∈P := h.next 1597 p1597 (by decide) 2949914747333884307380876436458243889577835841 z1 (by decide +kernel)
  let S : Finset ℕ := {8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761,2949914747333884307380876436458243889577835841,1597}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase358 {P : Finset ℕ} (h : OddRules 358 P) : False := by
  have z0 : 31815461∈P := h.initial 31815461 p31815461 (by decide) (by decide +kernel)
  have z1 : 39869∈P := h.next 39869 p39869 (by decide) 31815461 z0 (by decide +kernel)
  have z2 : 443∈P := h.next 443 p443 (by decide) 39869 z1 (by decide +kernel)
  have z3 : 37∈P := h.next 37 p37 (by decide) 443 z2 (by decide +kernel)
  let S : Finset ℕ := {31815461,39869,443,37}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 19 p19 (by decide) S sub (by decide +kernel)

private theorem oddCase359 {P : Finset ℕ} (h : OddRules 359 P) : False := by
  have z0 : 3536450843∈P := h.initial 3536450843 p3536450843 (by decide) (by decide +kernel)
  have z1 : 7537∈P := h.next 7537 p7537 (by decide) 3536450843 z0 (by decide +kernel)
  have z2 : 3769∈P := h.next 3769 p3769 (by decide) 7537 z1 (by decide +kernel)
  have z3 : 29∈P := h.next 29 p29 (by decide) 3769 z2 (by decide +kernel)
  let S : Finset ℕ := {3536450843,7537,3769,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase361 {P : Finset ℕ} (h : OddRules 361 P) : False := by
  have z0 : 174763∈P := h.initial 174763 p174763 (by decide) (by decide +kernel)
  have z1 : 43691∈P := h.next 43691 p43691 (by decide) 174763 z0 (by decide +kernel)
  have z2 : 331∈P := h.next 331 p331 (by decide) 43691 z1 (by decide +kernel)
  have z3 : 83∈P := h.next 83 p83 (by decide) 331 z2 (by decide +kernel)
  have z4 : 1303254116461108697268759335821585860897008415946720083246259∈P := h.initial 1303254116461108697268759335821585860897008415946720083246259 p1303254116461108697268759335821585860897008415946720083246259 (by decide) (by decide +kernel)
  have z5 : 193∈P := h.next 193 p193 (by decide) 1303254116461108697268759335821585860897008415946720083246259 z4 (by decide +kernel)
  have z6 : 97∈P := h.next 97 p97 (by decide) 193 z5 (by decide +kernel)
  let S : Finset ℕ := {174763,43691,331,83,1303254116461108697268759335821585860897008415946720083246259,193,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase362 {P : Finset ℕ} (h : OddRules 362 P) : False := by
  have z0 : 28739737348957∈P := h.initial 28739737348957 p28739737348957 (by decide) (by decide +kernel)
  have z1 : 14369868674479∈P := h.next 14369868674479 p14369868674479 (by decide) 28739737348957 z0 (by decide +kernel)
  have z2 : 3475079∈P := h.next 3475079 p3475079 (by decide) 14369868674479 z1 (by decide +kernel)
  let S : Finset ℕ := {28739737348957,14369868674479,3475079}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase367 {P : Finset ℕ} (h : OddRules 367 P) : False := by
  have z0 : 2203∈P := h.initial 2203 p2203 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 2203 z0 (by decide +kernel)
  have z2 : 29∈P := h.next 29 p29 (by decide) 2203 z0 (by decide +kernel)
  let S : Finset ℕ := {2203,19,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase368 {P : Finset ℕ} (h : OddRules 368 P) : False := by
  have z0 : 65537∈P := h.initial 65537 p65537 (by decide) (by decide +kernel)
  have z1 : 331∈P := h.next 331 p331 (by decide) 65537 z0 (by decide +kernel)
  have z2 : 83∈P := h.next 83 p83 (by decide) 331 z1 (by decide +kernel)
  have z3 : 76392570609857∈P := h.initial 76392570609857 p76392570609857 (by decide) (by decide +kernel)
  have z4 : 167∈P := h.next 167 p167 (by decide) 76392570609857 z3 (by decide +kernel)
  let S : Finset ℕ := {65537,331,83,76392570609857,167}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase373 {P : Finset ℕ} (h : OddRules 373 P) : False := by
  have z0 : 60427∈P := h.initial 60427 p60427 (by decide) (by decide +kernel)
  have z1 : 15107∈P := h.next 15107 p15107 (by decide) 60427 z0 (by decide +kernel)
  have z2 : 1259∈P := h.next 1259 p1259 (by decide) 15107 z1 (by decide +kernel)
  have z3 : 694579497316894264425661243659806371972188318857∈P := h.initial 694579497316894264425661243659806371972188318857 p694579497316894264425661243659806371972188318857 (by decide) (by decide +kernel)
  have z4 : 29∈P := h.next 29 p29 (by decide) 694579497316894264425661243659806371972188318857 z3 (by decide +kernel)
  let S : Finset ℕ := {60427,15107,1259,694579497316894264425661243659806371972188318857,29}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase376 {P : Finset ℕ} (h : OddRules 376 P) : False := by
  have z0 : 3853249∈P := h.initial 3853249 p3853249 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3853249}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase379 {P : Finset ℕ} (h : OddRules 379 P) : False := by
  have z0 : 15012732261073∈P := h.initial 15012732261073 p15012732261073 (by decide) (by decide +kernel)
  have z1 : 1492616053∈P := h.next 1492616053 p1492616053 (by decide) 15012732261073 z0 (by decide +kernel)
  have z2 : 7245709∈P := h.next 7245709 p7245709 (by decide) 1492616053 z1 (by decide +kernel)
  have z3 : 37∈P := h.next 37 p37 (by decide) 7245709 z2 (by decide +kernel)
  have z4 : 19∈P := h.next 19 p19 (by decide) 37 z3 (by decide +kernel)
  let S : Finset ℕ := {15012732261073,1492616053,7245709,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase382 {P : Finset ℕ} (h : OddRules 382 P) : False := by
  have z0 : 3821∈P := h.initial 3821 p3821 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3821}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase383 {P : Finset ℕ} (h : OddRules 383 P) : False := by
  have z0 : 1351710731785981752792617∈P := h.initial 1351710731785981752792617 p1351710731785981752792617 (by decide) (by decide +kernel)
  have z1 : 20480465633120935648373∈P := h.next 20480465633120935648373 p20480465633120935648373 (by decide) 1351710731785981752792617 z0 (by decide +kernel)
  have z2 : 487630134121927039247∈P := h.next 487630134121927039247 p487630134121927039247 (by decide) 20480465633120935648373 z1 (by decide +kernel)
  have z3 : 3359∈P := h.next 3359 p3359 (by decide) 487630134121927039247 z2 (by decide +kernel)
  let S : Finset ℕ := {1351710731785981752792617,20480465633120935648373,487630134121927039247,3359}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase386 {P : Finset ℕ} (h : OddRules 386 P) : False := by
  have z0 : 3089∈P := h.initial 3089 p3089 (by decide) (by decide +kernel)
  let S : Finset ℕ := {3089}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase388 {P : Finset ℕ} (h : OddRules 388 P) : False := by
  have z0 : 17∈P := h.initial 17 p17 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 25507121∈P := h.initial 25507121 p25507121 (by decide) (by decide +kernel)
  have z5 : 251∈P := h.next 251 p251 (by decide) 25507121 z4 (by decide +kernel)
  have z6 : 16937∈P := h.next 16937 p16937 (by decide) 25507121 z4 (by decide +kernel)
  let S : Finset ℕ := {17,547,137,23,25507121,251,16937}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase389 {P : Finset ℕ} (h : OddRules 389 P) : False := by
  have z0 : 1074456464321∈P := h.initial 1074456464321 p1074456464321 (by decide) (by decide +kernel)
  have z1 : 1019∈P := h.next 1019 p1019 (by decide) 1074456464321 z0 (by decide +kernel)
  have z2 : 175737073∈P := h.next 175737073 p175737073 (by decide) 1074456464321 z0 (by decide +kernel)
  have z3 : 1597∈P := h.next 1597 p1597 (by decide) 175737073 z2 (by decide +kernel)
  let S : Finset ℕ := {1074456464321,1019,175737073,1597}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase394 {P : Finset ℕ} (h : OddRules 394 P) : False := by
  have z0 : 4729∈P := h.initial 4729 p4729 (by decide) (by decide +kernel)
  let S : Finset ℕ := {4729}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase397 {P : Finset ℕ} (h : OddRules 397 P) : False := by
  have z0 : 13499∈P := h.initial 13499 p13499 (by decide) (by decide +kernel)
  let S : Finset ℕ := {13499}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase398 {P : Finset ℕ} (h : OddRules 398 P) : False := by
  have z0 : 797∈P := h.initial 797 p797 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 797 z0 (by decide +kernel)
  let S : Finset ℕ := {797,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase401 {P : Finset ℕ} (h : OddRules 401 P) : False := by
  have z0 : 18885983617∈P := h.initial 18885983617 p18885983617 (by decide) (by decide +kernel)
  have z1 : 304612639∈P := h.next 304612639 p304612639 (by decide) 18885983617 z0 (by decide +kernel)
  have z2 : 40507∈P := h.next 40507 p40507 (by decide) 304612639 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 40507 z2 (by decide +kernel)
  let S : Finset ℕ := {18885983617,304612639,40507,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase404 {P : Finset ℕ} (h : OddRules 404 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 4126631533969610752526181761∈P := h.initial 4126631533969610752526181761 p4126631533969610752526181761 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,4126631533969610752526181761}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase409 {P : Finset ℕ} (h : OddRules 409 P) : False := by
  have z0 : 176596029450915408652219208387∈P := h.initial 176596029450915408652219208387 p176596029450915408652219208387 (by decide) (by decide +kernel)
  have z1 : 4905445262525428018117200233∈P := h.next 4905445262525428018117200233 p4905445262525428018117200233 (by decide) 176596029450915408652219208387 z0 (by decide +kernel)
  have z2 : 13∈P := h.next 13 p13 (by decide) 4905445262525428018117200233 z1 (by decide +kernel)
  have z3 : 139∈P := h.next 139 p139 (by decide) 4905445262525428018117200233 z1 (by decide +kernel)
  let S : Finset ℕ := {176596029450915408652219208387,4905445262525428018117200233,13,139}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase412 {P : Finset ℕ} (h : OddRules 412 P) : False := by
  have z0 : 454849∈P := h.initial 454849 p454849 (by decide) (by decide +kernel)
  let S : Finset ℕ := {454849}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase419 {P : Finset ℕ} (h : OddRules 419 P) : False := by
  have z0 : 548560489336890960473978059∈P := h.initial 548560489336890960473978059 p548560489336890960473978059 (by decide) (by decide +kernel)
  have z1 : 149∈P := h.next 149 p149 (by decide) 548560489336890960473978059 z0 (by decide +kernel)
  let S : Finset ℕ := {548560489336890960473978059,149}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase421 {P : Finset ℕ} (h : OddRules 421 P) : False := by
  have z0 : 32983076027612611∈P := h.initial 32983076027612611 p32983076027612611 (by decide) (by decide +kernel)
  have z1 : 19∈P := h.next 19 p19 (by decide) 32983076027612611 z0 (by decide +kernel)
  have z2 : 1109∈P := h.next 1109 p1109 (by decide) 32983076027612611 z0 (by decide +kernel)
  let S : Finset ℕ := {32983076027612611,19,1109}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase422 {P : Finset ℕ} (h : OddRules 422 P) : False := by
  have z0 : 95110361∈P := h.initial 95110361 p95110361 (by decide) (by decide +kernel)
  have z1 : 587101∈P := h.next 587101 p587101 (by decide) 95110361 z0 (by decide +kernel)
  have z2 : 373∈P := h.next 373 p373 (by decide) 587101 z1 (by decide +kernel)
  have z3 : 787∈P := h.next 787 p787 (by decide) 587101 z1 (by decide +kernel)
  have z4 : 197∈P := h.next 197 p197 (by decide) 787 z3 (by decide +kernel)
  let S : Finset ℕ := {95110361,587101,373,787,197}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 11 p11 (by decide) S sub (by decide +kernel)

private def batch0 : List ℕ := [10, 12, 14, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 37, 40]
private theorem close0 {d : ℕ} {P : Finset ℕ} (md : d∈batch0) (h : OddRules d P) : False := by
  simp only [batch0,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase10 h
  · exact oddCase12 h
  · exact oddCase14 h
  · exact oddCase18 h
  · exact oddCase20 h
  · exact oddCase21 h
  · exact oddCase22 h
  · exact oddCase23 h
  · exact oddCase24 h
  · exact oddCase25 h
  · exact oddCase26 h
  · exact oddCase27 h
  · exact oddCase28 h
  · exact oddCase29 h
  · exact oddCase31 h
  · exact oddCase32 h
  · exact oddCase33 h
  · exact oddCase35 h
  · exact oddCase37 h
  · exact oddCase40 h

private def batch1 : List ℕ := [41, 43, 47, 48, 49, 53, 56, 57, 59, 61, 64, 67, 71, 73, 79, 80, 83, 86, 89, 94]
private theorem close1 {d : ℕ} {P : Finset ℕ} (md : d∈batch1) (h : OddRules d P) : False := by
  simp only [batch1,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase41 h
  · exact oddCase43 h
  · exact oddCase47 h
  · exact oddCase48 h
  · exact oddCase49 h
  · exact oddCase53 h
  · exact oddCase56 h
  · exact oddCase57 h
  · exact oddCase59 h
  · exact oddCase61 h
  · exact oddCase64 h
  · exact oddCase67 h
  · exact oddCase71 h
  · exact oddCase73 h
  · exact oddCase79 h
  · exact oddCase80 h
  · exact oddCase83 h
  · exact oddCase86 h
  · exact oddCase89 h
  · exact oddCase94 h

private def batch2 : List ℕ := [97, 101, 103, 106, 107, 109, 113, 118, 122, 127, 128, 131, 134, 137, 139, 256, 257, 262, 263, 268]
private theorem close2 {d : ℕ} {P : Finset ℕ} (md : d∈batch2) (h : OddRules d P) : False := by
  simp only [batch2,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase97 h
  · exact oddCase101 h
  · exact oddCase103 h
  · exact oddCase106 h
  · exact oddCase107 h
  · exact oddCase109 h
  · exact oddCase113 h
  · exact oddCase118 h
  · exact oddCase122 h
  · exact oddCase127 h
  · exact oddCase128 h
  · exact oddCase131 h
  · exact oddCase134 h
  · exact oddCase137 h
  · exact oddCase139 h
  · exact oddCase256 h
  · exact oddCase257 h
  · exact oddCase262 h
  · exact oddCase263 h
  · exact oddCase268 h

private def batch3 : List ℕ := [269, 271, 272, 274, 277, 278, 281, 283, 284, 289, 292, 293, 296, 298, 302, 304, 307, 311, 313, 314]
private theorem close3 {d : ℕ} {P : Finset ℕ} (md : d∈batch3) (h : OddRules d P) : False := by
  simp only [batch3,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase269 h
  · exact oddCase271 h
  · exact oddCase272 h
  · exact oddCase274 h
  · exact oddCase277 h
  · exact oddCase278 h
  · exact oddCase281 h
  · exact oddCase283 h
  · exact oddCase284 h
  · exact oddCase289 h
  · exact oddCase292 h
  · exact oddCase293 h
  · exact oddCase296 h
  · exact oddCase298 h
  · exact oddCase302 h
  · exact oddCase304 h
  · exact oddCase307 h
  · exact oddCase311 h
  · exact oddCase313 h
  · exact oddCase314 h

private def batch4 : List ℕ := [316, 317, 323, 326, 328, 331, 332, 334, 337, 344, 346, 347, 349, 353, 356, 358, 359, 361, 362, 367]
private theorem close4 {d : ℕ} {P : Finset ℕ} (md : d∈batch4) (h : OddRules d P) : False := by
  simp only [batch4,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase316 h
  · exact oddCase317 h
  · exact oddCase323 h
  · exact oddCase326 h
  · exact oddCase328 h
  · exact oddCase331 h
  · exact oddCase332 h
  · exact oddCase334 h
  · exact oddCase337 h
  · exact oddCase344 h
  · exact oddCase346 h
  · exact oddCase347 h
  · exact oddCase349 h
  · exact oddCase353 h
  · exact oddCase356 h
  · exact oddCase358 h
  · exact oddCase359 h
  · exact oddCase361 h
  · exact oddCase362 h
  · exact oddCase367 h

private def batch5 : List ℕ := [368, 373, 376, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409, 412, 419, 421, 422]
private theorem close5 {d : ℕ} {P : Finset ℕ} (md : d∈batch5) (h : OddRules d P) : False := by
  simp only [batch5,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase368 h
  · exact oddCase373 h
  · exact oddCase376 h
  · exact oddCase379 h
  · exact oddCase382 h
  · exact oddCase383 h
  · exact oddCase386 h
  · exact oddCase388 h
  · exact oddCase389 h
  · exact oddCase394 h
  · exact oddCase397 h
  · exact oddCase398 h
  · exact oddCase401 h
  · exact oddCase404 h
  · exact oddCase409 h
  · exact oddCase412 h
  · exact oddCase419 h
  · exact oddCase421 h
  · exact oddCase422 h

private def joined5 : List ℕ := batch5
private theorem closeJoined5 {d : ℕ} {P : Finset ℕ} (md : d∈joined5) (h : OddRules d P) : False := by
  exact close5 md h

private def joined4 : List ℕ := batch4 ++ joined5
private theorem closeJoined4 {d : ℕ} {P : Finset ℕ} (md : d∈joined4) (h : OddRules d P) : False := by
  change d ∈ batch4 ++ joined5 at md
  exact (List.mem_append.mp md).elim (fun left => close4 left h) (fun right => closeJoined5 right h)

private def joined3 : List ℕ := batch3 ++ joined4
private theorem closeJoined3 {d : ℕ} {P : Finset ℕ} (md : d∈joined3) (h : OddRules d P) : False := by
  change d ∈ batch3 ++ joined4 at md
  exact (List.mem_append.mp md).elim (fun left => close3 left h) (fun right => closeJoined4 right h)

private def joined2 : List ℕ := batch2 ++ joined3
private theorem closeJoined2 {d : ℕ} {P : Finset ℕ} (md : d∈joined2) (h : OddRules d P) : False := by
  change d ∈ batch2 ++ joined3 at md
  exact (List.mem_append.mp md).elim (fun left => close2 left h) (fun right => closeJoined3 right h)

private def joined1 : List ℕ := batch1 ++ joined2
private theorem closeJoined1 {d : ℕ} {P : Finset ℕ} (md : d∈joined1) (h : OddRules d P) : False := by
  change d ∈ batch1 ++ joined2 at md
  exact (List.mem_append.mp md).elim (fun left => close1 left h) (fun right => closeJoined2 right h)

private def joined0 : List ℕ := batch0 ++ joined1
private theorem closeJoined0 {d : ℕ} {P : Finset ℕ} (md : d∈joined0) (h : OddRules d P) : False := by
  change d ∈ batch0 ++ joined1 at md
  exact (List.mem_append.mp md).elim (fun left => close0 left h) (fun right => closeJoined1 right h)

/-- Bases whose odd multiples are all excluded in the original balance. -/
def newBases : List ℕ := joined0
private theorem closes {d : ℕ} {P : Finset ℕ} (md : d∈newBases) (h : OddRules d P) : False := closeJoined0 md h

theorem expanded_odd_multiples {n d w : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7)
    (md : d∈newBases) (hw : Odd w) : padicValNat 2 n ≠ d*w := by
  intro eq
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance perfect onlyThree exp
  rw [eq] at E
  have gt (p : ℕ) (hp : p∈P) : p.Prime ∧ 3<p := by
    have ⟨prime,notTwo⟩ := pr p hp
    have notThree : p≠3 := fun same => no3 (same ▸ hp)
    have lower := prime.two_le
    exact ⟨prime,by omega⟩
  exact closes md (descend hw (rules gt E))

private def choiceTable : List ℕ := [256, 257, 86, 37, 20, 29, 262, 263, 24, 53, 14, 89, 268, 269, 10, 271, 272, 21, 274, 25, 12, 277, 278, 31, 40, 281, 94, 283, 284, 57, 22, 41, 32, 289, 10, 97, 292, 293, 14, 59, 296, 27, 298, 23, 12, 43, 302, 101, 304, 61, 18, 307, 28, 103, 10, 311, 24, 313, 314, 21, 316, 317, 106, 29, 64, 107, 14, 323, 12, 25, 326, 109, 328, 47, 10, 331, 332, 37, 334, 67, 48, 337, 26, 113, 20, 31, 18, 49, 344, 23, 346, 347, 12, 349, 10, 27, 32, 353, 118, 71, 356, 21, 358, 359, 24, 361, 362, 33, 28, 73, 122, 367, 368, 41, 10, 53, 12, 373, 22, 25, 376, 29, 14, 379, 20, 127, 382, 383, 128, 35, 386, 43, 388, 389, 10, 23, 56, 131, 394, 79, 12, 397, 398, 21, 80, 401, 134, 31, 404, 27, 14, 37, 24, 409, 10, 137, 412, 59, 18, 83, 32, 139, 22, 419, 12, 421, 422, 47]
private theorem cover : ∀i : Fin 168, let m:=i.val+256
    let d:=choiceTable.getD i.val 1
    d∈newBases ∧ Odd (m/d) ∧ m=d*(m/d) := by decide +kernel

theorem expanded_finite_bound {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7) :
    423<padicValNat 2 n := by
  by_contra! upper
  have lower := unitary_exponent perfect onlyThree exp
  let i : Fin 168 := ⟨padicValNat 2 n-256,by omega⟩
  obtain ⟨mem,odd,eq⟩ := cover i
  have point : i.val+256=padicValNat 2 n := by dsimp [i]; omega
  rw [point] at odd eq
  exact expanded_odd_multiples perfect onlyThree exp mem odd eq

end OMA.SmallSevenExponents
#print axioms OMA.SmallSevenExponents.expanded_odd_multiples
#print axioms OMA.SmallSevenExponents.expanded_finite_bound
