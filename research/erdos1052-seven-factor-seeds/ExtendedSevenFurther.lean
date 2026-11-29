import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! Exact exclusion of small exponents of two when the only repeated odd
prime is three and its exponent is seven. The small-exponent prime closures
and primality factor data are from @nocluetoday's public integer certificates
(commit 67c2f6836e8a17816ab6cce97be8a812400b5119). Here each exponent needs
only a short list of forced primes. Their shifted product alone exceeds one
prime budget in the exact balance. There is no need to prove that the listed
primes exhaust the support. All modular and factor checks are kernel proofs. -/

namespace OMA.FurtherSevenExponents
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

theorem verifiedPrime (p a : ℕ) (factors : List ℕ) (bound : p<2^1536)
    (factorization : factors.prod=p-1) (primeFactors : certified factors)
    (full : squarePower (a : ZMod p) (p-1) 1536=1)
    (properPowers : factors.all (fun q => decide (squarePower (a : ZMod p) ((p-1)/q) 1536≠1))=true) :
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

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p2983620281 : Nat.Prime 2983620281 :=
  LargerPrimes.verifiedPrime 2983620281 3 [2, 2, 2, 5, 173, 359, 1201] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p173,p359,p1201,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p1381 : Nat.Prime 1381 := by norm_num

private theorem p5737 : Nat.Prime 5737 := by norm_num

private theorem p173624569 : Nat.Prime 173624569 :=
  LargerPrimes.verifiedPrime 173624569 7 [2, 2, 2, 3, 13, 97, 5737] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p13,p97,p5737,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p15361 : Nat.Prime 15361 :=
  LargerPrimes.verifiedPrime 15361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p35790914947 : Nat.Prime 35790914947 :=
  LargerPrimes.verifiedPrime 35790914947 2 [2, 3, 17, 53, 431, 15361] (by decide) (by decide)
    ⟨p2,p3,p17,p53,p431,p15361,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 :=
  LargerPrimes.verifiedPrime 53058511043237064262021661839681 19 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 151, 677, 1381, 173624569, 35790914947] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p5,p7,p151,p677,p1381,p173624569,p35790914947,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p609912029 : Nat.Prime 609912029 :=
  LargerPrimes.verifiedPrime 609912029 2 [2, 2, 11, 59, 103, 2281] (by decide) (by decide)
    ⟨p2,p2,p11,p59,p103,p2281,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p45061 : Nat.Prime 45061 :=
  LargerPrimes.verifiedPrime 45061 2 [2, 2, 3, 5, 751] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p751,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4138609 : Nat.Prime 4138609 :=
  LargerPrimes.verifiedPrime 4138609 13 [2, 2, 2, 2, 3, 151, 571] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p151,p571,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p16554437 : Nat.Prime 16554437 :=
  LargerPrimes.verifiedPrime 16554437 2 [2, 2, 4138609] (by decide) (by decide)
    ⟨p2,p2,p4138609,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1809697712203883 : Nat.Prime 1809697712203883 :=
  LargerPrimes.verifiedPrime 1809697712203883 5 [2, 1213, 45061, 16554437] (by decide) (by decide)
    ⟨p2,p1213,p45061,p16554437,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5051 : Nat.Prime 5051 := by norm_num

private theorem p10103 : Nat.Prime 10103 :=
  LargerPrimes.verifiedPrime 10103 5 [2, 5051] (by decide) (by decide)
    ⟨p2,p5051,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p294906571 : Nat.Prime 294906571 :=
  LargerPrimes.verifiedPrime 294906571 7 [2, 3, 5, 7, 139, 10103] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p139,p10103,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4718505137 : Nat.Prime 4718505137 :=
  LargerPrimes.verifiedPrime 4718505137 3 [2, 2, 2, 2, 294906571] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p294906571,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p827 : Nat.Prime 827 := by norm_num

private theorem p11915417 : Nat.Prime 11915417 :=
  LargerPrimes.verifiedPrime 11915417 3 [2, 2, 2, 827, 1801] (by decide) (by decide)
    ⟨p2,p2,p2,p827,p1801,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p786417523 : Nat.Prime 786417523 :=
  LargerPrimes.verifiedPrime 786417523 2 [2, 3, 11, 11915417] (by decide) (by decide)
    ⟨p2,p3,p11,p11915417,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p607 : Nat.Prime 607 := by norm_num

private theorem p541531 : Nat.Prime 541531 :=
  LargerPrimes.verifiedPrime 541531 7 [2, 3, 3, 5, 11, 547] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p11,p547,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7889023609 : Nat.Prime 7889023609 :=
  LargerPrimes.verifiedPrime 7889023609 7 [2, 2, 2, 3, 607, 541531] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p607,p541531,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3659 : Nat.Prime 3659 := by norm_num

private theorem p907433 : Nat.Prime 907433 :=
  LargerPrimes.verifiedPrime 907433 3 [2, 2, 2, 31, 3659] (by decide) (by decide)
    ⟨p2,p2,p2,p31,p3659,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1562599627 : Nat.Prime 1562599627 :=
  LargerPrimes.verifiedPrime 1562599627 3 [2, 3, 7, 41, 907433] (by decide) (by decide)
    ⟨p2,p3,p7,p41,p907433,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6250398509 : Nat.Prime 6250398509 :=
  LargerPrimes.verifiedPrime 6250398509 2 [2, 2, 1562599627] (by decide) (by decide)
    ⟨p2,p2,p1562599627,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 := by norm_num

private theorem p2017 : Nat.Prime 2017 := by norm_num

private theorem p80681 : Nat.Prime 80681 :=
  LargerPrimes.verifiedPrime 80681 3 [2, 2, 2, 5, 2017] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p2017,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p52442651 : Nat.Prime 52442651 :=
  LargerPrimes.verifiedPrime 52442651 2 [2, 5, 5, 13, 80681] (by decide) (by decide)
    ⟨p2,p5,p5,p13,p80681,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1573279531 : Nat.Prime 1573279531 :=
  LargerPrimes.verifiedPrime 1573279531 2 [2, 3, 5, 52442651] (by decide) (by decide)
    ⟨p2,p3,p5,p52442651,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p130651 : Nat.Prime 130651 :=
  LargerPrimes.verifiedPrime 130651 3 [2, 3, 5, 5, 13, 67] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p13,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p474850798199 : Nat.Prime 474850798199 :=
  LargerPrimes.verifiedPrime 474850798199 7 [2, 7, 17, 15271, 130651] (by decide) (by decide)
    ⟨p2,p7,p17,p15271,p130651,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1494146082170996729339 : Nat.Prime 1494146082170996729339 :=
  LargerPrimes.verifiedPrime 1494146082170996729339 2 [2, 1573279531, 474850798199] (by decide) (by decide)
    ⟨p2,p1573279531,p474850798199,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p347571569674043185765596936547 : Nat.Prime 347571569674043185765596936547 :=
  LargerPrimes.verifiedPrime 347571569674043185765596936547 2 [2, 3, 11, 1597, 2207, 1494146082170996729339] (by decide) (by decide)
    ⟨p2,p3,p11,p1597,p2207,p1494146082170996729339,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p41556581584859030984269154611961743619460332939 : Nat.Prime 41556581584859030984269154611961743619460332939 :=
  LargerPrimes.verifiedPrime 41556581584859030984269154611961743619460332939 6 [2, 29, 271, 1217, 6250398509, 347571569674043185765596936547] (by decide) (by decide)
    ⟨p2,p29,p271,p1217,p6250398509,p347571569674043185765596936547,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p24109 : Nat.Prime 24109 :=
  LargerPrimes.verifiedPrime 24109 2 [2, 2, 3, 7, 7, 41] (by decide) (by decide)
    ⟨p2,p2,p3,p7,p7,p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p17458241 : Nat.Prime 17458241 :=
  LargerPrimes.verifiedPrime 17458241 3 [2, 2, 2, 2, 2, 2, 5, 89, 613] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p89,p613,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p2143 : Nat.Prime 2143 := by norm_num

private theorem p3061 : Nat.Prime 3061 := by norm_num

private theorem p8161 : Nat.Prime 8161 := by norm_num

private theorem p11119 : Nat.Prime 11119 :=
  LargerPrimes.verifiedPrime 11119 3 [2, 3, 17, 109] (by decide) (by decide)
    ⟨p2,p3,p17,p109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13669 : Nat.Prime 13669 :=
  LargerPrimes.verifiedPrime 13669 6 [2, 2, 3, 17, 67] (by decide) (by decide)
    ⟨p2,p2,p3,p17,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p26317 : Nat.Prime 26317 :=
  LargerPrimes.verifiedPrime 26317 6 [2, 2, 3, 3, 17, 43] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p17,p43,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p123931 : Nat.Prime 123931 :=
  LargerPrimes.verifiedPrime 123931 3 [2, 3, 3, 3, 3, 3, 3, 5, 17] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p3,p3,p5,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p131071 : Nat.Prime 131071 :=
  LargerPrimes.verifiedPrime 131071 3 [2, 3, 5, 17, 257] (by decide) (by decide)
    ⟨p2,p3,p5,p17,p257,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p354689 : Nat.Prime 354689 :=
  LargerPrimes.verifiedPrime 354689 3 [2, 2, 2, 2, 2, 2, 2, 17, 163] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p163,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4219 : Nat.Prime 4219 := by norm_num

private theorem p2582029 : Nat.Prime 2582029 :=
  LargerPrimes.verifiedPrime 2582029 6 [2, 2, 3, 3, 17, 4219] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p17,p4219,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6961 : Nat.Prime 6961 := by norm_num

private theorem p4260133 : Nat.Prime 4260133 :=
  LargerPrimes.verifiedPrime 4260133 5 [2, 2, 3, 3, 17, 6961] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p17,p6961,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3583 : Nat.Prime 3583 := by norm_num

private theorem p40932193 : Nat.Prime 40932193 :=
  LargerPrimes.verifiedPrime 40932193 5 [2, 2, 2, 2, 2, 3, 7, 17, 3583] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p7,p17,p3583,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p23633 : Nat.Prime 23633 :=
  LargerPrimes.verifiedPrime 23633 5 [2, 2, 2, 2, 7, 211] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p7,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p318194713 : Nat.Prime 318194713 :=
  LargerPrimes.verifiedPrime 318194713 10 [2, 2, 2, 3, 3, 11, 17, 23633] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p11,p17,p23633,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p76511 : Nat.Prime 76511 :=
  LargerPrimes.verifiedPrime 76511 7 [2, 5, 7, 1093] (by decide) (by decide)
    ⟨p2,p5,p7,p1093,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1326700741 : Nat.Prime 1326700741 :=
  LargerPrimes.verifiedPrime 1326700741 13 [2, 2, 3, 5, 17, 17, 76511] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p17,p17,p76511,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p348937 : Nat.Prime 348937 :=
  LargerPrimes.verifiedPrime 348937 5 [2, 2, 2, 3, 7, 31, 67] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p7,p31,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p26159806891 : Nat.Prime 26159806891 :=
  LargerPrimes.verifiedPrime 26159806891 3 [2, 3, 3, 5, 7, 7, 17, 348937] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p7,p7,p17,p348937,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p9109 : Nat.Prime 9109 := by norm_num

private theorem p1467129352609 : Nat.Prime 1467129352609 :=
  LargerPrimes.verifiedPrime 1467129352609 11 [2, 2, 2, 2, 2, 3, 3, 17, 67, 491, 9109] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p17,p67,p491,p9109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1205951 : Nat.Prime 1205951 :=
  LargerPrimes.verifiedPrime 1205951 13 [2, 5, 5, 89, 271] (by decide) (by decide)
    ⟨p2,p5,p5,p89,p271,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2879347902817 : Nat.Prime 2879347902817 :=
  LargerPrimes.verifiedPrime 2879347902817 15 [2, 2, 2, 2, 2, 3, 7, 11, 17, 19, 1205951] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p7,p11,p17,p19,p1205951,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p591181 : Nat.Prime 591181 :=
  LargerPrimes.verifiedPrime 591181 2 [2, 2, 3, 5, 59, 167] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p59,p167,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p27439122228481 : Nat.Prime 27439122228481 :=
  LargerPrimes.verifiedPrime 27439122228481 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 17, 79, 591181] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p5,p17,p79,p591181,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p243367 : Nat.Prime 243367 :=
  LargerPrimes.verifiedPrime 243367 3 [2, 3, 47, 863] (by decide) (by decide)
    ⟨p2,p3,p47,p863,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p46239731 : Nat.Prime 46239731 :=
  LargerPrimes.verifiedPrime 46239731 6 [2, 5, 19, 243367] (by decide) (by decide)
    ⟨p2,p5,p19,p243367,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p737539985835313 : Nat.Prime 737539985835313 :=
  LargerPrimes.verifiedPrime 737539985835313 5 [2, 2, 2, 2, 3, 11, 17, 1777, 46239731] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p11,p17,p1777,p46239731,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2897 : Nat.Prime 2897 := by norm_num

private theorem p10093 : Nat.Prime 10093 :=
  LargerPrimes.verifiedPrime 10093 2 [2, 2, 3, 29, 29] (by decide) (by decide)
    ⟨p2,p2,p3,p29,p29,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p12893 : Nat.Prime 12893 :=
  LargerPrimes.verifiedPrime 12893 3 [2, 2, 11, 293] (by decide) (by decide)
    ⟨p2,p2,p11,p293,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p77359 : Nat.Prime 77359 :=
  LargerPrimes.verifiedPrime 77359 3 [2, 3, 12893] (by decide) (by decide)
    ⟨p2,p3,p12893,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p12458723489217613 : Nat.Prime 12458723489217613 :=
  LargerPrimes.verifiedPrime 12458723489217613 5 [2, 2, 3, 3, 3, 3, 17, 2897, 10093, 77359] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p3,p17,p2897,p10093,p77359,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8263 : Nat.Prime 8263 := by norm_num

private theorem p33053 : Nat.Prime 33053 :=
  LargerPrimes.verifiedPrime 33053 2 [2, 2, 8263] (by decide) (by decide)
    ⟨p2,p2,p8263,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p72778369 : Nat.Prime 72778369 :=
  LargerPrimes.verifiedPrime 72778369 7 [2, 2, 2, 2, 2, 2, 2, 3, 13, 61, 239] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p13,p61,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p238495197879143209 : Nat.Prime 238495197879143209 :=
  LargerPrimes.verifiedPrime 238495197879143209 19 [2, 2, 2, 3, 3, 3, 3, 3, 3, 17, 33053, 72778369] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p3,p17,p33053,p72778369,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p853 : Nat.Prime 853 := by norm_num

private theorem p5399 : Nat.Prime 5399 := by norm_num

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p1543 : Nat.Prime 1543 := by norm_num

private theorem p4204230617 : Nat.Prime 4204230617 :=
  LargerPrimes.verifiedPrime 4204230617 3 [2, 2, 2, 421, 809, 1543] (by decide) (by decide)
    ⟨p2,p2,p2,p421,p809,p1543,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p75676151107 : Nat.Prime 75676151107 :=
  LargerPrimes.verifiedPrime 75676151107 3 [2, 3, 3, 4204230617] (by decide) (by decide)
    ⟨p2,p3,p3,p4204230617,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p800502326409847 : Nat.Prime 800502326409847 :=
  LargerPrimes.verifiedPrime 800502326409847 3 [2, 3, 41, 43, 75676151107] (by decide) (by decide)
    ⟨p2,p3,p41,p43,p75676151107,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p75582488424179347083438319 : Nat.Prime 75582488424179347083438319 :=
  LargerPrimes.verifiedPrime 75582488424179347083438319 6 [2, 3, 3, 17, 67, 853, 5399, 800502326409847] (by decide) (by decide)
    ⟨p2,p3,p3,p17,p67,p853,p5399,p800502326409847,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18446744069414584321 : Nat.Prime 18446744069414584321 :=
  LargerPrimes.verifiedPrime 18446744069414584321 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 257, 65537] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p17,p257,p65537,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p216173 : Nat.Prime 216173 :=
  LargerPrimes.verifiedPrime 216173 2 [2, 2, 11, 17, 17, 17] (by decide) (by decide)
    ⟨p2,p2,p11,p17,p17,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14267419 : Nat.Prime 14267419 :=
  LargerPrimes.verifiedPrime 14267419 2 [2, 3, 11, 216173] (by decide) (by decide)
    ⟨p2,p3,p11,p216173,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1983342450029 : Nat.Prime 1983342450029 :=
  LargerPrimes.verifiedPrime 1983342450029 2 [2, 2, 23, 1511, 14267419] (by decide) (by decide)
    ⟨p2,p2,p23,p1511,p14267419,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p117709 : Nat.Prime 117709 :=
  LargerPrimes.verifiedPrime 117709 2 [2, 2, 3, 17, 577] (by decide) (by decide)
    ⟨p2,p2,p3,p17,p577,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p470837 : Nat.Prime 470837 :=
  LargerPrimes.verifiedPrime 470837 2 [2, 2, 117709] (by decide) (by decide)
    ⟨p2,p2,p117709,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8475067 : Nat.Prime 8475067 :=
  LargerPrimes.verifiedPrime 8475067 2 [2, 3, 3, 470837] (by decide) (by decide)
    ⟨p2,p3,p3,p470837,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p644801 : Nat.Prime 644801 :=
  LargerPrimes.verifiedPrime 644801 3 [2, 2, 2, 2, 2, 2, 5, 5, 13, 31] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p13,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p12896021 : Nat.Prime 12896021 :=
  LargerPrimes.verifiedPrime 12896021 2 [2, 2, 5, 644801] (by decide) (by decide)
    ⟨p2,p2,p5,p644801,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3249797293 : Nat.Prime 3249797293 :=
  LargerPrimes.verifiedPrime 3249797293 2 [2, 2, 3, 3, 7, 12896021] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p7,p12896021,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p59105668059197932127 : Nat.Prime 59105668059197932127 :=
  LargerPrimes.verifiedPrime 59105668059197932127 5 [2, 29, 37, 8475067, 3249797293] (by decide) (by decide)
    ⟨p2,p29,p37,p8475067,p3249797293,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11597 : Nat.Prime 11597 :=
  LargerPrimes.verifiedPrime 11597 3 [2, 2, 13, 223] (by decide) (by decide)
    ⟨p2,p2,p13,p223,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4852463129 : Nat.Prime 4852463129 :=
  LargerPrimes.verifiedPrime 4852463129 3 [2, 2, 2, 193, 271, 11597] (by decide) (by decide)
    ⟨p2,p2,p2,p193,p271,p11597,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p17443 : Nat.Prime 17443 :=
  LargerPrimes.verifiedPrime 17443 2 [2, 3, 3, 3, 17, 19] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p17,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4988699 : Nat.Prime 4988699 :=
  LargerPrimes.verifiedPrime 4988699 2 [2, 11, 13, 17443] (by decide) (by decide)
    ⟨p2,p11,p13,p17443,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p224561296787 : Nat.Prime 224561296787 :=
  LargerPrimes.verifiedPrime 224561296787 2 [2, 71, 317, 4988699] (by decide) (by decide)
    ⟨p2,p71,p317,p4988699,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13076104954312123998277 : Nat.Prime 13076104954312123998277 :=
  LargerPrimes.verifiedPrime 13076104954312123998277 2 [2, 2, 3, 4852463129, 224561296787] (by decide) (by decide)
    ⟨p2,p2,p3,p4852463129,p224561296787,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 :=
  LargerPrimes.verifiedPrime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 59 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 257, 641, 673, 65537, 6700417, 22253377, 18446744069414584321, 1983342450029, 59105668059197932127, 13076104954312123998277] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p13,p17,p97,p193,p241,p257,p641,p673,p65537,p6700417,p22253377,p18446744069414584321,p1983342450029,p59105668059197932127,p13076104954312123998277,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 : Nat.Prime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 :=
  LargerPrimes.verifiedPrime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 11 [2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 19, 37, 73, 103, 109, 137, 241, 307, 409, 433, 613, 919, 953, 2143, 2857, 3061, 6529, 8161, 11119, 13669, 26317, 38737, 43691, 123931, 131071, 354689, 2582029, 4260133, 40932193, 318194713, 1326700741, 26159806891, 1467129352609, 2879347902817, 27439122228481, 737539985835313, 12458723489217613, 238495197879143209, 75582488424179347083438319, 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p7,p13,p17,p19,p37,p73,p103,p109,p137,p241,p307,p409,p433,p613,p919,p953,p2143,p2857,p3061,p6529,p8161,p11119,p13669,p26317,p38737,p43691,p123931,p131071,p354689,p2582029,p4260133,p40932193,p318194713,p1326700741,p26159806891,p1467129352609,p2879347902817,p27439122228481,p737539985835313,p12458723489217613,p238495197879143209,p75582488424179347083438319,p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p371851 : Nat.Prime 371851 :=
  LargerPrimes.verifiedPrime 371851 7 [2, 3, 5, 5, 37, 67] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p37,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7151 : Nat.Prime 7151 := by norm_num

private theorem p1021 : Nat.Prime 1021 := by norm_num

private theorem p1229 : Nat.Prime 1229 := by norm_num

private theorem p20771 : Nat.Prime 20771 :=
  LargerPrimes.verifiedPrime 20771 2 [2, 5, 31, 67] (by decide) (by decide)
    ⟨p2,p5,p31,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p27817 : Nat.Prime 27817 :=
  LargerPrimes.verifiedPrime 27817 5 [2, 2, 2, 3, 19, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p19,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p902281 : Nat.Prime 902281 :=
  LargerPrimes.verifiedPrime 902281 22 [2, 2, 2, 3, 5, 73, 103] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p73,p103,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p4344143 : Nat.Prime 4344143 :=
  LargerPrimes.verifiedPrime 4344143 10 [2, 11, 11, 29, 619] (by decide) (by decide)
    ⟨p2,p11,p11,p29,p619,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2011 : Nat.Prime 2011 := by norm_num

private theorem p1741 : Nat.Prime 1741 := by norm_num

private theorem p2319013 : Nat.Prime 2319013 :=
  LargerPrimes.verifiedPrime 2319013 2 [2, 2, 3, 3, 37, 1741] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p37,p1741,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18654140573 : Nat.Prime 18654140573 :=
  LargerPrimes.verifiedPrime 18654140573 2 [2, 2, 2011, 2319013] (by decide) (by decide)
    ⟨p2,p2,p2011,p2319013,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p987097138407446562297027108287 : Nat.Prime 987097138407446562297027108287 :=
  LargerPrimes.verifiedPrime 987097138407446562297027108287 5 [2, 61, 239, 463, 902281, 4344143, 18654140573] (by decide) (by decide)
    ⟨p2,p61,p239,p463,p902281,p4344143,p18654140573,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14921458432448378147396639454902301142300229903851 : Nat.Prime 14921458432448378147396639454902301142300229903851 :=
  LargerPrimes.verifiedPrime 14921458432448378147396639454902301142300229903851 3 [2, 3, 5, 5, 139, 1021, 1229, 20771, 27817, 987097138407446562297027108287] (by decide) (by decide)
    ⟨p2,p3,p5,p5,p139,p1021,p1229,p20771,p27817,p987097138407446562297027108287,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3307 : Nat.Prime 3307 := by norm_num

private theorem p13229 : Nat.Prime 13229 :=
  LargerPrimes.verifiedPrime 13229 2 [2, 2, 3307] (by decide) (by decide)
    ⟨p2,p2,p3307,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p26459 : Nat.Prime 26459 :=
  LargerPrimes.verifiedPrime 26459 2 [2, 13229] (by decide) (by decide)
    ⟨p2,p13229,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1231 : Nat.Prime 1231 := by norm_num

private theorem p912631 : Nat.Prime 912631 :=
  LargerPrimes.verifiedPrime 912631 6 [2, 3, 5, 29, 1049] (by decide) (by decide)
    ⟨p2,p3,p5,p29,p1049,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5680156935617 : Nat.Prime 5680156935617 :=
  LargerPrimes.verifiedPrime 5680156935617 3 [2, 2, 2, 2, 2, 2, 79, 1231, 912631] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p79,p1231,p912631,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1409 : Nat.Prime 1409 := by norm_num

private theorem p1764227 : Nat.Prime 1764227 :=
  LargerPrimes.verifiedPrime 1764227 2 [2, 17, 19, 2731] (by decide) (by decide)
    ⟨p2,p17,p19,p2731,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8778793553 : Nat.Prime 8778793553 :=
  LargerPrimes.verifiedPrime 8778793553 3 [2, 2, 2, 2, 311, 1764227] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p311,p1764227,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6917 : Nat.Prime 6917 := by norm_num

private theorem p5009 : Nat.Prime 5009 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p216107 : Nat.Prime 216107 :=
  LargerPrimes.verifiedPrime 216107 2 [2, 11, 11, 19, 47] (by decide) (by decide)
    ⟨p2,p11,p11,p19,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3025499 : Nat.Prime 3025499 :=
  LargerPrimes.verifiedPrime 3025499 2 [2, 7, 216107] (by decide) (by decide)
    ⟨p2,p7,p216107,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p163376947 : Nat.Prime 163376947 :=
  LargerPrimes.verifiedPrime 163376947 2 [2, 3, 3, 3, 3025499] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3025499,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4901308411 : Nat.Prime 4901308411 :=
  LargerPrimes.verifiedPrime 4901308411 10 [2, 3, 5, 163376947] (by decide) (by decide)
    ⟨p2,p3,p5,p163376947,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p57363423644587057 : Nat.Prime 57363423644587057 :=
  LargerPrimes.verifiedPrime 57363423644587057 11 [2, 2, 2, 2, 3, 19, 41, 313, 4901308411] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p19,p41,p313,p4901308411,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p28681711822293529 : Nat.Prime 28681711822293529 :=
  LargerPrimes.verifiedPrime 28681711822293529 11 [2, 2, 2, 3, 19, 41, 313, 4901308411] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p19,p41,p313,p4901308411,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p653 : Nat.Prime 653 := by norm_num

private theorem p20897 : Nat.Prime 20897 :=
  LargerPrimes.verifiedPrime 20897 3 [2, 2, 2, 2, 2, 653] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p653,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21341 : Nat.Prime 21341 :=
  LargerPrimes.verifiedPrime 21341 2 [2, 2, 5, 11, 97] (by decide) (by decide)
    ⟨p2,p2,p5,p11,p97,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2024020769633129857 : Nat.Prime 2024020769633129857 :=
  LargerPrimes.verifiedPrime 2024020769633129857 5 [2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p83,p157,p907,p20897,p21341,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3727 : Nat.Prime 3727 := by norm_num

private theorem p30013 : Nat.Prime 30013 :=
  LargerPrimes.verifiedPrime 30013 2 [2, 2, 3, 41, 61] (by decide) (by decide)
    ⟨p2,p2,p3,p41,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p59005559 : Nat.Prime 59005559 :=
  LargerPrimes.verifiedPrime 59005559 7 [2, 983, 30013] (by decide) (by decide)
    ⟨p2,p983,p30013,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p439827436787 : Nat.Prime 439827436787 :=
  LargerPrimes.verifiedPrime 439827436787 2 [2, 3727, 59005559] (by decide) (by decide)
    ⟨p2,p3727,p59005559,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6059942424051287 : Nat.Prime 6059942424051287 :=
  LargerPrimes.verifiedPrime 6059942424051287 5 [2, 83, 83, 439827436787] (by decide) (by decide)
    ⟨p2,p83,p83,p439827436787,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p457 : Nat.Prime 457 := by norm_num

private theorem p5651 : Nat.Prime 5651 := by norm_num

private theorem p1593583 : Nat.Prime 1593583 :=
  LargerPrimes.verifiedPrime 1593583 5 [2, 3, 47, 5651] (by decide) (by decide)
    ⟨p2,p3,p47,p5651,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1988170086631 : Nat.Prime 1988170086631 :=
  LargerPrimes.verifiedPrime 1988170086631 6 [2, 3, 5, 7, 13, 457, 1593583] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p13,p457,p1593583,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p127301 : Nat.Prime 127301 :=
  LargerPrimes.verifiedPrime 127301 2 [2, 2, 5, 5, 19, 67] (by decide) (by decide)
    ⟨p2,p2,p5,p5,p19,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5387 : Nat.Prime 5387 := by norm_num

private theorem p796801 : Nat.Prime 796801 :=
  LargerPrimes.verifiedPrime 796801 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 83] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p5,p83,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p172109017 : Nat.Prime 172109017 :=
  LargerPrimes.verifiedPrime 172109017 5 [2, 2, 2, 3, 3, 3, 796801] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p796801,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5851706579 : Nat.Prime 5851706579 :=
  LargerPrimes.verifiedPrime 5851706579 2 [2, 17, 172109017] (by decide) (by decide)
    ⟨p2,p17,p172109017,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p872056237387443473 : Nat.Prime 872056237387443473 :=
  LargerPrimes.verifiedPrime 872056237387443473 3 [2, 2, 2, 2, 7, 13, 19, 5387, 5851706579] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p7,p13,p19,p5387,p5851706579,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p507421419907334834410452157 : Nat.Prime 507421419907334834410452157 :=
  LargerPrimes.verifiedPrime 507421419907334834410452157 2 [2, 2, 3, 17, 37, 127, 607, 872056237387443473] (by decide) (by decide)
    ⟨p2,p2,p3,p17,p37,p127,p607,p872056237387443473,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p329206353952848706811958574981534811137 : Nat.Prime 329206353952848706811958574981534811137 :=
  LargerPrimes.verifiedPrime 329206353952848706811958574981534811137 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 79, 127301, 507421419907334834410452157] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p79,p127301,p507421419907334834410452157,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2687 : Nat.Prime 2687 := by norm_num

private theorem p504337 : Nat.Prime 504337 :=
  LargerPrimes.verifiedPrime 504337 5 [2, 2, 2, 2, 3, 7, 19, 79] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p7,p19,p79,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p787 : Nat.Prime 787 := by norm_num

private theorem p994769 : Nat.Prime 994769 :=
  LargerPrimes.verifiedPrime 994769 3 [2, 2, 2, 2, 79, 787] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p79,p787,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p60889 : Nat.Prime 60889 :=
  LargerPrimes.verifiedPrime 60889 21 [2, 2, 2, 3, 43, 59] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p43,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p202029703 : Nat.Prime 202029703 :=
  LargerPrimes.verifiedPrime 202029703 3 [2, 3, 7, 79, 60889] (by decide) (by decide)
    ⟨p2,p3,p7,p79,p60889,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p43441 : Nat.Prime 43441 :=
  LargerPrimes.verifiedPrime 43441 11 [2, 2, 2, 2, 3, 5, 181] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p181,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p286297736737 : Nat.Prime 286297736737 :=
  LargerPrimes.verifiedPrime 286297736737 7 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p11,p79,p79,p43441,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p11177 : Nat.Prime 11177 :=
  LargerPrimes.verifiedPrime 11177 3 [2, 2, 2, 11, 127] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8583937 : Nat.Prime 8583937 :=
  LargerPrimes.verifiedPrime 8583937 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p11177,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1113491139767 : Nat.Prime 1113491139767 :=
  LargerPrimes.verifiedPrime 1113491139767 5 [2, 79, 821, 8583937] (by decide) (by decide)
    ⟨p2,p79,p821,p8583937,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  LargerPrimes.verifiedPrime 604462909806215075725313 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 79, 8191, 121369] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p79,p8191,p121369,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2267 : Nat.Prime 2267 := by norm_num

private theorem p2789 : Nat.Prime 2789 := by norm_num

private theorem p1790539 : Nat.Prime 1790539 :=
  LargerPrimes.verifiedPrime 1790539 7 [2, 3, 107, 2789] (by decide) (by decide)
    ⟨p2,p3,p107,p2789,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p170353 : Nat.Prime 170353 :=
  LargerPrimes.verifiedPrime 170353 5 [2, 2, 2, 2, 3, 3, 7, 13, 13] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p7,p13,p13,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p661 : Nat.Prime 661 := by norm_num

private theorem p9629 : Nat.Prime 9629 := by norm_num

private theorem p12729539 : Nat.Prime 12729539 :=
  LargerPrimes.verifiedPrime 12729539 2 [2, 661, 9629] (by decide) (by decide)
    ⟨p2,p661,p9629,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p100799 : Nat.Prime 100799 :=
  LargerPrimes.verifiedPrime 100799 17 [2, 101, 499] (by decide) (by decide)
    ⟨p2,p101,p499,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1923169 : Nat.Prime 1923169 :=
  LargerPrimes.verifiedPrime 1923169 7 [2, 2, 2, 2, 2, 3, 13, 23, 67] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p13,p23,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7789 : Nat.Prime 7789 := by norm_num

private theorem p1028149 : Nat.Prime 1028149 :=
  LargerPrimes.verifiedPrime 1028149 2 [2, 2, 3, 11, 7789] (by decide) (by decide)
    ⟨p2,p2,p3,p11,p7789,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p90955997072327 : Nat.Prime 90955997072327 :=
  LargerPrimes.verifiedPrime 90955997072327 5 [2, 23, 1923169, 1028149] (by decide) (by decide)
    ⟨p2,p23,p1923169,p1028149,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2567116593690176996441 : Nat.Prime 2567116593690176996441 :=
  LargerPrimes.verifiedPrime 2567116593690176996441 6 [2, 2, 2, 5, 7, 100799, 90955997072327] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p7,p100799,p90955997072327,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p22267324975555118037241283257146989 : Nat.Prime 22267324975555118037241283257146989 :=
  LargerPrimes.verifiedPrime 22267324975555118037241283257146989 2 [2, 2, 170353, 12729539, 2567116593690176996441] (by decide) (by decide)
    ⟨p2,p2,p170353,p12729539,p2567116593690176996441,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p267207899706661416446895399085763869 : Nat.Prime 267207899706661416446895399085763869 :=
  LargerPrimes.verifiedPrime 267207899706661416446895399085763869 2 [2, 2, 3, 22267324975555118037241283257146989] (by decide) (by decide)
    ⟨p2,p2,p3,p22267324975555118037241283257146989,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3457985087701649672129542329150878771058091627 : Nat.Prime 3457985087701649672129542329150878771058091627 :=
  LargerPrimes.verifiedPrime 3457985087701649672129542329150878771058091627 2 [2, 3, 3, 3, 3, 3, 13, 59, 149, 233, 267207899706661416446895399085763869] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p3,p3,p13,p59,p149,p233,p267207899706661416446895399085763869,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p463840287723948480420768289862982274834648178479273 : Nat.Prime 463840287723948480420768289862982274834648178479273 :=
  LargerPrimes.verifiedPrime 463840287723948480420768289862982274834648178479273 7 [2, 2, 2, 3, 3, 3, 3, 3, 3, 23, 3457985087701649672129542329150878771058091627] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p3,p23,p3457985087701649672129542329150878771058091627,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p471211668918301561515489208246219513333426679953187468148445645729 : Nat.Prime 471211668918301561515489208246219513333426679953187468148445645729 :=
  LargerPrimes.verifiedPrime 471211668918301561515489208246219513333426679953187468148445645729 21 [2, 2, 2, 2, 2, 3, 3, 11, 79, 2267, 1790539, 463840287723948480420768289862982274834648178479273] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p11,p79,p2267,p1790539,p463840287723948480420768289862982274834648178479273,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p48341 : Nat.Prime 48341 :=
  LargerPrimes.verifiedPrime 48341 3 [2, 2, 5, 2417] (by decide) (by decide)
    ⟨p2,p2,p5,p2417,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14153 : Nat.Prime 14153 :=
  LargerPrimes.verifiedPrime 14153 3 [2, 2, 2, 29, 61] (by decide) (by decide)
    ⟨p2,p2,p2,p29,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p947 : Nat.Prime 947 := by norm_num

private theorem p187507 : Nat.Prime 187507 :=
  LargerPrimes.verifiedPrime 187507 3 [2, 3, 3, 11, 947] (by decide) (by decide)
    ⟨p2,p3,p3,p11,p947,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p432120791096026381 : Nat.Prime 432120791096026381 :=
  LargerPrimes.verifiedPrime 432120791096026381 2 [2, 2, 3, 3, 5, 17, 127, 419, 14153, 187507] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p5,p17,p127,p419,p14153,p187507,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p24943 : Nat.Prime 24943 :=
  LargerPrimes.verifiedPrime 24943 5 [2, 3, 4157] (by decide) (by decide)
    ⟨p2,p3,p4157,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2549 : Nat.Prime 2549 := by norm_num

private theorem p3221 : Nat.Prime 3221 := by norm_num

private theorem p62770849 : Nat.Prime 62770849 :=
  LargerPrimes.verifiedPrime 62770849 13 [2, 2, 2, 2, 2, 3, 7, 29, 3221] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p7,p29,p3221,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1920034729213 : Nat.Prime 1920034729213 :=
  LargerPrimes.verifiedPrime 1920034729213 2 [2, 2, 3, 2549, 62770849] (by decide) (by decide)
    ⟨p2,p2,p3,p2549,p62770849,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1286423268572711 : Nat.Prime 1286423268572711 :=
  LargerPrimes.verifiedPrime 1286423268572711 11 [2, 5, 67, 1920034729213] (by decide) (by decide)
    ⟨p2,p5,p67,p1920034729213,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p64174511176018260947 : Nat.Prime 64174511176018260947 :=
  LargerPrimes.verifiedPrime 64174511176018260947 2 [2, 24943, 1286423268572711] (by decide) (by decide)
    ⟨p2,p24943,p1286423268572711,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1489 : Nat.Prime 1489 := by norm_num

private theorem p8719 : Nat.Prime 8719 := by norm_num

private theorem p887 : Nat.Prime 887 := by norm_num

private theorem p406247 : Nat.Prime 406247 :=
  LargerPrimes.verifiedPrime 406247 5 [2, 229, 887] (by decide) (by decide)
    ⟨p2,p229,p887,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p23827 : Nat.Prime 23827 :=
  LargerPrimes.verifiedPrime 23827 2 [2, 3, 11, 19, 19] (by decide) (by decide)
    ⟨p2,p3,p11,p19,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p72251 : Nat.Prime 72251 :=
  LargerPrimes.verifiedPrime 72251 7 [2, 5, 5, 5, 17, 17] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p17,p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p433507 : Nat.Prime 433507 :=
  LargerPrimes.verifiedPrime 433507 2 [2, 3, 72251] (by decide) (by decide)
    ⟨p2,p3,p72251,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14233598036243 : Nat.Prime 14233598036243 :=
  LargerPrimes.verifiedPrime 14233598036243 2 [2, 13, 53, 23827, 433507] (by decide) (by decide)
    ⟨p2,p13,p53,p23827,p433507,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 :=
  LargerPrimes.verifiedPrime 21034716362691221244732364781 3 [2, 2, 5, 23, 907, 8719, 406247, 14233598036243] (by decide) (by decide)
    ⟨p2,p2,p5,p23,p907,p8719,p406247,p14233598036243,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 :=
  LargerPrimes.verifiedPrime 130106157326452186912370564274107987 2 [2, 31, 67, 1489, 21034716362691221244732364781] (by decide) (by decide)
    ⟨p2,p31,p67,p1489,p21034716362691221244732364781,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 :=
  LargerPrimes.verifiedPrime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 3 [2, 2, 2, 2, 71, 79, 48341, 432120791096026381, 64174511176018260947, 130106157326452186912370564274107987] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p71,p79,p48341,p432120791096026381,p64174511176018260947,p130106157326452186912370564274107987,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p87931 : Nat.Prime 87931 :=
  LargerPrimes.verifiedPrime 87931 10 [2, 3, 3, 5, 977] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p977,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1934483 : Nat.Prime 1934483 :=
  LargerPrimes.verifiedPrime 1934483 2 [2, 11, 87931] (by decide) (by decide)
    ⟨p2,p11,p87931,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1303841543 : Nat.Prime 1303841543 :=
  LargerPrimes.verifiedPrime 1303841543 5 [2, 337, 1934483] (by decide) (by decide)
    ⟨p2,p337,p1934483,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p23833 : Nat.Prime 23833 :=
  LargerPrimes.verifiedPrime 23833 5 [2, 2, 2, 3, 3, 331] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11249177 : Nat.Prime 11249177 :=
  LargerPrimes.verifiedPrime 11249177 3 [2, 2, 2, 59, 23833] (by decide) (by decide)
    ⟨p2,p2,p2,p59,p23833,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p98213 : Nat.Prime 98213 :=
  LargerPrimes.verifiedPrime 98213 2 [2, 2, 43, 571] (by decide) (by decide)
    ⟨p2,p2,p43,p571,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14928377 : Nat.Prime 14928377 :=
  LargerPrimes.verifiedPrime 14928377 3 [2, 2, 2, 19, 98213] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p98213,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14983 : Nat.Prime 14983 :=
  LargerPrimes.verifiedPrime 14983 3 [2, 3, 11, 227] (by decide) (by decide)
    ⟨p2,p3,p11,p227,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p180970973 : Nat.Prime 180970973 :=
  LargerPrimes.verifiedPrime 180970973 2 [2, 2, 7, 13, 19, 137, 191] (by decide) (by decide)
    ⟨p2,p2,p7,p13,p19,p137,p191,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p176417 : Nat.Prime 176417 :=
  LargerPrimes.verifiedPrime 176417 3 [2, 2, 2, 2, 2, 37, 149] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p37,p149,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p48980415881 : Nat.Prime 48980415881 :=
  LargerPrimes.verifiedPrime 48980415881 7 [2, 2, 2, 5, 11, 631, 176417] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p11,p631,p176417,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p33202453557274884104344751 : Nat.Prime 33202453557274884104344751 :=
  LargerPrimes.verifiedPrime 33202453557274884104344751 17 [2, 5, 5, 5, 14983, 180970973, 48980415881] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p14983,p180970973,p48980415881,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2973952464167943375245794685394763 : Nat.Prime 2973952464167943375245794685394763 :=
  LargerPrimes.verifiedPrime 2973952464167943375245794685394763 2 [2, 3, 14928377, 33202453557274884104344751] (by decide) (by decide)
    ⟨p2,p3,p14928377,p33202453557274884104344751,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3967 : Nat.Prime 3967 := by norm_num

private theorem p3881 : Nat.Prime 3881 := by norm_num

private theorem p22851329 : Nat.Prime 22851329 :=
  LargerPrimes.verifiedPrime 22851329 3 [2, 2, 2, 2, 2, 2, 2, 2, 23, 3881] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p23,p3881,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2399 : Nat.Prime 2399 := by norm_num

private theorem p1493 : Nat.Prime 1493 := by norm_num

private theorem p47777 : Nat.Prime 47777 :=
  LargerPrimes.verifiedPrime 47777 3 [2, 2, 2, 2, 2, 1493] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p1493,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p51942142483141 : Nat.Prime 51942142483141 :=
  LargerPrimes.verifiedPrime 51942142483141 2 [2, 2, 3, 5, 7, 13, 83, 2399, 47777] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p7,p13,p83,p2399,p47777,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1177637 : Nat.Prime 1177637 :=
  LargerPrimes.verifiedPrime 1177637 2 [2, 2, 37, 73, 109] (by decide) (by decide)
    ⟨p2,p2,p37,p73,p109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p34156781 : Nat.Prime 34156781 :=
  LargerPrimes.verifiedPrime 34156781 3 [2, 2, 5, 7, 29, 47, 179] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p29,p47,p179,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8447100712364371 : Nat.Prime 8447100712364371 :=
  LargerPrimes.verifiedPrime 8447100712364371 2 [2, 3, 5, 7, 1177637, 34156781] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p1177637,p34156781,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p84471007123643711 : Nat.Prime 84471007123643711 :=
  LargerPrimes.verifiedPrime 84471007123643711 14 [2, 5, 8447100712364371] (by decide) (by decide)
    ⟨p2,p5,p8447100712364371,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p168942014247287423 : Nat.Prime 168942014247287423 :=
  LargerPrimes.verifiedPrime 168942014247287423 5 [2, 84471007123643711] (by decide) (by decide)
    ⟨p2,p84471007123643711,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9069145208822883441487 : Nat.Prime 9069145208822883441487 :=
  LargerPrimes.verifiedPrime 9069145208822883441487 5 [2, 3, 23, 389, 168942014247287423] (by decide) (by decide)
    ⟨p2,p3,p23,p389,p168942014247287423,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p66189877376416536910469571972801055096366238040551 : Nat.Prime 66189877376416536910469571972801055096366238040551 :=
  LargerPrimes.verifiedPrime 66189877376416536910469571972801055096366238040551 7 [2, 5, 5, 31, 3967, 22851329, 51942142483141, 9069145208822883441487] (by decide) (by decide)
    ⟨p2,p5,p5,p31,p3967,p22851329,p51942142483141,p9069145208822883441487,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 : Nat.Prime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 :=
  LargerPrimes.verifiedPrime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 2 [2, 2, 3, 3, 3583, 11249177, 2973952464167943375245794685394763, 66189877376416536910469571972801055096366238040551] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3583,p11249177,p2973952464167943375245794685394763,p66189877376416536910469571972801055096366238040551,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 : Nat.Prime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 :=
  LargerPrimes.verifiedPrime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 10 [2, 2, 2, 2, 2, 2, 3, 7, 13, 79, 1303841543, 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p13,p79,p1303841543,p285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 : Nat.Prime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 :=
  LargerPrimes.verifiedPrime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 11 [2, 2, 2, 2, 3, 5, 257, 317, 2687, 504337, 994769, 202029703, 286297736737, 1113491139767, 381364611866507317969, 201487636602438195784363, 604462909806215075725313, 471211668918301561515489208246219513333426679953187468148445645729, 15652605325219818652993083172107461429783643502979960839389487552451781198261880337, 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p5,p257,p317,p2687,p504337,p994769,p202029703,p286297736737,p1113491139767,p381364611866507317969,p201487636602438195784363,p604462909806215075725313,p471211668918301561515489208246219513333426679953187468148445645729,p15652605325219818652993083172107461429783643502979960839389487552451781198261880337,p514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p16981 : Nat.Prime 16981 :=
  LargerPrimes.verifiedPrime 16981 2 [2, 2, 3, 5, 283] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p283,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7403717 : Nat.Prime 7403717 :=
  LargerPrimes.verifiedPrime 7403717 2 [2, 2, 109, 16981] (by decide) (by decide)
    ⟨p2,p2,p109,p16981,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1658432609 : Nat.Prime 1658432609 :=
  LargerPrimes.verifiedPrime 1658432609 15 [2, 2, 2, 2, 2, 7, 7403717] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p7,p7403717,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1303 : Nat.Prime 1303 := by norm_num

private theorem p2357 : Nat.Prime 2357 := by norm_num

private theorem p6142343 : Nat.Prime 6142343 :=
  LargerPrimes.verifiedPrime 6142343 5 [2, 1303, 2357] (by decide) (by decide)
    ⟨p2,p1303,p2357,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p19687 : Nat.Prime 19687 :=
  LargerPrimes.verifiedPrime 19687 5 [2, 3, 17, 193] (by decide) (by decide)
    ⟨p2,p3,p17,p193,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p62248793 : Nat.Prime 62248793 :=
  LargerPrimes.verifiedPrime 62248793 3 [2, 2, 2, 61, 199, 641] (by decide) (by decide)
    ⟨p2,p2,p2,p61,p199,p641,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6977 : Nat.Prime 6977 := by norm_num

private theorem p7981661881 : Nat.Prime 7981661881 :=
  LargerPrimes.verifiedPrime 7981661881 11 [2, 2, 2, 3, 3, 5, 29, 29, 41, 643] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p29,p29,p41,p643,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1297 : Nat.Prime 1297 := by norm_num

private theorem p34687 : Nat.Prime 34687 :=
  LargerPrimes.verifiedPrime 34687 5 [2, 3, 3, 41, 47] (by decide) (by decide)
    ⟨p2,p3,p3,p41,p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p155752053019 : Nat.Prime 155752053019 :=
  LargerPrimes.verifiedPrime 155752053019 3 [2, 3, 577, 1297, 34687] (by decide) (by decide)
    ⟨p2,p3,p577,p1297,p34687,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p3947087 : Nat.Prime 3947087 :=
  LargerPrimes.verifiedPrime 3947087 5 [2, 11, 13, 37, 373] (by decide) (by decide)
    ⟨p2,p11,p13,p37,p373,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2741 : Nat.Prime 2741 := by norm_num

private theorem p82231 : Nat.Prime 82231 :=
  LargerPrimes.verifiedPrime 82231 7 [2, 3, 5, 2741] (by decide) (by decide)
    ⟨p2,p3,p5,p2741,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1301 : Nat.Prime 1301 := by norm_num

private theorem p1787 : Nat.Prime 1787 := by norm_num

private theorem p7000865569 : Nat.Prime 7000865569 :=
  LargerPrimes.verifiedPrime 7000865569 7 [2, 2, 2, 2, 2, 3, 3, 61, 223, 1787] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p61,p223,p1787,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18216252210539 : Nat.Prime 18216252210539 :=
  LargerPrimes.verifiedPrime 18216252210539 6 [2, 1301, 7000865569] (by decide) (by decide)
    ⟨p2,p1301,p7000865569,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p18289 : Nat.Prime 18289 :=
  LargerPrimes.verifiedPrime 18289 13 [2, 2, 2, 2, 3, 3, 127] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4871 : Nat.Prime 4871 := by norm_num

private theorem p4150093 : Nat.Prime 4150093 :=
  LargerPrimes.verifiedPrime 4150093 2 [2, 2, 3, 71, 4871] (by decide) (by decide)
    ⟨p2,p2,p3,p71,p4871,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p303604203509 : Nat.Prime 303604203509 :=
  LargerPrimes.verifiedPrime 303604203509 2 [2, 2, 18289, 4150093] (by decide) (by decide)
    ⟨p2,p2,p18289,p4150093,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p135841 : Nat.Prime 135841 :=
  LargerPrimes.verifiedPrime 135841 7 [2, 2, 2, 2, 2, 3, 5, 283] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p5,p283,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2445139 : Nat.Prime 2445139 :=
  LargerPrimes.verifiedPrime 2445139 3 [2, 3, 3, 135841] (by decide) (by decide)
    ⟨p2,p3,p3,p135841,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13109 : Nat.Prime 13109 :=
  LargerPrimes.verifiedPrime 13109 2 [2, 2, 29, 113] (by decide) (by decide)
    ⟨p2,p2,p29,p113,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4037573 : Nat.Prime 4037573 :=
  LargerPrimes.verifiedPrime 4037573 2 [2, 2, 7, 11, 13109] (by decide) (by decide)
    ⟨p2,p2,p7,p11,p13109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p53204563686868873577 : Nat.Prime 53204563686868873577 :=
  LargerPrimes.verifiedPrime 53204563686868873577 3 [2, 2, 2, 11, 47, 1303, 2445139, 4037573] (by decide) (by decide)
    ⟨p2,p2,p2,p11,p47,p1303,p2445139,p4037573,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3793 : Nat.Prime 3793 := by norm_num

private theorem p162251 : Nat.Prime 162251 :=
  LargerPrimes.verifiedPrime 162251 2 [2, 5, 5, 5, 11, 59] (by decide) (by decide)
    ⟨p2,p5,p5,p5,p11,p59,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1148753 : Nat.Prime 1148753 :=
  LargerPrimes.verifiedPrime 1148753 3 [2, 2, 2, 2, 11, 61, 107] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p11,p61,p107,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p316241 : Nat.Prime 316241 :=
  LargerPrimes.verifiedPrime 316241 3 [2, 2, 2, 2, 5, 59, 67] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p59,p67,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p302326397 : Nat.Prime 302326397 :=
  LargerPrimes.verifiedPrime 302326397 2 [2, 2, 239, 316241] (by decide) (by decide)
    ⟨p2,p2,p239,p316241,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p437768622857 : Nat.Prime 437768622857 :=
  LargerPrimes.verifiedPrime 437768622857 3 [2, 2, 2, 181, 302326397] (by decide) (by decide)
    ⟨p2,p2,p2,p181,p302326397,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p26214220912037007616369852597 : Nat.Prime 26214220912037007616369852597 :=
  LargerPrimes.verifiedPrime 26214220912037007616369852597 5 [2, 2, 3, 41, 653, 162251, 1148753, 437768622857] (by decide) (by decide)
    ⟨p2,p2,p3,p41,p653,p162251,p1148753,p437768622857,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2659 : Nat.Prime 2659 := by norm_num

private theorem p1319 : Nat.Prime 1319 := by norm_num

private theorem p11142913 : Nat.Prime 11142913 :=
  LargerPrimes.verifiedPrime 11142913 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 1319] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p11,p1319,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5571457 : Nat.Prime 5571457 :=
  LargerPrimes.verifiedPrime 5571457 5 [2, 2, 2, 2, 2, 2, 2, 3, 11, 1319] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p11,p1319,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p33563 : Nat.Prime 33563 :=
  LargerPrimes.verifiedPrime 33563 2 [2, 97, 173] (by decide) (by decide)
    ⟨p2,p97,p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2797 : Nat.Prime 2797 := by norm_num

private theorem p24593 : Nat.Prime 24593 :=
  LargerPrimes.verifiedPrime 24593 3 [2, 2, 2, 2, 29, 53] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p29,p53,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p102725010187 : Nat.Prime 102725010187 :=
  LargerPrimes.verifiedPrime 102725010187 3 [2, 3, 17, 31, 1321, 24593] (by decide) (by decide)
    ⟨p2,p3,p17,p31,p1321,p24593,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20753 : Nat.Prime 20753 :=
  LargerPrimes.verifiedPrime 20753 3 [2, 2, 2, 2, 1297] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p1297,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p41507 : Nat.Prime 41507 :=
  LargerPrimes.verifiedPrime 41507 2 [2, 20753] (by decide) (by decide)
    ⟨p2,p20753,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1051 : Nat.Prime 1051 := by norm_num

private theorem p2801 : Nat.Prime 2801 := by norm_num

private theorem p33613 : Nat.Prime 33613 :=
  LargerPrimes.verifiedPrime 33613 5 [2, 2, 3, 2801] (by decide) (by decide)
    ⟨p2,p2,p3,p2801,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p93405283373 : Nat.Prime 93405283373 :=
  LargerPrimes.verifiedPrime 93405283373 3 [2, 2, 661, 1051, 33613] (by decide) (by decide)
    ⟨p2,p2,p661,p1051,p33613,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p708163 : Nat.Prime 708163 :=
  LargerPrimes.verifiedPrime 708163 2 [2, 3, 7, 13, 1297] (by decide) (by decide)
    ⟨p2,p3,p7,p13,p1297,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5711 : Nat.Prime 5711 := by norm_num

private theorem p13762841 : Nat.Prime 13762841 :=
  LargerPrimes.verifiedPrime 13762841 12 [2, 2, 2, 5, 7, 13, 19, 199] (by decide) (by decide)
    ⟨p2,p2,p2,p5,p7,p13,p19,p199,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p67878331813 : Nat.Prime 67878331813 :=
  LargerPrimes.verifiedPrime 67878331813 5 [2, 2, 3, 3, 137, 13762841] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p137,p13762841,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2927 : Nat.Prime 2927 := by norm_num

private theorem p1849934249 : Nat.Prime 1849934249 :=
  LargerPrimes.verifiedPrime 1849934249 3 [2, 2, 2, 199, 397, 2927] (by decide) (by decide)
    ⟨p2,p2,p2,p199,p397,p2927,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p48989 : Nat.Prime 48989 :=
  LargerPrimes.verifiedPrime 48989 2 [2, 2, 37, 331] (by decide) (by decide)
    ⟨p2,p2,p37,p331,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p509071 : Nat.Prime 509071 :=
  LargerPrimes.verifiedPrime 509071 6 [2, 3, 5, 71, 239] (by decide) (by decide)
    ⟨p2,p3,p5,p71,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p981444652784527 : Nat.Prime 981444652784527 :=
  LargerPrimes.verifiedPrime 981444652784527 5 [2, 3, 7, 937, 48989, 509071] (by decide) (by decide)
    ⟨p2,p3,p7,p937,p48989,p509071,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 :=
  LargerPrimes.verifiedPrime 128272710617725286334033004951 3 [2, 3, 3, 5, 5, 157, 1849934249, 981444652784527] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p5,p157,p1849934249,p981444652784527,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 :=
  LargerPrimes.verifiedPrime 109857033950628973150800380121227622775122904993 5 [2, 2, 2, 2, 2, 3, 167, 787, 67878331813, 128272710617725286334033004951] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p167,p787,p67878331813,p128272710617725286334033004951,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5114319759089 : Nat.Prime 5114319759089 :=
  LargerPrimes.verifiedPrime 5114319759089 3 [2, 2, 2, 2, 23, 43, 131, 337, 7321] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p23,p43,p131,p337,p7321,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5417 : Nat.Prime 5417 := by norm_num

private theorem p67943 : Nat.Prime 67943 :=
  LargerPrimes.verifiedPrime 67943 5 [2, 7, 23, 211] (by decide) (by decide)
    ⟨p2,p7,p23,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3495803237 : Nat.Prime 3495803237 :=
  LargerPrimes.verifiedPrime 3495803237 3 [2, 2, 19, 677, 67943] (by decide) (by decide)
    ⟨p2,p2,p19,p677,p67943,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2617 : Nat.Prime 2617 := by norm_num

private theorem p1951402384429 : Nat.Prime 1951402384429 :=
  LargerPrimes.verifiedPrime 1951402384429 14 [2, 2, 3, 7, 41, 317, 683, 2617] (by decide) (by decide)
    ⟨p2,p2,p3,p7,p41,p317,p683,p2617,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1373 : Nat.Prime 1373 := by norm_num

private theorem p2347 : Nat.Prime 2347 := by norm_num

private theorem p150209 : Nat.Prime 150209 :=
  LargerPrimes.verifiedPrime 150209 3 [2, 2, 2, 2, 2, 2, 2347] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2347,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p810098767097 : Nat.Prime 810098767097 :=
  LargerPrimes.verifiedPrime 810098767097 3 [2, 2, 2, 491, 1373, 150209] (by decide) (by decide)
    ⟨p2,p2,p2,p491,p1373,p150209,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14891 : Nat.Prime 14891 :=
  LargerPrimes.verifiedPrime 14891 2 [2, 5, 1489] (by decide) (by decide)
    ⟨p2,p5,p1489,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14147533469161 : Nat.Prime 14147533469161 :=
  LargerPrimes.verifiedPrime 14147533469161 37 [2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 1381, 14891] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p5,p7,p7,p13,p1381,p14891,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7073766734581 : Nat.Prime 7073766734581 :=
  LargerPrimes.verifiedPrime 7073766734581 10 [2, 2, 3, 3, 3, 5, 7, 7, 13, 1381, 14891] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p5,p7,p7,p13,p1381,p14891,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p204583 : Nat.Prime 204583 :=
  LargerPrimes.verifiedPrime 204583 11 [2, 3, 7, 4871] (by decide) (by decide)
    ⟨p2,p3,p7,p4871,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p39279937 : Nat.Prime 39279937 :=
  LargerPrimes.verifiedPrime 39279937 10 [2, 2, 2, 2, 2, 2, 3, 204583] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p204583,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2389 : Nat.Prime 2389 := by norm_num

private theorem p701 : Nat.Prime 701 := by norm_num

private theorem p1649929681 : Nat.Prime 1649929681 :=
  LargerPrimes.verifiedPrime 1649929681 41 [2, 2, 2, 2, 3, 3, 5, 7, 467, 701] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p467,p701,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p824964841 : Nat.Prime 824964841 :=
  LargerPrimes.verifiedPrime 824964841 11 [2, 2, 2, 3, 3, 5, 7, 467, 701] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p5,p7,p467,p701,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2819 : Nat.Prime 2819 := by norm_num

private theorem p1059697 : Nat.Prime 1059697 :=
  LargerPrimes.verifiedPrime 1059697 5 [2, 2, 2, 2, 3, 3, 3, 11, 223] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p3,p11,p223,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1873 : Nat.Prime 1873 := by norm_num

private theorem p3356417 : Nat.Prime 3356417 :=
  LargerPrimes.verifiedPrime 3356417 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 1873] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p7,p1873,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1691634169 : Nat.Prime 1691634169 :=
  LargerPrimes.verifiedPrime 1691634169 43 [2, 2, 2, 3, 3, 7, 3356417] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p7,p3356417,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6797785819404701788129 : Nat.Prime 6797785819404701788129 :=
  LargerPrimes.verifiedPrime 6797785819404701788129 13 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 11, 19, 1059697, 1691634169] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p7,p11,p19,p1059697,p1691634169,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p121331538019146127595011121161387 : Nat.Prime 121331538019146127595011121161387 :=
  LargerPrimes.verifiedPrime 121331538019146127595011121161387 11 [2, 3, 3, 61, 83, 139, 1409, 6797785819404701788129] (by decide) (by decide)
    ⟨p2,p3,p3,p61,p83,p139,p1409,p6797785819404701788129,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7417 : Nat.Prime 7417 := by norm_num

private theorem p113453 : Nat.Prime 113453 :=
  LargerPrimes.verifiedPrime 113453 2 [2, 2, 113, 251] (by decide) (by decide)
    ⟨p2,p2,p113,p251,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p268063 : Nat.Prime 268063 :=
  LargerPrimes.verifiedPrime 268063 3 [2, 3, 43, 1039] (by decide) (by decide)
    ⟨p2,p3,p43,p1039,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p16189 : Nat.Prime 16189 :=
  LargerPrimes.verifiedPrime 16189 2 [2, 2, 3, 19, 71] (by decide) (by decide)
    ⟨p2,p2,p3,p19,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9907669 : Nat.Prime 9907669 :=
  LargerPrimes.verifiedPrime 9907669 2 [2, 2, 3, 3, 17, 16189] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p17,p16189,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p24208207904857567357344597199 : Nat.Prime 24208207904857567357344597199 :=
  LargerPrimes.verifiedPrime 24208207904857567357344597199 3 [2, 3, 23, 53, 1481, 7417, 113453, 268063, 9907669] (by decide) (by decide)
    ⟨p2,p3,p23,p53,p1481,p7417,p113453,p268063,p9907669,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p112804057 : Nat.Prime 112804057 :=
  LargerPrimes.verifiedPrime 112804057 13 [2, 2, 2, 3, 3, 3, 367, 1423] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p3,p3,p367,p1423,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2971 : Nat.Prime 2971 := by norm_num

private theorem p124783 : Nat.Prime 124783 :=
  LargerPrimes.verifiedPrime 124783 3 [2, 3, 7, 2971] (by decide) (by decide)
    ⟨p2,p3,p7,p2971,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p499133 : Nat.Prime 499133 :=
  LargerPrimes.verifiedPrime 499133 2 [2, 2, 124783] (by decide) (by decide)
    ⟨p2,p2,p124783,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2029 : Nat.Prime 2029 := by norm_num

private theorem p7243 : Nat.Prime 7243 := by norm_num

private theorem p93427 : Nat.Prime 93427 :=
  LargerPrimes.verifiedPrime 93427 2 [2, 3, 23, 677] (by decide) (by decide)
    ⟨p2,p3,p23,p677,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p51817 : Nat.Prime 51817 :=
  LargerPrimes.verifiedPrime 51817 10 [2, 2, 2, 3, 17, 127] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p17,p127,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p207269 : Nat.Prime 207269 :=
  LargerPrimes.verifiedPrime 207269 2 [2, 2, 51817] (by decide) (by decide)
    ⟨p2,p2,p51817,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8705299 : Nat.Prime 8705299 :=
  LargerPrimes.verifiedPrime 8705299 7 [2, 3, 7, 207269] (by decide) (by decide)
    ⟨p2,p3,p7,p207269,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p477685305307595397511 : Nat.Prime 477685305307595397511 :=
  LargerPrimes.verifiedPrime 477685305307595397511 3 [2, 3, 3, 5, 17, 53, 7243, 93427, 8705299] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p17,p53,p7243,p93427,p8705299,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p73464178473865711374011713 : Nat.Prime 73464178473865711374011713 :=
  LargerPrimes.verifiedPrime 73464178473865711374011713 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 89, 477685305307595397511] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p89,p477685305307595397511,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p16741 : Nat.Prime 16741 :=
  LargerPrimes.verifiedPrime 16741 6 [2, 2, 3, 3, 3, 5, 31] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p3,p5,p31,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1963384481 : Nat.Prime 1963384481 :=
  LargerPrimes.verifiedPrime 1963384481 3 [2, 2, 2, 2, 2, 5, 733, 16741] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p5,p733,p16741,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1548733385688649 : Nat.Prime 1548733385688649 :=
  LargerPrimes.verifiedPrime 1548733385688649 17 [2, 2, 2, 3, 23, 1429, 1963384481] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p23,p1429,p1963384481,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6925153 : Nat.Prime 6925153 :=
  LargerPrimes.verifiedPrime 6925153 5 [2, 2, 2, 2, 2, 3, 13, 31, 179] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p3,p13,p31,p179,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p6911 : Nat.Prime 6911 := by norm_num

private theorem p41467 : Nat.Prime 41467 :=
  LargerPrimes.verifiedPrime 41467 14 [2, 3, 6911] (by decide) (by decide)
    ⟨p2,p3,p6911,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p37734971 : Nat.Prime 37734971 :=
  LargerPrimes.verifiedPrime 37734971 6 [2, 5, 7, 13, 41467] (by decide) (by decide)
    ⟨p2,p5,p7,p13,p41467,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p75469943 : Nat.Prime 75469943 :=
  LargerPrimes.verifiedPrime 75469943 5 [2, 37734971] (by decide) (by decide)
    ⟨p2,p37734971,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21523 : Nat.Prime 21523 :=
  LargerPrimes.verifiedPrime 21523 2 [2, 3, 17, 211] (by decide) (by decide)
    ⟨p2,p3,p17,p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3798594271 : Nat.Prime 3798594271 :=
  LargerPrimes.verifiedPrime 3798594271 15 [2, 3, 3, 5, 37, 53, 21523] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p37,p53,p21523,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2841348514709 : Nat.Prime 2841348514709 :=
  LargerPrimes.verifiedPrime 2841348514709 3 [2, 2, 11, 17, 3798594271] (by decide) (by decide)
    ⟨p2,p2,p11,p17,p3798594271,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p5682697029419 : Nat.Prime 5682697029419 :=
  LargerPrimes.verifiedPrime 5682697029419 2 [2, 2841348514709] (by decide) (by decide)
    ⟨p2,p2841348514709,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11365394058839 : Nat.Prime 11365394058839 :=
  LargerPrimes.verifiedPrime 11365394058839 7 [2, 5682697029419] (by decide) (by decide)
    ⟨p2,p5682697029419,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p22730788117679 : Nat.Prime 22730788117679 :=
  LargerPrimes.verifiedPrime 22730788117679 11 [2, 11365394058839] (by decide) (by decide)
    ⟨p2,p11365394058839,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13185266005644389591774743 : Nat.Prime 13185266005644389591774743 :=
  LargerPrimes.verifiedPrime 13185266005644389591774743 3 [2, 3, 3, 7, 61, 75469943, 22730788117679] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p61,p75469943,p22730788117679,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8785395480624879362557878359873 : Nat.Prime 8785395480624879362557878359873 :=
  LargerPrimes.verifiedPrime 8785395480624879362557878359873 3 [2, 2, 2, 2, 2, 2, 29, 359, 13185266005644389591774743] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p29,p359,p13185266005644389591774743,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p158357 : Nat.Prime 158357 :=
  LargerPrimes.verifiedPrime 158357 2 [2, 2, 11, 59, 61] (by decide) (by decide)
    ⟨p2,p2,p11,p59,p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3299 : Nat.Prime 3299 := by norm_num

private theorem p26393 : Nat.Prime 26393 :=
  LargerPrimes.verifiedPrime 26393 3 [2, 2, 2, 3299] (by decide) (by decide)
    ⟨p2,p2,p2,p3299,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p1447 : Nat.Prime 1447 := by norm_num

private theorem p5939 : Nat.Prime 5939 := by norm_num

private theorem p3089 : Nat.Prime 3089 := by norm_num

private theorem p233843479 : Nat.Prime 233843479 :=
  LargerPrimes.verifiedPrime 233843479 6 [2, 3, 11, 31, 37, 3089] (by decide) (by decide)
    ⟨p2,p3,p11,p31,p37,p3089,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p65010825596791 : Nat.Prime 65010825596791 :=
  LargerPrimes.verifiedPrime 65010825596791 7 [2, 3, 3, 5, 3089, 233843479] (by decide) (by decide)
    ⟨p2,p3,p3,p5,p3089,p233843479,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1238047460871066723939449 : Nat.Prime 1238047460871066723939449 :=
  LargerPrimes.verifiedPrime 1238047460871066723939449 3 [2, 2, 2, 277, 1447, 5939, 65010825596791] (by decide) (by decide)
    ⟨p2,p2,p2,p277,p1447,p5939,p65010825596791,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p4637 : Nat.Prime 4637 := by norm_num

private theorem p415061 : Nat.Prime 415061 :=
  LargerPrimes.verifiedPrime 415061 2 [2, 2, 5, 20753] (by decide) (by decide)
    ⟨p2,p2,p5,p20753,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p54788053 : Nat.Prime 54788053 :=
  LargerPrimes.verifiedPrime 54788053 5 [2, 2, 3, 11, 415061] (by decide) (by decide)
    ⟨p2,p2,p3,p11,p415061,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p328728319 : Nat.Prime 328728319 :=
  LargerPrimes.verifiedPrime 328728319 3 [2, 3, 54788053] (by decide) (by decide)
    ⟨p2,p3,p54788053,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p7889479657 : Nat.Prime 7889479657 :=
  LargerPrimes.verifiedPrime 7889479657 5 [2, 2, 2, 3, 328728319] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p328728319,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p20481089189573 : Nat.Prime 20481089189573 :=
  LargerPrimes.verifiedPrime 20481089189573 2 [2, 2, 11, 59, 7889479657] (by decide) (by decide)
    ⟨p2,p2,p11,p59,p7889479657,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p120047 : Nat.Prime 120047 :=
  LargerPrimes.verifiedPrime 120047 5 [2, 193, 311] (by decide) (by decide)
    ⟨p2,p193,p311,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1869149729 : Nat.Prime 1869149729 :=
  LargerPrimes.verifiedPrime 1869149729 3 [2, 2, 2, 2, 2, 17, 53, 241, 269] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p17,p53,p241,p269,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2692629810207157 : Nat.Prime 2692629810207157 :=
  LargerPrimes.verifiedPrime 2692629810207157 2 [2, 2, 3, 120047, 1869149729] (by decide) (by decide)
    ⟨p2,p2,p3,p120047,p1869149729,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 :=
  LargerPrimes.verifiedPrime 314001128134468111824455232504871308929 3 [2, 2, 2, 2, 2, 2, 2, 53, 181, 4637, 20481089189573, 2692629810207157] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p53,p181,p4637,p20481089189573,p2692629810207157,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1453 : Nat.Prime 1453 := by norm_num

private theorem p52447489 : Nat.Prime 52447489 :=
  LargerPrimes.verifiedPrime 52447489 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 1453] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p47,p1453,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1697 : Nat.Prime 1697 := by norm_num

private theorem p139790041 : Nat.Prime 139790041 :=
  LargerPrimes.verifiedPrime 139790041 7 [2, 2, 2, 3, 5, 13, 13, 61, 113] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p13,p13,p61,p113,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p9769 : Nat.Prime 9769 := by norm_num

private theorem p224221 : Nat.Prime 224221 :=
  LargerPrimes.verifiedPrime 224221 11 [2, 2, 3, 5, 37, 101] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p37,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p13960109 : Nat.Prime 13960109 :=
  LargerPrimes.verifiedPrime 13960109 2 [2, 2, 59, 149, 397] (by decide) (by decide)
    ⟨p2,p2,p59,p149,p397,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p75123590402137 : Nat.Prime 75123590402137 :=
  LargerPrimes.verifiedPrime 75123590402137 5 [2, 2, 2, 3, 224221, 13960109] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p224221,p13960109,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8806588255661716237 : Nat.Prime 8806588255661716237 :=
  LargerPrimes.verifiedPrime 8806588255661716237 5 [2, 2, 3, 9769, 75123590402137] (by decide) (by decide)
    ⟨p2,p2,p3,p9769,p75123590402137,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p3538966647017366178930789720372963502043 : Nat.Prime 3538966647017366178930789720372963502043 :=
  LargerPrimes.verifiedPrime 3538966647017366178930789720372963502043 5 [2, 7, 239, 347, 1459, 1697, 139790041, 8806588255661716237] (by decide) (by decide)
    ⟨p2,p7,p239,p347,p1459,p1697,p139790041,p8806588255661716237,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p967129 : Nat.Prime 967129 :=
  LargerPrimes.verifiedPrime 967129 19 [2, 2, 2, 3, 59, 683] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p59,p683,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11605549 : Nat.Prime 11605549 :=
  LargerPrimes.verifiedPrime 11605549 11 [2, 2, 3, 967129] (by decide) (by decide)
    ⟨p2,p2,p3,p967129,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1471 : Nat.Prime 1471 := by norm_num

private theorem p143141 : Nat.Prime 143141 :=
  LargerPrimes.verifiedPrime 143141 2 [2, 2, 5, 17, 421] (by decide) (by decide)
    ⟨p2,p2,p5,p17,p421,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14747 : Nat.Prime 14747 :=
  LargerPrimes.verifiedPrime 14747 2 [2, 73, 101] (by decide) (by decide)
    ⟨p2,p73,p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p118241447 : Nat.Prime 118241447 :=
  LargerPrimes.verifiedPrime 118241447 5 [2, 19, 211, 14747] (by decide) (by decide)
    ⟨p2,p19,p211,p14747,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p87238974742151728369 : Nat.Prime 87238974742151728369 :=
  LargerPrimes.verifiedPrime 87238974742151728369 7 [2, 2, 2, 2, 3, 73, 1471, 143141, 118241447] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p73,p1471,p143141,p118241447,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p31994243 : Nat.Prime 31994243 :=
  LargerPrimes.verifiedPrime 31994243 5 [2, 7, 23, 67, 1483] (by decide) (by decide)
    ⟨p2,p7,p23,p67,p1483,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p8713 : Nat.Prime 8713 := by norm_num

private theorem p296243 : Nat.Prime 296243 :=
  LargerPrimes.verifiedPrime 296243 2 [2, 17, 8713] (by decide) (by decide)
    ⟨p2,p17,p8713,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p260683037 : Nat.Prime 260683037 :=
  LargerPrimes.verifiedPrime 260683037 3 [2, 2, 239, 367, 743] (by decide) (by decide)
    ⟨p2,p2,p239,p367,p743,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p21149 : Nat.Prime 21149 :=
  LargerPrimes.verifiedPrime 21149 3 [2, 2, 17, 311] (by decide) (by decide)
    ⟨p2,p2,p17,p311,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p12344417513 : Nat.Prime 12344417513 :=
  LargerPrimes.verifiedPrime 12344417513 5 [2, 2, 2, 7, 7, 1489, 21149] (by decide) (by decide)
    ⟨p2,p2,p2,p7,p7,p1489,p21149,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p14084963 : Nat.Prime 14084963 :=
  LargerPrimes.verifiedPrime 14084963 5 [2, 53, 89, 1493] (by decide) (by decide)
    ⟨p2,p53,p89,p1493,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p391249 : Nat.Prime 391249 :=
  LargerPrimes.verifiedPrime 391249 7 [2, 2, 2, 2, 3, 3, 11, 13, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p3,p3,p11,p13,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p44971 : Nat.Prime 44971 :=
  LargerPrimes.verifiedPrime 44971 3 [2, 3, 5, 1499] (by decide) (by decide)
    ⟨p2,p3,p5,p1499,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p11243 : Nat.Prime 11243 :=
  LargerPrimes.verifiedPrime 11243 5 [2, 7, 11, 73] (by decide) (by decide)
    ⟨p2,p7,p11,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2143571 : Nat.Prime 2143571 :=
  LargerPrimes.verifiedPrime 2143571 6 [2, 5, 11, 13, 1499] (by decide) (by decide)
    ⟨p2,p5,p11,p13,p1499,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem p2447 : Nat.Prime 2447 := by norm_num


private theorem oddCase1201 {P : Finset ℕ} (h : OddRules 1201 P) : False := by
  have z0 : 2983620281∈P := h.initial 2983620281 p2983620281 (by decide) (by decide +kernel)
  have z1 : 29∈P := h.next 29 p29 (by decide) 2983620281 z0 (by decide +kernel)
  have z2 : 37∈P := h.next 37 p37 (by decide) 2983620281 z0 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 37 z2 (by decide +kernel)
  let S : Finset ℕ := {2983620281,29,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1208 {P : Finset ℕ} (h : OddRules 1208 P) : False := by
  have z0 : 53058511043237064262021661839681∈P := h.initial 53058511043237064262021661839681 p53058511043237064262021661839681 (by decide) (by decide +kernel)
  have z1 : 609912029∈P := h.next 609912029 p609912029 (by decide) 53058511043237064262021661839681 z0 (by decide +kernel)
  have z2 : 13∈P := h.next 13 p13 (by decide) 609912029 z1 (by decide +kernel)
  let S : Finset ℕ := {53058511043237064262021661839681,609912029,13}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1213 {P : Finset ℕ} (h : OddRules 1213 P) : False := by
  have z0 : 1809697712203883∈P := h.initial 1809697712203883 p1809697712203883 (by decide) (by decide +kernel)
  have z1 : 4718505137∈P := h.next 4718505137 p4718505137 (by decide) 1809697712203883 z0 (by decide +kernel)
  have z2 : 786417523∈P := h.next 786417523 p786417523 (by decide) 4718505137 z1 (by decide +kernel)
  let S : Finset ℕ := {1809697712203883,4718505137,786417523}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 547 p547 (by decide) S sub (by decide +kernel)

private theorem oddCase1214 {P : Finset ℕ} (h : OddRules 1214 P) : False := by
  have z0 : 7889023609∈P := h.initial 7889023609 p7889023609 (by decide) (by decide +kernel)
  let S : Finset ℕ := {7889023609}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1217 {P : Finset ℕ} (h : OddRules 1217 P) : False := by
  have z0 : 41556581584859030984269154611961743619460332939∈P := h.initial 41556581584859030984269154611961743619460332939 p41556581584859030984269154611961743619460332939 (by decide) (by decide +kernel)
  have z1 : 24109∈P := h.next 24109 p24109 (by decide) 41556581584859030984269154611961743619460332939 z0 (by decide +kernel)
  let S : Finset ℕ := {41556581584859030984269154611961743619460332939,24109}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1226 {P : Finset ℕ} (h : OddRules 1226 P) : False := by
  have z0 : 17458241∈P := h.initial 17458241 p17458241 (by decide) (by decide +kernel)
  have z1 : 73∈P := h.next 73 p73 (by decide) 17458241 z0 (by decide +kernel)
  have z2 : 37∈P := h.next 37 p37 (by decide) 73 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 37 z2 (by decide +kernel)
  let S : Finset ℕ := {17458241,73,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1228 {P : Finset ℕ} (h : OddRules 1228 P) : False := by
  have z0 : 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321∈P := h.initial 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 p271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 (by decide) (by decide +kernel)
  have z1 : 371851∈P := h.next 371851 p371851 (by decide) 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 z0 (by decide +kernel)
  have z2 : 7151∈P := h.next 7151 p7151 (by decide) 371851 z1 (by decide +kernel)
  have z3 : 149∈P := h.next 149 p149 (by decide) 7151 z2 (by decide +kernel)
  let S : Finset ℕ := {271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321,371851,7151,149}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1229 {P : Finset ℕ} (h : OddRules 1229 P) : False := by
  have z0 : 2459∈P := h.initial 2459 p2459 (by decide) (by decide +kernel)
  have z1 : 14921458432448378147396639454902301142300229903851∈P := h.initial 14921458432448378147396639454902301142300229903851 p14921458432448378147396639454902301142300229903851 (by decide) (by decide +kernel)
  have z2 : 26459∈P := h.next 26459 p26459 (by decide) 14921458432448378147396639454902301142300229903851 z1 (by decide +kernel)
  let S : Finset ℕ := {2459,14921458432448378147396639454902301142300229903851,26459}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1231 {P : Finset ℕ} (h : OddRules 1231 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 5680156935617∈P := h.initial 5680156935617 p5680156935617 (by decide) (by decide +kernel)
  have z4 : 11∈P := h.next 11 p11 (by decide) 5680156935617 z3 (by decide +kernel)
  have z5 : 1409∈P := h.next 1409 p1409 (by decide) 5680156935617 z3 (by decide +kernel)
  have z6 : 47∈P := h.next 47 p47 (by decide) 1409 z5 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,5680156935617,11,1409,47}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.singleton_subset_iff.mpr z6)))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase1244 {P : Finset ℕ} (h : OddRules 1244 P) : False := by
  have z0 : 17∈P := h.initial 17 p17 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 8778793553∈P := h.initial 8778793553 p8778793553 (by decide) (by decide +kernel)
  have z5 : 6917∈P := h.next 6917 p6917 (by decide) 8778793553 z4 (by decide +kernel)
  let S : Finset ℕ := {17,547,137,23,8778793553,6917}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase1252 {P : Finset ℕ} (h : OddRules 1252 P) : False := by
  have z0 : 5009∈P := h.initial 5009 p5009 (by decide) (by decide +kernel)
  have z1 : 167∈P := h.next 167 p167 (by decide) 5009 z0 (by decide +kernel)
  have z2 : 57363423644587057∈P := h.initial 57363423644587057 p57363423644587057 (by decide) (by decide +kernel)
  have z3 : 28681711822293529∈P := h.next 28681711822293529 p28681711822293529 (by decide) 57363423644587057 z2 (by decide +kernel)
  let S : Finset ℕ := {5009,167,57363423644587057,28681711822293529}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1256 {P : Finset ℕ} (h : OddRules 1256 P) : False := by
  have z0 : 2024020769633129857∈P := h.initial 2024020769633129857 p2024020769633129857 (by decide) (by decide +kernel)
  have z1 : 6059942424051287∈P := h.next 6059942424051287 p6059942424051287 (by decide) 2024020769633129857 z0 (by decide +kernel)
  have z2 : 1988170086631∈P := h.next 1988170086631 p1988170086631 (by decide) 6059942424051287 z1 (by decide +kernel)
  let S : Finset ℕ := {2024020769633129857,6059942424051287,1988170086631}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 257 p257 (by decide) S sub (by decide +kernel)

private theorem oddCase1264 {P : Finset ℕ} (h : OddRules 1264 P) : False := by
  have z0 : 65537∈P := h.initial 65537 p65537 (by decide) (by decide +kernel)
  have z1 : 331∈P := h.next 331 p331 (by decide) 65537 z0 (by decide +kernel)
  have z2 : 83∈P := h.next 83 p83 (by decide) 331 z1 (by decide +kernel)
  have z3 : 329206353952848706811958574981534811137∈P := h.initial 329206353952848706811958574981534811137 p329206353952848706811958574981534811137 (by decide) (by decide +kernel)
  have z4 : 13∈P := h.next 13 p13 (by decide) 329206353952848706811958574981534811137 z3 (by decide +kernel)
  let S : Finset ℕ := {65537,331,83,329206353952848706811958574981534811137,13}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1268 {P : Finset ℕ} (h : OddRules 1268 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521∈P := h.initial 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 p298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 (by decide) (by decide +kernel)
  have z3 : 1658432609∈P := h.next 1658432609 p1658432609 (by decide) 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 z2 (by decide +kernel)
  have z4 : 6142343∈P := h.next 6142343 p6142343 (by decide) 1658432609 z3 (by decide +kernel)
  have z5 : 19687∈P := h.next 19687 p19687 (by decide) 6142343 z4 (by decide +kernel)
  let S : Finset ℕ := {547,137,298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521,1658432609,6142343,19687}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase1282 {P : Finset ℕ} (h : OddRules 1282 P) : False := by
  have z0 : 62248793∈P := h.initial 62248793 p62248793 (by decide) (by decide +kernel)
  have z1 : 6977∈P := h.next 6977 p6977 (by decide) 62248793 z0 (by decide +kernel)
  have z2 : 1163∈P := h.next 1163 p1163 (by decide) 6977 z1 (by decide +kernel)
  have z3 : 97∈P := h.next 97 p97 (by decide) 1163 z2 (by decide +kernel)
  let S : Finset ℕ := {62248793,6977,1163,97}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1286 {P : Finset ℕ} (h : OddRules 1286 P) : False := by
  have z0 : 7981661881∈P := h.initial 7981661881 p7981661881 (by decide) (by decide +kernel)
  have z1 : 73∈P := h.next 73 p73 (by decide) 7981661881 z0 (by decide +kernel)
  have z2 : 37∈P := h.next 37 p37 (by decide) 73 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 37 z2 (by decide +kernel)
  let S : Finset ℕ := {7981661881,73,37,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1297 {P : Finset ℕ} (h : OddRules 1297 P) : False := by
  have z0 : 155752053019∈P := h.initial 155752053019 p155752053019 (by decide) (by decide +kernel)
  have z1 : 3947087∈P := h.next 3947087 p3947087 (by decide) 155752053019 z0 (by decide +kernel)
  have z2 : 82231∈P := h.next 82231 p82231 (by decide) 3947087 z1 (by decide +kernel)
  have z3 : 19∈P := h.next 19 p19 (by decide) 82231 z2 (by decide +kernel)
  let S : Finset ℕ := {155752053019,3947087,82231,19}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1301 {P : Finset ℕ} (h : OddRules 1301 P) : False := by
  have z0 : 18216252210539∈P := h.initial 18216252210539 p18216252210539 (by decide) (by decide +kernel)
  have z1 : 303604203509∈P := h.next 303604203509 p303604203509 (by decide) 18216252210539 z0 (by decide +kernel)
  let S : Finset ℕ := {18216252210539,303604203509}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1303 {P : Finset ℕ} (h : OddRules 1303 P) : False := by
  have z0 : 53204563686868873577∈P := h.initial 53204563686868873577 p53204563686868873577 (by decide) (by decide +kernel)
  have z1 : 13∈P := h.next 13 p13 (by decide) 53204563686868873577 z0 (by decide +kernel)
  have z2 : 3793∈P := h.next 3793 p3793 (by decide) 53204563686868873577 z0 (by decide +kernel)
  let S : Finset ℕ := {53204563686868873577,13,3793}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1306 {P : Finset ℕ} (h : OddRules 1306 P) : False := by
  have z0 : 26214220912037007616369852597∈P := h.initial 26214220912037007616369852597 p26214220912037007616369852597 (by decide) (by decide +kernel)
  have z1 : 2659∈P := h.next 2659 p2659 (by decide) 26214220912037007616369852597 z0 (by decide +kernel)
  let S : Finset ℕ := {26214220912037007616369852597,2659}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1319 {P : Finset ℕ} (h : OddRules 1319 P) : False := by
  have z0 : 11142913∈P := h.initial 11142913 p11142913 (by decide) (by decide +kernel)
  have z1 : 5571457∈P := h.next 5571457 p5571457 (by decide) 11142913 z0 (by decide +kernel)
  have z2 : 33563∈P := h.next 33563 p33563 (by decide) 5571457 z1 (by decide +kernel)
  have z3 : 2797∈P := h.next 2797 p2797 (by decide) 33563 z2 (by decide +kernel)
  have z4 : 1399∈P := h.next 1399 p1399 (by decide) 2797 z3 (by decide +kernel)
  let S : Finset ℕ := {11142913,5571457,33563,2797,1399}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1321 {P : Finset ℕ} (h : OddRules 1321 P) : False := by
  have z0 : 102725010187∈P := h.initial 102725010187 p102725010187 (by decide) (by decide +kernel)
  have z1 : 41507∈P := h.next 41507 p41507 (by decide) 102725010187 z0 (by decide +kernel)
  have z2 : 1153∈P := h.next 1153 p1153 (by decide) 41507 z1 (by decide +kernel)
  have z3 : 577∈P := h.next 577 p577 (by decide) 1153 z2 (by decide +kernel)
  let S : Finset ℕ := {102725010187,41507,1153,577}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase1322 {P : Finset ℕ} (h : OddRules 1322 P) : False := by
  have z0 : 93405283373∈P := h.initial 93405283373 p93405283373 (by decide) (by decide +kernel)
  have z1 : 13∈P := h.next 13 p13 (by decide) 93405283373 z0 (by decide +kernel)
  have z2 : 708163∈P := h.next 708163 p708163 (by decide) 93405283373 z0 (by decide +kernel)
  have z3 : 5711∈P := h.next 5711 p5711 (by decide) 708163 z2 (by decide +kernel)
  let S : Finset ℕ := {93405283373,13,708163,5711}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1336 {P : Finset ℕ} (h : OddRules 1336 P) : False := by
  have z0 : 109857033950628973150800380121227622775122904993∈P := h.initial 109857033950628973150800380121227622775122904993 p109857033950628973150800380121227622775122904993 (by decide) (by decide +kernel)
  let S : Finset ℕ := {109857033950628973150800380121227622775122904993}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1348 {P : Finset ℕ} (h : OddRules 1348 P) : False := by
  have z0 : 5114319759089∈P := h.initial 5114319759089 p5114319759089 (by decide) (by decide +kernel)
  let S : Finset ℕ := {5114319759089}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase1354 {P : Finset ℕ} (h : OddRules 1354 P) : False := by
  have z0 : 5∈P := h.initial 5 p5 (by decide) (by decide +kernel)
  have z1 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z2 : 137∈P := h.next 137 p137 (by decide) 547 z1 (by decide +kernel)
  have z3 : 23∈P := h.next 23 p23 (by decide) 137 z2 (by decide +kernel)
  have z4 : 5417∈P := h.initial 5417 p5417 (by decide) (by decide +kernel)
  have z5 : 43∈P := h.next 43 p43 (by decide) 5417 z4 (by decide +kernel)
  have z6 : 11∈P := h.next 11 p11 (by decide) 43 z5 (by decide +kernel)
  have z7 : 3495803237∈P := h.initial 3495803237 p3495803237 (by decide) (by decide +kernel)
  let S : Finset ℕ := {5,547,137,23,5417,43,11,3495803237}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.insert_subset z5 (Finset.insert_subset z6 (Finset.singleton_subset_iff.mpr z7))))))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase1366 {P : Finset ℕ} (h : OddRules 1366 P) : False := by
  have z0 : 1951402384429∈P := h.initial 1951402384429 p1951402384429 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1951402384429}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1373 {P : Finset ℕ} (h : OddRules 1373 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 810098767097∈P := h.initial 810098767097 p810098767097 (by decide) (by decide +kernel)
  let S : Finset ℕ := {547,137,810098767097}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 23 p23 (by decide) S sub (by decide +kernel)

private theorem oddCase1381 {P : Finset ℕ} (h : OddRules 1381 P) : False := by
  have z0 : 14147533469161∈P := h.initial 14147533469161 p14147533469161 (by decide) (by decide +kernel)
  have z1 : 7073766734581∈P := h.next 7073766734581 p7073766734581 (by decide) 14147533469161 z0 (by decide +kernel)
  have z2 : 709∈P := h.next 709 p709 (by decide) 7073766734581 z1 (by decide +kernel)
  have z3 : 39279937∈P := h.next 39279937 p39279937 (by decide) 7073766734581 z1 (by decide +kernel)
  have z4 : 2389∈P := h.next 2389 p2389 (by decide) 39279937 z3 (by decide +kernel)
  let S : Finset ℕ := {14147533469161,7073766734581,709,39279937,2389}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1402 {P : Finset ℕ} (h : OddRules 1402 P) : False := by
  have z0 : 1649929681∈P := h.initial 1649929681 p1649929681 (by decide) (by decide +kernel)
  have z1 : 824964841∈P := h.next 824964841 p824964841 (by decide) 1649929681 z0 (by decide +kernel)
  have z2 : 13∈P := h.next 13 p13 (by decide) 824964841 z1 (by decide +kernel)
  have z3 : 163∈P := h.next 163 p163 (by decide) 824964841 z1 (by decide +kernel)
  have z4 : 41∈P := h.next 41 p41 (by decide) 163 z3 (by decide +kernel)
  let S : Finset ℕ := {1649929681,824964841,13,163,41}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1409 {P : Finset ℕ} (h : OddRules 1409 P) : False := by
  have z0 : 2819∈P := h.initial 2819 p2819 (by decide) (by decide +kernel)
  have z1 : 121331538019146127595011121161387∈P := h.initial 121331538019146127595011121161387 p121331538019146127595011121161387 (by decide) (by decide +kernel)
  have z2 : 24208207904857567357344597199∈P := h.next 24208207904857567357344597199 p24208207904857567357344597199 (by decide) 121331538019146127595011121161387 z1 (by decide +kernel)
  let S : Finset ℕ := {2819,121331538019146127595011121161387,24208207904857567357344597199}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1423 {P : Finset ℕ} (h : OddRules 1423 P) : False := by
  have z0 : 112804057∈P := h.initial 112804057 p112804057 (by decide) (by decide +kernel)
  have z1 : 499133∈P := h.next 499133 p499133 (by decide) 112804057 z0 (by decide +kernel)
  have z2 : 41∈P := h.next 41 p41 (by decide) 499133 z1 (by decide +kernel)
  have z3 : 2029∈P := h.next 2029 p2029 (by decide) 499133 z1 (by decide +kernel)
  let S : Finset ℕ := {112804057,499133,41,2029}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.singleton_subset_iff.mpr z3))))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1424 {P : Finset ℕ} (h : OddRules 1424 P) : False := by
  have z0 : 73464178473865711374011713∈P := h.initial 73464178473865711374011713 p73464178473865711374011713 (by decide) (by decide +kernel)
  have z1 : 29∈P := h.next 29 p29 (by decide) 73464178473865711374011713 z0 (by decide +kernel)
  have z2 : 179∈P := h.next 179 p179 (by decide) 73464178473865711374011713 z0 (by decide +kernel)
  let S : Finset ℕ := {73464178473865711374011713,29,179}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1429 {P : Finset ℕ} (h : OddRules 1429 P) : False := by
  have z0 : 1548733385688649∈P := h.initial 1548733385688649 p1548733385688649 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1548733385688649}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1432 {P : Finset ℕ} (h : OddRules 1432 P) : False := by
  have z0 : 6925153∈P := h.initial 6925153 p6925153 (by decide) (by decide +kernel)
  have z1 : 577∈P := h.next 577 p577 (by decide) 6925153 z0 (by decide +kernel)
  let S : Finset ℕ := {6925153,577}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private theorem oddCase1436 {P : Finset ℕ} (h : OddRules 1436 P) : False := by
  have z0 : 8785395480624879362557878359873∈P := h.initial 8785395480624879362557878359873 p8785395480624879362557878359873 (by decide) (by decide +kernel)
  have z1 : 158357∈P := h.next 158357 p158357 (by decide) 8785395480624879362557878359873 z0 (by decide +kernel)
  have z2 : 26393∈P := h.next 26393 p26393 (by decide) 158357 z1 (by decide +kernel)
  let S : Finset ℕ := {8785395480624879362557878359873,158357,26393}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.singleton_subset_iff.mpr z2)))
  exact h.square 83 p83 (by decide) S sub (by decide +kernel)

private theorem oddCase1447 {P : Finset ℕ} (h : OddRules 1447 P) : False := by
  have z0 : 1238047460871066723939449∈P := h.initial 1238047460871066723939449 p1238047460871066723939449 (by decide) (by decide +kernel)
  let S : Finset ℕ := {1238047460871066723939449}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1448 {P : Finset ℕ} (h : OddRules 1448 P) : False := by
  have z0 : 314001128134468111824455232504871308929∈P := h.initial 314001128134468111824455232504871308929 p314001128134468111824455232504871308929 (by decide) (by decide +kernel)
  have z1 : 41∈P := h.next 41 p41 (by decide) 314001128134468111824455232504871308929 z0 (by decide +kernel)
  let S : Finset ℕ := {314001128134468111824455232504871308929,41}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1453 {P : Finset ℕ} (h : OddRules 1453 P) : False := by
  have z0 : 52447489∈P := h.initial 52447489 p52447489 (by decide) (by decide +kernel)
  have z1 : 1567∈P := h.next 1567 p1567 (by decide) 52447489 z0 (by decide +kernel)
  let S : Finset ℕ := {52447489,1567}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1459 {P : Finset ℕ} (h : OddRules 1459 P) : False := by
  have z0 : 3538966647017366178930789720372963502043∈P := h.initial 3538966647017366178930789720372963502043 p3538966647017366178930789720372963502043 (by decide) (by decide +kernel)
  have z1 : 11605549∈P := h.next 11605549 p11605549 (by decide) 3538966647017366178930789720372963502043 z0 (by decide +kernel)
  let S : Finset ℕ := {3538966647017366178930789720372963502043,11605549}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1471 {P : Finset ℕ} (h : OddRules 1471 P) : False := by
  have z0 : 87238974742151728369∈P := h.initial 87238974742151728369 p87238974742151728369 (by decide) (by decide +kernel)
  have z1 : 1013∈P := h.next 1013 p1013 (by decide) 87238974742151728369 z0 (by decide +kernel)
  let S : Finset ℕ := {87238974742151728369,1013}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 13 p13 (by decide) S sub (by decide +kernel)

private theorem oddCase1483 {P : Finset ℕ} (h : OddRules 1483 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 23∈P := h.next 23 p23 (by decide) 137 z1 (by decide +kernel)
  have z3 : 31994243∈P := h.initial 31994243 p31994243 (by decide) (by decide +kernel)
  have z4 : 296243∈P := h.next 296243 p296243 (by decide) 31994243 z3 (by decide +kernel)
  let S : Finset ℕ := {547,137,23,31994243,296243}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase1486 {P : Finset ℕ} (h : OddRules 1486 P) : False := by
  have z0 : 260683037∈P := h.initial 260683037 p260683037 (by decide) (by decide +kernel)
  let S : Finset ℕ := {260683037}
  have sub : S⊆P := (Finset.singleton_subset_iff.mpr z0)
  exact h.square 7 p7 (by decide) S sub (by decide +kernel)

private theorem oddCase1489 {P : Finset ℕ} (h : OddRules 1489 P) : False := by
  have z0 : 547∈P := h.initial 547 p547 (by decide) (by decide +kernel)
  have z1 : 137∈P := h.next 137 p137 (by decide) 547 z0 (by decide +kernel)
  have z2 : 12344417513∈P := h.initial 12344417513 p12344417513 (by decide) (by decide +kernel)
  have z3 : 41∈P := h.next 41 p41 (by decide) 12344417513 z2 (by decide +kernel)
  have z4 : 53∈P := h.next 53 p53 (by decide) 12344417513 z2 (by decide +kernel)
  let S : Finset ℕ := {547,137,12344417513,41,53}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.singleton_subset_iff.mpr z4)))))
  exact h.three S sub (by decide +kernel)

private theorem oddCase1493 {P : Finset ℕ} (h : OddRules 1493 P) : False := by
  have z0 : 14084963∈P := h.initial 14084963 p14084963 (by decide) (by decide +kernel)
  have z1 : 391249∈P := h.next 391249 p391249 (by decide) 14084963 z0 (by decide +kernel)
  let S : Finset ℕ := {14084963,391249}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.singleton_subset_iff.mpr z1))
  exact h.square 5 p5 (by decide) S sub (by decide +kernel)

private theorem oddCase1499 {P : Finset ℕ} (h : OddRules 1499 P) : False := by
  have z0 : 44971∈P := h.initial 44971 p44971 (by decide) (by decide +kernel)
  have z1 : 11243∈P := h.next 11243 p11243 (by decide) 44971 z0 (by decide +kernel)
  have z2 : 937∈P := h.next 937 p937 (by decide) 11243 z1 (by decide +kernel)
  have z3 : 67∈P := h.next 67 p67 (by decide) 937 z2 (by decide +kernel)
  have z4 : 2143571∈P := h.initial 2143571 p2143571 (by decide) (by decide +kernel)
  have z5 : 2447∈P := h.next 2447 p2447 (by decide) 2143571 z4 (by decide +kernel)
  let S : Finset ℕ := {44971,11243,937,67,2143571,2447}
  have sub : S⊆P := (Finset.insert_subset z0 (Finset.insert_subset z1 (Finset.insert_subset z2 (Finset.insert_subset z3 (Finset.insert_subset z4 (Finset.singleton_subset_iff.mpr z5))))))
  exact h.square 17 p17 (by decide) S sub (by decide +kernel)

private def batch0 : List ℕ := [1201, 1208, 1213, 1214, 1217, 1226, 1228, 1229, 1231, 1244, 1252, 1256, 1264, 1268, 1282, 1286, 1297, 1301, 1303, 1306]
private theorem close0 {d : ℕ} {P : Finset ℕ} (md : d∈batch0) (h : OddRules d P) : False := by
  simp only [batch0,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase1201 h
  · exact oddCase1208 h
  · exact oddCase1213 h
  · exact oddCase1214 h
  · exact oddCase1217 h
  · exact oddCase1226 h
  · exact oddCase1228 h
  · exact oddCase1229 h
  · exact oddCase1231 h
  · exact oddCase1244 h
  · exact oddCase1252 h
  · exact oddCase1256 h
  · exact oddCase1264 h
  · exact oddCase1268 h
  · exact oddCase1282 h
  · exact oddCase1286 h
  · exact oddCase1297 h
  · exact oddCase1301 h
  · exact oddCase1303 h
  · exact oddCase1306 h

private def batch1 : List ℕ := [1319, 1321, 1322, 1336, 1348, 1354, 1366, 1373, 1381, 1402, 1409, 1423, 1424, 1429, 1432, 1436, 1447, 1448, 1453, 1459]
private theorem close1 {d : ℕ} {P : Finset ℕ} (md : d∈batch1) (h : OddRules d P) : False := by
  simp only [batch1,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase1319 h
  · exact oddCase1321 h
  · exact oddCase1322 h
  · exact oddCase1336 h
  · exact oddCase1348 h
  · exact oddCase1354 h
  · exact oddCase1366 h
  · exact oddCase1373 h
  · exact oddCase1381 h
  · exact oddCase1402 h
  · exact oddCase1409 h
  · exact oddCase1423 h
  · exact oddCase1424 h
  · exact oddCase1429 h
  · exact oddCase1432 h
  · exact oddCase1436 h
  · exact oddCase1447 h
  · exact oddCase1448 h
  · exact oddCase1453 h
  · exact oddCase1459 h

private def batch2 : List ℕ := [1471, 1483, 1486, 1489, 1493, 1499]
private theorem close2 {d : ℕ} {P : Finset ℕ} (md : d∈batch2) (h : OddRules d P) : False := by
  simp only [batch2,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddCase1471 h
  · exact oddCase1483 h
  · exact oddCase1486 h
  · exact oddCase1489 h
  · exact oddCase1493 h
  · exact oddCase1499 h

private def joined2 : List ℕ := batch2
private theorem closeJoined2 {d : ℕ} {P : Finset ℕ} (md : d∈joined2) (h : OddRules d P) : False := by
  exact close2 md h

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

end OMA.FurtherSevenExponents
#print axioms OMA.FurtherSevenExponents.expanded_odd_multiples
