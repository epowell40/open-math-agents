import DayWidePathPrimes

/-! Primality certificates for additional Fermat-factor chains. -/
namespace OMA.ExtraFactorPrimes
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

theorem p383 : Nat.Prime 383 := by norm_num

theorem p461 : Nat.Prime 461 := by norm_num

theorem p557 : Nat.Prime 557 :=
  verifiedWidePrime 557 2 2 [139] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p139,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p613 : Nat.Prime 613 :=
  verifiedWidePrime 613 2 2 [3, 3, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1201 : Nat.Prime 1201 :=
  verifiedWidePrime 1201 11 4 [3, 5, 5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1279 : Nat.Prime 1279 :=
  verifiedWidePrime 1279 3 1 [3, 3, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1613 : Nat.Prime 1613 :=
  verifiedWidePrime 1613 3 2 [13, 31] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1847 : Nat.Prime 1847 :=
  verifiedWidePrime 1847 5 1 [13, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1949 : Nat.Prime 1949 :=
  verifiedWidePrime 1949 2 2 [487] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p487,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2557 : Nat.Prime 2557 :=
  verifiedWidePrime 2557 2 2 [3, 3, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3079 : Nat.Prime 3079 :=
  verifiedWidePrime 3079 6 1 [3, 3, 3, 3, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p4153 : Nat.Prime 4153 :=
  verifiedWidePrime 4153 5 3 [3, 173] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5113 : Nat.Prime 5113 :=
  verifiedWidePrime 5113 19 3 [3, 3, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5407 : Nat.Prime 5407 :=
  verifiedWidePrime 5407 3 1 [3, 17, 53] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1543 : Nat.Prime 1543 :=
  verifiedWidePrime 1543 5 1 [3, 257] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p257,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6173 : Nat.Prime 6173 :=
  verifiedWidePrime 6173 2 2 [1543] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1543,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6581 : Nat.Prime 6581 :=
  verifiedWidePrime 6581 14 2 [5, 7, 47] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6703 : Nat.Prime 6703 :=
  verifiedWidePrime 6703 5 1 [3, 1117] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p1117,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p8297 : Nat.Prime 8297 :=
  verifiedWidePrime 8297 3 3 [17, 61] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p8527 : Nat.Prime 8527 :=
  verifiedWidePrime 8527 5 1 [3, 7, 7, 29] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p10223 : Nat.Prime 10223 :=
  verifiedWidePrime 10223 5 1 [19, 269] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p269,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p11059 : Nat.Prime 11059 :=
  verifiedWidePrime 11059 10 1 [3, 19, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p11299 : Nat.Prime 11299 :=
  verifiedWidePrime 11299 3 1 [3, 7, 269] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p269,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p12923 : Nat.Prime 12923 :=
  verifiedWidePrime 12923 2 1 [7, 13, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p14149 : Nat.Prime 14149 :=
  verifiedWidePrime 14149 6 2 [3, 3, 3, 131] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p563 : Nat.Prime 563 :=
  verifiedWidePrime 563 2 1 [281] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p281,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p7883 : Nat.Prime 7883 :=
  verifiedWidePrime 7883 2 1 [7, 563] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.ExtraFactorPrimes.p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p15767 : Nat.Prime 15767 :=
  verifiedWidePrime 15767 5 1 [7883] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p7883,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p16879 : Nat.Prime 16879 :=
  verifiedWidePrime 16879 3 1 [3, 29, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p17839 : Nat.Prime 17839 :=
  verifiedWidePrime 17839 6 1 [3, 3, 991] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p991,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p18859 : Nat.Prime 18859 :=
  verifiedWidePrime 18859 2 1 [3, 7, 449] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p449,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p19489 : Nat.Prime 19489 :=
  verifiedWidePrime 19489 19 5 [3, 7, 29] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p20897 : Nat.Prime 20897 :=
  verifiedWidePrime 20897 3 5 [653] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p653,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p12041 : Nat.Prime 12041 :=
  verifiedWidePrime 12041 3 3 [5, 7, 43] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p24083 : Nat.Prime 24083 :=
  verifiedWidePrime 24083 2 1 [12041] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p12041,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p821 : Nat.Prime 821 :=
  verifiedWidePrime 821 2 2 [5, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p24631 : Nat.Prime 24631 :=
  verifiedWidePrime 24631 3 1 [3, 5, 821] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p821,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p31991 : Nat.Prime 31991 :=
  verifiedWidePrime 31991 7 1 [5, 7, 457] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p457,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p33223 : Nat.Prime 33223 :=
  verifiedWidePrime 33223 10 1 [3, 7, 7, 113] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p113,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p35089 : Nat.Prime 35089 :=
  verifiedWidePrime 35089 11 4 [3, 17, 43] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p35677 : Nat.Prime 35677 :=
  verifiedWidePrime 35677 2 2 [3, 3, 991] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p991,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p36761 : Nat.Prime 36761 :=
  verifiedWidePrime 36761 6 3 [5, 919] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p919,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p51647 : Nat.Prime 51647 :=
  verifiedWidePrime 51647 7 1 [7, 7, 17, 31] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p63067 : Nat.Prime 63067 :=
  verifiedWidePrime 63067 2 1 [3, 23, 457] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.SparsePowerPrimes.p457,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5563 : Nat.Prime 5563 :=
  verifiedWidePrime 5563 2 1 [3, 3, 3, 103] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p89009 : Nat.Prime 89009 :=
  verifiedWidePrime 89009 3 4 [5563] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p5563,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p99233 : Nat.Prime 99233 :=
  verifiedWidePrime 99233 3 5 [7, 443] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p443,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p659 : Nat.Prime 659 :=
  verifiedWidePrime 659 2 1 [7, 47] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p112031 : Nat.Prime 112031 :=
  verifiedWidePrime 112031 19 1 [5, 17, 659] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p659,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3467 : Nat.Prime 3467 :=
  verifiedWidePrime 3467 2 1 [1733] (by decide) (by decide)
    ⟨OMA.SevenMultPrimes.p1733,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p69341 : Nat.Prime 69341 :=
  verifiedWidePrime 69341 3 2 [5, 3467] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p3467,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p138683 : Nat.Prime 138683 :=
  verifiedWidePrime 138683 2 1 [69341] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p69341,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p883 : Nat.Prime 883 :=
  verifiedWidePrime 883 2 1 [3, 3, 7, 7] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p10597 : Nat.Prime 10597 :=
  verifiedWidePrime 10597 5 2 [3, 883] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p883,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p169553 : Nat.Prime 169553 :=
  verifiedWidePrime 169553 3 4 [10597] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p10597,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p28837 : Nat.Prime 28837 :=
  verifiedWidePrime 28837 2 2 [3, 3, 3, 3, 89] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p89,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p173023 : Nat.Prime 173023 :=
  verifiedWidePrime 173023 3 1 [3, 28837] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p28837,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p189151 : Nat.Prime 189151 :=
  verifiedWidePrime 189151 3 1 [3, 5, 5, 13, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p236407 : Nat.Prime 236407 :=
  verifiedWidePrime 236407 3 1 [3, 31, 31, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p240829 : Nat.Prime 240829 :=
  verifiedWidePrime 240829 2 2 [3, 7, 47, 61] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p265957 : Nat.Prime 265957 :=
  verifiedWidePrime 265957 2 2 [3, 37, 599] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p599,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1559 : Nat.Prime 1559 :=
  verifiedWidePrime 1559 19 1 [19, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3119 : Nat.Prime 3119 :=
  verifiedWidePrime 3119 7 1 [1559] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1559,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p280711 : Nat.Prime 280711 :=
  verifiedWidePrime 280711 3 1 [3, 3, 5, 3119] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p3119,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p331769 : Nat.Prime 331769 :=
  verifiedWidePrime 331769 3 3 [113, 367] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p113,OMA.SevenMultPrimes.p367,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p36571 : Nat.Prime 36571 :=
  verifiedWidePrime 36571 2 1 [3, 5, 23, 53] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p438853 : Nat.Prime 438853 :=
  verifiedWidePrime 438853 5 2 [3, 36571] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p36571,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p554731 : Nat.Prime 554731 :=
  verifiedWidePrime 554731 2 1 [3, 5, 11, 41, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p41,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p15439 : Nat.Prime 15439 :=
  verifiedWidePrime 15439 3 1 [3, 31, 83] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p83,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p339659 : Nat.Prime 339659 :=
  verifiedWidePrime 339659 2 1 [11, 15439] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.ExtraFactorPrimes.p15439,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p679319 : Nat.Prime 679319 :=
  verifiedWidePrime 679319 7 1 [339659] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p339659,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1931 : Nat.Prime 1931 :=
  verifiedWidePrime 1931 2 1 [5, 193] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p193,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3863 : Nat.Prime 3863 :=
  verifiedWidePrime 3863 5 1 [1931] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1931,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p749423 : Nat.Prime 749423 :=
  verifiedWidePrime 749423 5 1 [97, 3863] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p97,OMA.ExtraFactorPrimes.p3863,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2953 : Nat.Prime 2953 :=
  verifiedWidePrime 2953 13 3 [3, 3, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p383891 : Nat.Prime 383891 :=
  verifiedWidePrime 383891 2 1 [5, 13, 2953] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.ExtraFactorPrimes.p2953,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p767783 : Nat.Prime 767783 :=
  verifiedWidePrime 767783 5 1 [383891] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p383891,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1104377 : Nat.Prime 1104377 :=
  verifiedWidePrime 1104377 3 3 [7, 13, 37, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p619 : Nat.Prime 619 :=
  verifiedWidePrime 619 2 1 [3, 103] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1473221 : Nat.Prime 1473221 :=
  verifiedWidePrime 1473221 2 2 [5, 7, 17, 619] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p619,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p128113 : Nat.Prime 128113 :=
  verifiedWidePrime 128113 10 4 [3, 17, 157] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p157,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1537357 : Nat.Prime 1537357 :=
  verifiedWidePrime 1537357 2 2 [3, 128113] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p128113,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p11489 : Nat.Prime 11489 :=
  verifiedWidePrime 11489 3 5 [359] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p359,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2228867 : Nat.Prime 2228867 :=
  verifiedWidePrime 2228867 2 1 [97, 11489] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p97,OMA.ExtraFactorPrimes.p11489,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p4019 : Nat.Prime 4019 :=
  verifiedWidePrime 4019 2 1 [7, 7, 41] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p8039 : Nat.Prime 8039 :=
  verifiedWidePrime 8039 11 1 [4019] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p4019,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2958353 : Nat.Prime 2958353 :=
  verifiedWidePrime 2958353 3 4 [23, 8039] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p23,OMA.ExtraFactorPrimes.p8039,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6863 : Nat.Prime 6863 :=
  verifiedWidePrime 6863 5 1 [47, 73] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p247069 : Nat.Prime 247069 :=
  verifiedWidePrime 247069 2 2 [3, 3, 6863] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p6863,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5435519 : Nat.Prime 5435519 :=
  verifiedWidePrime 5435519 11 1 [11, 247069] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.ExtraFactorPrimes.p247069,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p45541 : Nat.Prime 45541 :=
  verifiedWidePrime 45541 10 2 [3, 3, 5, 11, 23] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p18580729 : Nat.Prime 18580729 :=
  verifiedWidePrime 18580729 11 3 [3, 17, 45541] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p45541,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p108529 : Nat.Prime 108529 :=
  verifiedWidePrime 108529 23 4 [3, 7, 17, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1302349 : Nat.Prime 1302349 :=
  verifiedWidePrime 1302349 2 2 [3, 108529] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p108529,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p31256377 : Nat.Prime 31256377 :=
  verifiedWidePrime 31256377 7 3 [3, 1302349] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p1302349,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p20693 : Nat.Prime 20693 :=
  verifiedWidePrime 20693 2 2 [7, 739] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p739,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p248317 : Nat.Prime 248317 :=
  verifiedWidePrime 248317 2 2 [3, 20693] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p20693,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1489903 : Nat.Prime 1489903 :=
  verifiedWidePrime 1489903 3 1 [3, 248317] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p248317,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p32777867 : Nat.Prime 32777867 :=
  verifiedWidePrime 32777867 2 1 [11, 1489903] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.ExtraFactorPrimes.p1489903,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1151 : Nat.Prime 1151 :=
  verifiedWidePrime 1151 17 1 [5, 5, 23] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p46242577 : Nat.Prime 46242577 :=
  verifiedWidePrime 46242577 5 4 [3, 3, 3, 3, 31, 1151] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,OMA.ExtraFactorPrimes.p1151,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p47093 : Nat.Prime 47093 :=
  verifiedWidePrime 47093 2 2 [61, 193] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p61,OMA.FermatPathPrimes.p193,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p63104621 : Nat.Prime 63104621 :=
  verifiedWidePrime 63104621 2 2 [5, 67, 47093] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p67,OMA.ExtraFactorPrimes.p47093,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p605173 : Nat.Prime 605173 :=
  verifiedWidePrime 605173 2 2 [3, 29, 37, 47] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p75041453 : Nat.Prime 75041453 :=
  verifiedWidePrime 75041453 2 2 [31, 605173] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p31,OMA.ExtraFactorPrimes.p605173,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p360391 : Nat.Prime 360391 :=
  verifiedWidePrime 360391 3 1 [3, 5, 41, 293] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,OMA.SevenMultPrimes.p293,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p99467917 : Nat.Prime 99467917 :=
  verifiedWidePrime 99467917 2 2 [3, 23, 360391] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.ExtraFactorPrimes.p360391,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2699 : Nat.Prime 2699 :=
  verifiedWidePrime 2699 2 1 [19, 71] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p101055959 : Nat.Prime 101055959 :=
  verifiedWidePrime 101055959 7 1 [97, 193, 2699] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p193,OMA.ExtraFactorPrimes.p2699,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p13171 : Nat.Prime 13171 :=
  verifiedWidePrime 13171 11 1 [3, 5, 439] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p439,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p106500707 : Nat.Prime 106500707 :=
  verifiedWidePrime 106500707 2 1 [13, 311, 13171] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p311,OMA.ExtraFactorPrimes.p13171,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p123704753 : Nat.Prime 123704753 :=
  verifiedWidePrime 123704753 3 4 [47, 179, 919] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p179,OMA.FermatPathPrimes.p919,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p65647 : Nat.Prime 65647 :=
  verifiedWidePrime 65647 3 1 [3, 3, 7, 521] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p521,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p176327843 : Nat.Prime 176327843 :=
  verifiedWidePrime 176327843 2 1 [17, 79, 65647] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p79,OMA.ExtraFactorPrimes.p65647,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p344353 : Nat.Prime 344353 :=
  verifiedWidePrime 344353 10 5 [3, 17, 211] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p294766169 : Nat.Prime 294766169 :=
  verifiedWidePrime 294766169 3 3 [107, 344353] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p107,OMA.ExtraFactorPrimes.p344353,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p496499 : Nat.Prime 496499 :=
  verifiedWidePrime 496499 2 1 [163, 1523] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p163,OMA.SevenMultPrimes.p1523,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p354500287 : Nat.Prime 354500287 :=
  verifiedWidePrime 354500287 7 1 [3, 7, 17, 496499] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p496499,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p706067701 : Nat.Prime 706067701 :=
  verifiedWidePrime 706067701 6 2 [3, 5, 5, 13, 197, 919] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p197,OMA.FermatPathPrimes.p919,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1249 : Nat.Prime 1249 :=
  verifiedWidePrime 1249 7 5 [3, 13] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p735526109 : Nat.Prime 735526109 :=
  verifiedWidePrime 735526109 2 2 [23, 37, 173, 1249] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p173,OMA.ExtraFactorPrimes.p1249,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p450361 : Nat.Prime 450361 :=
  verifiedWidePrime 450361 11 3 [3, 3, 3, 3, 5, 139] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p139,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2382409691 : Nat.Prime 2382409691 :=
  verifiedWidePrime 2382409691 2 1 [5, 23, 23, 450361] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p23,OMA.ExtraFactorPrimes.p450361,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p34500001 : Nat.Prime 34500001 :=
  verifiedWidePrime 34500001 11 5 [3, 5, 5, 5, 5, 5, 5, 23] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1794000053 : Nat.Prime 1794000053 :=
  verifiedWidePrime 1794000053 2 2 [13, 34500001] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.ExtraFactorPrimes.p34500001,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3588000107 : Nat.Prime 3588000107 :=
  verifiedWidePrime 3588000107 2 1 [1794000053] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1794000053,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2889049 : Nat.Prime 2889049 :=
  verifiedWidePrime 2889049 26 3 [3, 17, 73, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p468025939 : Nat.Prime 468025939 :=
  verifiedWidePrime 468025939 3 1 [3, 3, 3, 3, 2889049] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p2889049,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p11232622537 : Nat.Prime 11232622537 :=
  verifiedWidePrime 11232622537 5 3 [3, 468025939] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p468025939,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p185491 : Nat.Prime 185491 :=
  verifiedWidePrime 185491 2 1 [3, 3, 3, 3, 5, 229] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p31197731291 : Nat.Prime 31197731291 :=
  verifiedWidePrime 31197731291 2 1 [5, 11, 11, 139, 185491] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p139,OMA.ExtraFactorPrimes.p185491,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p8101 : Nat.Prime 8101 :=
  verifiedWidePrime 8101 6 2 [3, 3, 3, 3, 5, 5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p177752143 : Nat.Prime 177752143 :=
  verifiedWidePrime 177752143 3 1 [3, 3, 23, 53, 8101] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p53,OMA.ExtraFactorPrimes.p8101,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p42660514321 : Nat.Prime 42660514321 :=
  verifiedWidePrime 42660514321 7 4 [3, 5, 177752143] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p177752143,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1168093 : Nat.Prime 1168093 :=
  verifiedWidePrime 1168093 2 2 [3, 3, 71, 457] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,OMA.SparsePowerPrimes.p457,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1044275143 : Nat.Prime 1044275143 :=
  verifiedWidePrime 1044275143 13 1 [3, 149, 1168093] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p149,OMA.ExtraFactorPrimes.p1168093,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p148287070307 : Nat.Prime 148287070307 :=
  verifiedWidePrime 148287070307 2 1 [71, 1044275143] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p71,OMA.ExtraFactorPrimes.p1044275143,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1583 : Nat.Prime 1583 :=
  verifiedWidePrime 1583 5 1 [7, 113] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p113,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p45343 : Nat.Prime 45343 :=
  verifiedWidePrime 45343 6 1 [3, 3, 11, 229] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p574223753 : Nat.Prime 574223753 :=
  verifiedWidePrime 574223753 3 3 [1583, 45343] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1583,OMA.ExtraFactorPrimes.p45343,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p45937900241 : Nat.Prime 45937900241 :=
  verifiedWidePrime 45937900241 6 4 [5, 574223753] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p574223753,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p20488303507487 : Nat.Prime 20488303507487 :=
  verifiedWidePrime 20488303507487 5 1 [223, 45937900241] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p223,OMA.ExtraFactorPrimes.p45937900241,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1871 : Nat.Prime 1871 :=
  verifiedWidePrime 1871 14 1 [5, 11, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2969 : Nat.Prime 2969 :=
  verifiedWidePrime 2969 3 3 [7, 53] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p479903 : Nat.Prime 479903 :=
  verifiedWidePrime 479903 5 1 [19, 73, 173] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p173,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p85489920421 : Nat.Prime 85489920421 :=
  verifiedWidePrime 85489920421 6 2 [3, 5, 2969, 479903] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p2969,OMA.ExtraFactorPrimes.p479903,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p47985492332307301 : Nat.Prime 47985492332307301 :=
  verifiedWidePrime 47985492332307301 6 2 [3, 5, 5, 1871, 85489920421] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p1871,OMA.ExtraFactorPrimes.p85489920421,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p271367 : Nat.Prime 271367 :=
  verifiedWidePrime 271367 5 1 [241, 563] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p241,OMA.ExtraFactorPrimes.p563,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p14653819 : Nat.Prime 14653819 :=
  verifiedWidePrime 14653819 2 1 [3, 3, 3, 271367] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p271367,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p29864483123 : Nat.Prime 29864483123 :=
  verifiedWidePrime 29864483123 2 1 [1019, 14653819] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p1019,OMA.ExtraFactorPrimes.p14653819,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p59728966247 : Nat.Prime 59728966247 :=
  verifiedWidePrime 59728966247 5 1 [29864483123] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p29864483123,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p836205527459 : Nat.Prime 836205527459 :=
  verifiedWidePrime 836205527459 2 1 [7, 59728966247] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.ExtraFactorPrimes.p59728966247,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1429911451954891 : Nat.Prime 1429911451954891 :=
  verifiedWidePrime 1429911451954891 11 1 [3, 3, 5, 19, 836205527459] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,OMA.ExtraFactorPrimes.p836205527459,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1447070389378349693 : Nat.Prime 1447070389378349693 :=
  verifiedWidePrime 1447070389378349693 2 2 [11, 23, 1429911451954891] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p23,OMA.ExtraFactorPrimes.p1429911451954891,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2459 : Nat.Prime 2459 :=
  verifiedWidePrime 2459 2 1 [1229] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p1229,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p26371 : Nat.Prime 26371 :=
  verifiedWidePrime 26371 3 1 [3, 3, 5, 293] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SevenMultPrimes.p293,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p13009 : Nat.Prime 13009 :=
  verifiedWidePrime 13009 7 4 [3, 271] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p271,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p13763 : Nat.Prime 13763 :=
  verifiedWidePrime 13763 2 1 [7, 983] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p983,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p51564345697 : Nat.Prime 51564345697 :=
  verifiedWidePrime 51564345697 11 5 [3, 3, 13009, 13763] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p13009,OMA.ExtraFactorPrimes.p13763,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p568438598737806633611 : Nat.Prime 568438598737806633611 :=
  verifiedWidePrime 568438598737806633611 6 1 [5, 17, 2459, 26371, 51564345697] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p2459,OMA.ExtraFactorPrimes.p26371,OMA.ExtraFactorPrimes.p51564345697,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6470231 : Nat.Prime 6470231 :=
  verifiedWidePrime 6470231 17 1 [5, 13, 71, 701] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p71,OMA.FermatPathPrimes.p701,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p194106931 : Nat.Prime 194106931 :=
  verifiedWidePrime 194106931 2 1 [3, 5, 6470231] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p6470231,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6833 : Nat.Prime 6833 :=
  verifiedWidePrime 6833 3 4 [7, 61] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p245989 : Nat.Prime 245989 :=
  verifiedWidePrime 245989 2 2 [3, 3, 6833] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p6833,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p8363627 : Nat.Prime 8363627 :=
  verifiedWidePrime 8363627 2 1 [17, 245989] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p245989,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p4382540549 : Nat.Prime 4382540549 :=
  verifiedWidePrime 4382540549 2 2 [131, 8363627] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p131,OMA.ExtraFactorPrimes.p8363627,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p613555676861 : Nat.Prime 613555676861 :=
  verifiedWidePrime 613555676861 10 2 [5, 7, 4382540549] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.ExtraFactorPrimes.p4382540549,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p952763275464931388729 : Nat.Prime 952763275464931388729 :=
  verifiedWidePrime 952763275464931388729 3 3 [194106931, 613555676861] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p194106931,OMA.ExtraFactorPrimes.p613555676861,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p15187 : Nat.Prime 15187 :=
  verifiedWidePrime 15187 2 1 [3, 2531] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p2531,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3797 : Nat.Prime 3797 :=
  verifiedWidePrime 3797 2 2 [13, 73] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5503 : Nat.Prime 5503 :=
  verifiedWidePrime 5503 3 1 [3, 7, 131] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p211163768447 : Nat.Prime 211163768447 :=
  verifiedWidePrime 211163768447 5 1 [31, 163, 3797, 5503] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p163,OMA.ExtraFactorPrimes.p3797,OMA.ExtraFactorPrimes.p5503,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p490710251460534650994457 : Nat.Prime 490710251460534650994457 :=
  verifiedWidePrime 490710251460534650994457 5 3 [3, 3, 7, 19, 19, 29, 29, 15187, 211163768447] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p29,OMA.ExtraFactorPrimes.p15187,OMA.ExtraFactorPrimes.p211163768447,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1101839 : Nat.Prime 1101839 :=
  verifiedWidePrime 1101839 7 1 [17, 23, 1409] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p23,OMA.SparsePowerPrimes.p1409,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3539 : Nat.Prime 3539 :=
  verifiedWidePrime 3539 2 1 [29, 61] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1769501 : Nat.Prime 1769501 :=
  verifiedWidePrime 1769501 2 2 [5, 5, 5, 3539] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p3539,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p205262117 : Nat.Prime 205262117 :=
  verifiedWidePrime 205262117 2 2 [29, 1769501] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p29,OMA.ExtraFactorPrimes.p1769501,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p421 : Nat.Prime 421 := by norm_num

theorem p18061 : Nat.Prime 18061 :=
  verifiedWidePrime 18061 6 2 [3, 5, 7, 43] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p505709 : Nat.Prime 505709 :=
  verifiedWidePrime 505709 2 2 [7, 18061] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.ExtraFactorPrimes.p18061,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p47264574559 : Nat.Prime 47264574559 :=
  verifiedWidePrime 47264574559 3 1 [3, 37, 421, 505709] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,OMA.ExtraFactorPrimes.p421,OMA.ExtraFactorPrimes.p505709,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p18380720400249511 : Nat.Prime 18380720400249511 :=
  verifiedWidePrime 18380720400249511 3 1 [3, 3, 5, 29, 149, 47264574559] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p149,OMA.ExtraFactorPrimes.p47264574559,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p9374167404127250611 : Nat.Prime 9374167404127250611 :=
  verifiedWidePrime 9374167404127250611 2 1 [3, 5, 17, 18380720400249511] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p18380720400249511,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p34634906036703971960461262767 : Nat.Prime 34634906036703971960461262767 :=
  verifiedWidePrime 34634906036703971960461262767 3 1 [3, 3, 205262117, 9374167404127250611] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p205262117,OMA.ExtraFactorPrimes.p9374167404127250611,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2060752872559096859090904574520139703 : Nat.Prime 2060752872559096859090904574520139703 :=
  verifiedWidePrime 2060752872559096859090904574520139703 3 1 [3, 3, 3, 1101839, 34634906036703971960461262767] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p1101839,OMA.ExtraFactorPrimes.p34634906036703971960461262767,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p109859 : Nat.Prime 109859 :=
  verifiedWidePrime 109859 2 1 [7, 7, 19, 59] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p59,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p878873 : Nat.Prime 878873 :=
  verifiedWidePrime 878873 3 3 [109859] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p109859,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p32479 : Nat.Prime 32479 :=
  verifiedWidePrime 32479 6 1 [3, 5413] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p5413,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2272620589 : Nat.Prime 2272620589 :=
  verifiedWidePrime 2272620589 2 2 [3, 7, 7, 7, 17, 32479] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.ExtraFactorPrimes.p32479,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p31397 : Nat.Prime 31397 :=
  verifiedWidePrime 31397 2 2 [47, 167] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p167,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p70746787 : Nat.Prime 70746787 :=
  verifiedWidePrime 70746787 3 1 [3, 3, 11, 103, 3469] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p103,OMA.WidePathPrimes.p3469,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p4001 : Nat.Prime 4001 :=
  verifiedWidePrime 4001 3 5 [5, 5, 5] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p32009 : Nat.Prime 32009 :=
  verifiedWidePrime 32009 3 3 [4001] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p4001,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p880375365019978907875889 : Nat.Prime 880375365019978907875889 :=
  verifiedWidePrime 880375365019978907875889 3 4 [419, 1847, 31397, 70746787, 32009] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p419,OMA.ExtraFactorPrimes.p1847,OMA.ExtraFactorPrimes.p31397,OMA.ExtraFactorPrimes.p70746787,OMA.ExtraFactorPrimes.p32009,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p7033652893300524190156938951208607496533 : Nat.Prime 7033652893300524190156938951208607496533 :=
  verifiedWidePrime 7033652893300524190156938951208607496533 2 2 [878873, 2272620589, 880375365019978907875889] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p878873,OMA.ExtraFactorPrimes.p2272620589,OMA.ExtraFactorPrimes.p880375365019978907875889,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p74377 : Nat.Prime 74377 :=
  verifiedWidePrime 74377 5 3 [3, 3, 1033] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p1033,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1327 : Nat.Prime 1327 :=
  verifiedWidePrime 1327 3 1 [3, 13, 17] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5309 : Nat.Prime 5309 :=
  verifiedWidePrime 5309 2 2 [1327] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p1327,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p106181 : Nat.Prime 106181 :=
  verifiedWidePrime 106181 2 2 [5, 5309] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p5309,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p426460908799 : Nat.Prime 426460908799 :=
  verifiedWidePrime 426460908799 15 1 [3, 3, 3, 74377, 106181] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p74377,OMA.ExtraFactorPrimes.p106181,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p137320412633279 : Nat.Prime 137320412633279 :=
  verifiedWidePrime 137320412633279 7 1 [7, 23, 426460908799] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p23,OMA.ExtraFactorPrimes.p426460908799,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1167937 : Nat.Prime 1167937 :=
  verifiedWidePrime 1167937 5 6 [3, 7, 11, 79] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p79,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p89821 : Nat.Prime 89821 :=
  verifiedWidePrime 89821 2 2 [3, 3, 5, 499] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p499,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p254039 : Nat.Prime 254039 :=
  verifiedWidePrime 254039 7 1 [71, 1789] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p71,OMA.SevenMultPrimes.p1789,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2032313 : Nat.Prime 2032313 :=
  verifiedWidePrime 2032313 3 3 [254039] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p254039,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p365088771947 : Nat.Prime 365088771947 :=
  verifiedWidePrime 365088771947 2 1 [89821, 2032313] (by decide) (by decide)
    ⟨OMA.ExtraFactorPrimes.p89821,OMA.ExtraFactorPrimes.p2032313,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1627997815488307028303 : Nat.Prime 1627997815488307028303 :=
  verifiedWidePrime 1627997815488307028303 5 1 [23, 83, 1167937, 365088771947] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p83,OMA.ExtraFactorPrimes.p1167937,OMA.ExtraFactorPrimes.p365088771947,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p9767986892929842169819 : Nat.Prime 9767986892929842169819 :=
  verifiedWidePrime 9767986892929842169819 2 1 [3, 1627997815488307028303] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p1627997815488307028303,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3582689572343128203595099051943421148864035011 : Nat.Prime 3582689572343128203595099051943421148864035011 :=
  verifiedWidePrime 3582689572343128203595099051943421148864035011 2 1 [5, 41, 911, 7151, 137320412633279, 9767986892929842169819] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,OMA.SparsePowerPrimes.p911,OMA.WidePathPrimes.p7151,OMA.ExtraFactorPrimes.p137320412633279,OMA.ExtraFactorPrimes.p9767986892929842169819,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p15391 : Nat.Prime 15391 :=
  verifiedWidePrime 15391 12 1 [3, 3, 3, 3, 5, 19] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1200499 : Nat.Prime 1200499 :=
  verifiedWidePrime 1200499 2 1 [3, 13, 15391] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.ExtraFactorPrimes.p15391,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1259 : Nat.Prime 1259 :=
  verifiedWidePrime 1259 2 1 [17, 37] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2677 : Nat.Prime 2677 :=
  verifiedWidePrime 2677 2 2 [3, 223] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p223,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p11801 : Nat.Prime 11801 :=
  verifiedWidePrime 11801 3 3 [5, 5, 59] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p59,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p3733 : Nat.Prime 3733 :=
  verifiedWidePrime 3733 2 2 [3, 311] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p311,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p671941 : Nat.Prime 671941 :=
  verifiedWidePrime 671941 6 2 [3, 3, 5, 3733] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.ExtraFactorPrimes.p3733,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p466369 : Nat.Prime 466369 :=
  verifiedWidePrime 466369 19 6 [3, 7, 347] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p347,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p122188679 : Nat.Prime 122188679 :=
  verifiedWidePrime 122188679 7 1 [131, 466369] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p131,OMA.ExtraFactorPrimes.p466369,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p9041962247 : Nat.Prime 9041962247 :=
  verifiedWidePrime 9041962247 5 1 [37, 122188679] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p37,OMA.ExtraFactorPrimes.p122188679,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p54251773483 : Nat.Prime 54251773483 :=
  verifiedWidePrime 54251773483 2 1 [3, 9041962247] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.ExtraFactorPrimes.p9041962247,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p2821092221117 : Nat.Prime 2821092221117 :=
  verifiedWidePrime 2821092221117 2 2 [13, 54251773483] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.ExtraFactorPrimes.p54251773483,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p7477 : Nat.Prime 7477 :=
  verifiedWidePrime 7477 2 2 [3, 7, 89] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p89,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p5846083 : Nat.Prime 5846083 :=
  verifiedWidePrime 5846083 3 1 [3, 11, 101, 877] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p101,OMA.FermatPathPrimes.p877,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p1463886835172591 : Nat.Prime 1463886835172591 :=
  verifiedWidePrime 1463886835172591 7 1 [5, 17, 197, 7477, 5846083] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p197,OMA.ExtraFactorPrimes.p7477,OMA.ExtraFactorPrimes.p5846083,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p10914743170820508841183 : Nat.Prime 10914743170820508841183 :=
  verifiedWidePrime 10914743170820508841183 5 1 [3, 23, 97, 557, 1463886835172591] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p97,OMA.ExtraFactorPrimes.p557,OMA.ExtraFactorPrimes.p1463886835172591,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p567566644882666459741517 : Nat.Prime 567566644882666459741517 :=
  verifiedWidePrime 567566644882666459741517 2 2 [13, 10914743170820508841183] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.ExtraFactorPrimes.p10914743170820508841183,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p29706591209015674430199398730679183967532062167241610762713 : Nat.Prime 29706591209015674430199398730679183967532062167241610762713 :=
  verifiedWidePrime 29706591209015674430199398730679183967532062167241610762713 3 3 [107, 811, 1259, 2677, 11801, 671941, 2821092221117, 567566644882666459741517] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p107,OMA.SparsePowerPrimes.p811,OMA.ExtraFactorPrimes.p1259,OMA.ExtraFactorPrimes.p2677,OMA.ExtraFactorPrimes.p11801,OMA.ExtraFactorPrimes.p671941,OMA.ExtraFactorPrimes.p2821092221117,OMA.ExtraFactorPrimes.p567566644882666459741517,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p375742555307671091339649531883371250243560045378559167943019977739833 : Nat.Prime 375742555307671091339649531883371250243560045378559167943019977739833 :=
  verifiedWidePrime 375742555307671091339649531883371250243560045378559167943019977739833 5 3 [3, 439, 1200499, 29706591209015674430199398730679183967532062167241610762713] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p439,OMA.ExtraFactorPrimes.p1200499,OMA.ExtraFactorPrimes.p29706591209015674430199398730679183967532062167241610762713,True.intro⟩ (by decide +kernel) (by decide +kernel)

end OMA.ExtraFactorPrimes

#print axioms OMA.ExtraFactorPrimes.p375742555307671091339649531883371250243560045378559167943019977739833
