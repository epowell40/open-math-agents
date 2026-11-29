import DayExtraFactorPrimes

/-! Primality certificates for additional Fermat-factor chains. -/
namespace OMA.Level160Primes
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

theorem p35069 : Nat.Prime 35069 :=
  verifiedWidePrime 35069 2 2 [11, 797] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p11,OMA.SevenMultPrimes.p797,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p4673 : Nat.Prime 4673 :=
  verifiedWidePrime 4673 3 6 [73] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p104861693 : Nat.Prime 104861693 :=
  verifiedWidePrime 104861693 2 2 [13, 23, 43, 2039] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p43,OMA.SparsePowerPrimes.p2039,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p354773532565637 : Nat.Prime 354773532565637 :=
  verifiedWidePrime 354773532565637 2 2 [181, 4673, 104861693] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p181,OMA.Level160Primes.p4673,OMA.Level160Primes.p104861693,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p6851147870869949010117605143 : Nat.Prime 6851147870869949010117605143 :=
  verifiedWidePrime 6851147870869949010117605143 3 1 [3, 197, 373, 1249, 35069, 354773532565637] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p197,OMA.WidePathPrimes.p373,OMA.ExtraFactorPrimes.p1249,OMA.Level160Primes.p35069,OMA.Level160Primes.p354773532565637,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p184837 : Nat.Prime 184837 :=
  verifiedWidePrime 184837 2 2 [3, 73, 211] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p73,OMA.SparsePowerPrimes.p211,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p42437 : Nat.Prime 42437 :=
  verifiedWidePrime 42437 2 2 [103, 103] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p103,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p19351273 : Nat.Prime 19351273 :=
  verifiedWidePrime 19351273 5 3 [3, 19, 42437] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.Level160Primes.p42437,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p13147 : Nat.Prime 13147 :=
  verifiedWidePrime 13147 2 1 [3, 7, 313] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p313,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p77946775009 : Nat.Prime 77946775009 :=
  verifiedWidePrime 77946775009 17 5 [3, 151, 409, 13147] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p151,OMA.SparsePowerPrimes.p409,OMA.Level160Primes.p13147,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p947255934635966494997 : Nat.Prime 947255934635966494997 :=
  verifiedWidePrime 947255934635966494997 2 2 [157, 19351273, 77946775009] (by decide) (by decide)
    ⟨OMA.SparsePowerPrimes.p157,OMA.Level160Primes.p19351273,OMA.Level160Primes.p77946775009,True.intro⟩ (by decide +kernel) (by decide +kernel)

theorem p10078762476934897715454516788797 : Nat.Prime 10078762476934897715454516788797 :=
  verifiedWidePrime 10078762476934897715454516788797 2 2 [3, 3, 3, 13, 41, 184837, 947255934635966494997] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p41,OMA.Level160Primes.p184837,OMA.Level160Primes.p947255934635966494997,True.intro⟩ (by decide +kernel) (by decide +kernel)

end OMA.Level160Primes

#print axioms OMA.Level160Primes.p10078762476934897715454516788797
