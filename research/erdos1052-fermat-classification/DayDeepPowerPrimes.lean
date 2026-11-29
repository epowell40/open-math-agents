import DaySparsePowerPrimes
namespace OMA.DeepPowerPrimes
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
theorem p264811 : Nat.Prime 264811 :=
  verifiedPrime 264811 3 [2, 3, 5, 7, 13, 97] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
theorem p1598335132922881 : Nat.Prime 1598335132922881 :=
  verifiedPrime 1598335132922881 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 139, 257, 264811] (by decide) (by decide)
    ⟨OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p2,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p139,OMA.FermatPathPrimes.p257,OMA.DeepPowerPrimes.p264811,True.intro⟩ (by decide +kernel) (by decide +kernel)
end OMA.DeepPowerPrimes
#print axioms OMA.DeepPowerPrimes.p1598335132922881
