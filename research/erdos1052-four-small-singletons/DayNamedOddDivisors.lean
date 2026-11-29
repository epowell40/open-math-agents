import DayActualDenominators
import DaySparseMultiplier

/-! Odd multipliers excluded for the three lowest Fermat levels. -/
namespace OMA.FermatPaths.NamedDivisors
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000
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
private theorem prime2113 : Nat.Prime 2113 := verifiedWidePrime 2113 5 6 [3, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime8707 : Nat.Prime 8707 := verifiedWidePrime 8707 5 1 [3, 1451] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p1451,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2931542417 : Nat.Prime 2931542417 := verifiedWidePrime 2931542417 3 4 [11, 1913, 8707] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.SevenMultPrimes.p1913,prime8707,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := verifiedWidePrime 291280009243618888211558641 17 4 [3, 5, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p89,OMA.FermatPathPrimes.p353,OMA.FermatPathPrimes.p397,OMA.SparsePowerPrimes.p683,prime2113,prime2931542417,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime729713 : Nat.Prime 729713 := verifiedWidePrime 729713 3 4 [59, 773] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p59,OMA.WidePathPrimes.p773,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime193859 : Nat.Prime 193859 := verifiedWidePrime 193859 2 1 [7, 61, 227] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p61,OMA.SparsePowerPrimes.p227,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2512412641 : Nat.Prime 2512412641 := verifiedWidePrime 2512412641 13 5 [3, 3, 3, 3, 5, 193859] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,prime193859,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime135667172247150443 : Nat.Prime 135667172247150443 := verifiedWidePrime 135667172247150443 2 1 [37, 729713, 2512412641] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p37,prime729713,prime2512412641,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3511 : Nat.Prime 3511 := verifiedWidePrime 3511 7 1 [3, 3, 3, 5, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime266837 : Nat.Prime 266837 := verifiedWidePrime 266837 2 2 [19, 3511] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,prime3511,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3855260977 : Nat.Prime 3855260977 := verifiedWidePrime 3855260977 5 4 [3, 7, 43, 266837] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p43,prime266837,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3727 : Nat.Prime 3727 := verifiedWidePrime 3727 3 1 [3, 3, 3, 3, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1459 : Nat.Prime 1459 := verifiedWidePrime 1459 3 1 [3, 3, 3, 3, 3, 3] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1198107457 : Nat.Prime 1198107457 := verifiedWidePrime 1198107457 5 6 [3, 7, 13, 47, 1459] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p47,prime1459,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime599053729 : Nat.Prime 599053729 := verifiedWidePrime 599053729 11 5 [3, 7, 13, 47, 1459] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p47,prime1459,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4057 : Nat.Prime 4057 := verifiedWidePrime 4057 5 3 [3, 13, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1692645313 : Nat.Prime 1692645313 := verifiedWidePrime 1692645313 11 6 [3, 41, 53, 4057] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.FermatPathPrimes.p53,prime4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime846322657 : Nat.Prime 846322657 := verifiedWidePrime 846322657 5 5 [3, 41, 53, 4057] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.FermatPathPrimes.p53,prime4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime423161329 : Nat.Prime 423161329 := verifiedWidePrime 423161329 11 4 [3, 41, 53, 4057] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.FermatPathPrimes.p53,prime4057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2347 : Nat.Prime 2347 := verifiedWidePrime 2347 3 1 [3, 17, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6679 : Nat.Prime 6679 := verifiedWidePrime 6679 7 1 [3, 3, 7, 53] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime26717 : Nat.Prime 26717 := verifiedWidePrime 26717 2 2 [6679] (by decide) (by decide) ⟨prime6679,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9973 : Nat.Prime 9973 := verifiedWidePrime 9973 11 2 [3, 3, 277] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p277,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1416167 : Nat.Prime 1416167 := verifiedWidePrime 1416167 5 1 [71, 9973] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p71,prime9973,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime19602880710043505617 : Nat.Prime 19602880710043505617 := verifiedWidePrime 19602880710043505617 11 4 [3, 3, 3, 7, 73, 2347, 26717, 1416167] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p73,prime2347,prime26717,prime1416167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25507121 : Nat.Prime 25507121 := verifiedWidePrime 25507121 3 4 [5, 19, 97, 173] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p173,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25301 : Nat.Prime 25301 := verifiedWidePrime 25301 3 2 [5, 5, 11, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime383 : Nat.Prime 383 := by norm_num
private theorem prime31393 : Nat.Prime 31393 := verifiedWidePrime 31393 5 5 [3, 3, 109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7829 : Nat.Prime 7829 := verifiedWidePrime 7829 2 2 [19, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1831987 : Nat.Prime 1831987 := verifiedWidePrime 1831987 3 1 [3, 3, 13, 7829] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,prime7829,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime813402229 : Nat.Prime 813402229 := verifiedWidePrime 813402229 6 2 [3, 37, 1831987] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,prime1831987,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2523228945996153559 : Nat.Prime 2523228945996153559 := verifiedWidePrime 2523228945996153559 3 1 [3, 43, 383, 31393, 813402229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,prime383,prime31393,prime813402229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := verifiedWidePrime 4126631533969610752526181761 3 7 [5, 101, 25301, 2523228945996153559] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p101,prime25301,prime2523228945996153559,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime877169 : Nat.Prime 877169 := verifiedWidePrime 877169 3 4 [73, 751] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p73,OMA.SparsePowerPrimes.p751,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime85962563 : Nat.Prime 85962563 := verifiedWidePrime 85962563 2 1 [7, 7, 877169] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,prime877169,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3094652269 : Nat.Prime 3094652269 := verifiedWidePrime 3094652269 2 2 [3, 3, 85962563] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime85962563,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime86650263533 : Nat.Prime 86650263533 := verifiedWidePrime 86650263533 2 2 [7, 3094652269] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,prime3094652269,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1271332666556177 : Nat.Prime 1271332666556177 := verifiedWidePrime 1271332666556177 3 4 [7, 131, 86650263533] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p131,prime86650263533,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1453 : Nat.Prime 1453 := verifiedWidePrime 1453 2 2 [3, 11, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5813 : Nat.Prime 5813 := verifiedWidePrime 5813 2 2 [1453] (by decide) (by decide) ⟨prime1453,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime38226289 : Nat.Prime 38226289 := verifiedWidePrime 38226289 7 4 [3, 137, 5813] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p137,prime5813,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime482851777 : Nat.Prime 482851777 := verifiedWidePrime 482851777 13 6 [3, 11, 37, 37, 167] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime241425889 : Nat.Prime 241425889 := verifiedWidePrime 241425889 7 5 [3, 11, 37, 37, 167] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p167,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1259 : Nat.Prime 1259 := verifiedWidePrime 1259 2 1 [17, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6035647 : Nat.Prime 6035647 := verifiedWidePrime 6035647 3 1 [3, 17, 47, 1259] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p47,prime1259,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime24142589 : Nat.Prime 24142589 := verifiedWidePrime 24142589 2 2 [6035647] (by decide) (by decide) ⟨prime6035647,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5641 : Nat.Prime 5641 := verifiedWidePrime 5641 14 3 [3, 5, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime827467009 : Nat.Prime 827467009 := verifiedWidePrime 827467009 7 8 [3, 191, 5641] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p191,prime5641,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4867453 : Nat.Prime 4867453 := verifiedWidePrime 4867453 5 2 [3, 3, 3, 3, 83, 181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p83,OMA.FermatPathPrimes.p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2433727 : Nat.Prime 2433727 := verifiedWidePrime 2433727 3 1 [3, 3, 3, 3, 83, 181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p83,OMA.FermatPathPrimes.p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3607 : Nat.Prime 3607 := verifiedWidePrime 3607 5 1 [3, 601] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p601,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime129749 : Nat.Prime 129749 := verifiedWidePrime 129749 2 2 [163, 199] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p163,OMA.FermatPathPrimes.p199,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime43464340002838801 : Nat.Prime 43464340002838801 := verifiedWidePrime 43464340002838801 13 4 [3, 5, 5, 193, 401, 3607, 129749] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p193,OMA.SparsePowerPrimes.p401,prime3607,prime129749,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6803 : Nat.Prime 6803 := verifiedWidePrime 6803 2 1 [19, 179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3994121 : Nat.Prime 3994121 := verifiedWidePrime 3994121 3 3 [5, 13, 7681] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.SparsePowerPrimes.p7681,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime79882421 : Nat.Prime 79882421 := verifiedWidePrime 79882421 2 2 [5, 3994121] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,prime3994121,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime701037741981271 : Nat.Prime 701037741981271 := verifiedWidePrime 701037741981271 12 1 [3, 5, 43, 6803, 79882421] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p43,prime6803,prime79882421,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime821 : Nat.Prime 821 := verifiedWidePrime 821 2 2 [5, 41] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime305413 : Nat.Prime 305413 := verifiedWidePrime 305413 2 2 [3, 31, 821] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,prime821,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime19571 : Nat.Prime 19571 := verifiedWidePrime 19571 2 1 [5, 19, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime139736941 : Nat.Prime 139736941 := verifiedWidePrime 139736941 14 2 [3, 5, 7, 17, 19571] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,prime19571,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7464731 : Nat.Prime 7464731 := verifiedWidePrime 7464731 6 1 [5, 7, 13, 13, 631] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,OMA.SparsePowerPrimes.p631,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime92227 : Nat.Prime 92227 := verifiedWidePrime 92227 3 1 [3, 19, 809] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p809,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime553363 : Nat.Prime 553363 := verifiedWidePrime 553363 2 1 [3, 92227] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime92227,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9029723185611659 : Nat.Prime 9029723185611659 := verifiedWidePrime 9029723185611659 2 1 [1093, 7464731, 553363] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p1093,prime7464731,prime553363,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime8214796852906477415899530941807101361 : Nat.Prime 8214796852906477415899530941807101361 := verifiedWidePrime 8214796852906477415899530941807101361 3 4 [5, 13, 103, 199, 305413, 139736941, 9029723185611659] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p103,OMA.FermatPathPrimes.p199,prime305413,prime139736941,prime9029723185611659,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime91185761 : Nat.Prime 91185761 := verifiedWidePrime 91185761 17 5 [5, 37, 73, 211] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p37,OMA.FermatPathPrimes.p73,OMA.SparsePowerPrimes.p211,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime12809 : Nat.Prime 12809 := verifiedWidePrime 12809 3 3 [1601] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p1601,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1628638733 : Nat.Prime 1628638733 := verifiedWidePrime 1628638733 2 2 [7, 19, 239, 12809] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,OMA.SparsePowerPrimes.p239,prime12809,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3257277467 : Nat.Prime 3257277467 := verifiedWidePrime 3257277467 2 1 [1628638733] (by decide) (by decide) ⟨prime1628638733,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime24060283912401409 : Nat.Prime 24060283912401409 := verifiedWidePrime 24060283912401409 19 9 [3, 3, 7, 229, 3257277467] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p229,prime3257277467,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime34487 : Nat.Prime 34487 := verifiedWidePrime 34487 5 1 [43, 401] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p43,OMA.SparsePowerPrimes.p401,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime27934471 : Nat.Prime 27934471 := verifiedWidePrime 27934471 6 1 [3, 3, 3, 3, 5, 34487] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,prime34487,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime101178653963 : Nat.Prime 101178653963 := verifiedWidePrime 101178653963 2 1 [1811, 27934471] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p1811,prime27934471,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2406028391240141 : Nat.Prime 2406028391240141 := verifiedWidePrime 2406028391240141 2 2 [5, 29, 41, 101178653963] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p41,prime101178653963,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime182639 : Nat.Prime 182639 := verifiedWidePrime 182639 7 1 [53, 1723] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p53,OMA.FermatPathPrimes.p1723,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime765459043457 : Nat.Prime 765459043457 := verifiedWidePrime 765459043457 3 7 [137, 239, 182639] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p137,OMA.SparsePowerPrimes.p239,prime182639,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1307 : Nat.Prime 1307 := verifiedWidePrime 1307 2 1 [653] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p653,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime415627 : Nat.Prime 415627 := verifiedWidePrime 415627 2 1 [3, 53, 1307] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p53,prime1307,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1602657713 : Nat.Prime 1602657713 := verifiedWidePrime 1602657713 3 4 [241, 415627] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p241,prime415627,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime733 : Nat.Prime 733 := verifiedWidePrime 733 6 2 [3, 61] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime510073 : Nat.Prime 510073 := verifiedWidePrime 510073 5 3 [3, 53, 401] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p53,OMA.SparsePowerPrimes.p401,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime58217 : Nat.Prime 58217 := verifiedWidePrime 58217 3 3 [19, 383] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,prime383,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime349303 : Nat.Prime 349303 := verifiedWidePrime 349303 3 1 [3, 58217] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime58217,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2685107860437307121 : Nat.Prime 2685107860437307121 := verifiedWidePrime 2685107860437307121 7 4 [5, 257, 733, 510073, 349303] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p257,prime733,prime510073,prime349303,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime115903 : Nat.Prime 115903 := verifiedWidePrime 115903 3 1 [3, 3, 47, 137] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime22253377 : Nat.Prime 22253377 := verifiedWidePrime 22253377 5 6 [3, 115903] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime115903,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := verifiedWidePrime 9864985215783886392970452961 22 5 [3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p193,OMA.FermatPathPrimes.p241,OMA.SevenMultPrimes.p673,OMA.SparsePowerPrimes.p65537,prime22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := verifiedWidePrime 19729970431567772785940905921 22 6 [3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p193,OMA.FermatPathPrimes.p241,OMA.SevenMultPrimes.p673,OMA.SparsePowerPrimes.p65537,prime22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := verifiedWidePrime 39459940863135545571881811841 23 7 [3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p193,OMA.FermatPathPrimes.p241,OMA.SevenMultPrimes.p673,OMA.SparsePowerPrimes.p65537,prime22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := verifiedWidePrime 78919881726271091143763623681 47 8 [3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p193,OMA.FermatPathPrimes.p241,OMA.SevenMultPrimes.p673,OMA.SparsePowerPrimes.p65537,prime22253377,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime18457 : Nat.Prime 18457 := verifiedWidePrime 18457 5 3 [3, 769] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p769,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3299941 : Nat.Prime 3299941 := verifiedWidePrime 3299941 2 2 [3, 3, 3, 3, 3, 5, 7, 97] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime43717618369 : Nat.Prime 43717618369 := verifiedWidePrime 43717618369 7 6 [3, 3, 23, 3299941] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,prime3299941,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime14347 : Nat.Prime 14347 := verifiedWidePrime 14347 3 1 [3, 3, 797] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p797,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime260541521 : Nat.Prime 260541521 := verifiedWidePrime 260541521 3 4 [5, 227, 14347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p227,prime14347,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime70313 : Nat.Prime 70313 := verifiedWidePrime 70313 3 3 [11, 17, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime140627 : Nat.Prime 140627 := verifiedWidePrime 140627 2 1 [70313] (by decide) (by decide) ⟨prime70313,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime12239719573537 : Nat.Prime 12239719573537 := verifiedWidePrime 12239719573537 5 5 [3, 3, 3, 3, 3, 3, 7, 13, 41, 140627] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p41,prime140627,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime69439 : Nat.Prime 69439 := verifiedWidePrime 69439 3 1 [3, 71, 163] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,OMA.FermatPathPrimes.p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime41771 : Nat.Prime 41771 := verifiedWidePrime 41771 2 1 [5, 4177] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SevenMultPrimes.p4177,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1071241 : Nat.Prime 1071241 := verifiedWidePrime 1071241 7 3 [3, 5, 79, 113] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p79,OMA.FermatPathPrimes.p113,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime231388057 : Nat.Prime 231388057 := verifiedWidePrime 231388057 5 3 [3, 3, 3, 1071241] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime1071241,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25342605037666235678081 : Nat.Prime 25342605037666235678081 := verifiedWidePrime 25342605037666235678081 3 7 [5, 59, 69439, 41771, 231388057] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p59,prime69439,prime41771,prime231388057,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime522827 : Nat.Prime 522827 := verifiedWidePrime 522827 2 1 [73, 3581] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p3581,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime14254355329 : Nat.Prime 14254355329 := verifiedWidePrime 14254355329 13 7 [3, 71, 522827] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,prime522827,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime887 : Nat.Prime 887 := verifiedWidePrime 887 5 1 [443] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p443,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime209333 : Nat.Prime 209333 := verifiedWidePrime 209333 2 2 [59, 887] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p59,prime887,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2643581 : Nat.Prime 2643581 := verifiedWidePrime 2643581 2 2 [5, 131, 1009] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p131,OMA.SparsePowerPrimes.p1009,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime31722973 : Nat.Prime 31722973 := verifiedWidePrime 31722973 5 2 [3, 2643581] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime2643581,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime32871186029052837857 : Nat.Prime 32871186029052837857 := verifiedWidePrime 32871186029052837857 3 5 [13, 73, 163, 209333, 31722973] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p163,prime209333,prime31722973,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime43441 : Nat.Prime 43441 := verifiedWidePrime 43441 11 4 [3, 5, 181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime286297736737 : Nat.Prime 286297736737 := verifiedWidePrime 286297736737 7 5 [3, 11, 79, 79, 43441] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p79,OMA.FermatPathPrimes.p79,prime43441,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime59113 : Nat.Prime 59113 := verifiedWidePrime 59113 7 3 [3, 3, 821] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime821,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime93139 : Nat.Prime 93139 := verifiedWidePrime 93139 2 1 [3, 19, 19, 43] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4523 : Nat.Prime 4523 := verifiedWidePrime 4523 5 1 [7, 17, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime244243 : Nat.Prime 244243 := verifiedWidePrime 244243 2 1 [3, 3, 3, 4523] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime4523,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime11011451413 : Nat.Prime 11011451413 := verifiedWidePrime 11011451413 11 2 [3, 13, 17, 17, 244243] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p17,prime244243,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2607359 : Nat.Prime 2607359 := verifiedWidePrime 2607359 29 1 [13, 17, 17, 347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p347,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5791 : Nat.Prime 5791 := verifiedWidePrime 5791 6 1 [3, 5, 193] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p193,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime92657 : Nat.Prime 92657 := verifiedWidePrime 92657 3 4 [5791] (by decide) (by decide) ⟨prime5791,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime15751691 : Nat.Prime 15751691 := verifiedWidePrime 15751691 2 1 [5, 17, 92657] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,prime92657,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3508428556083287152033 : Nat.Prime 3508428556083287152033 := verifiedWidePrime 3508428556083287152033 5 5 [3, 71, 83, 151, 2607359, 15751691] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,OMA.FermatPathPrimes.p83,OMA.FermatPathPrimes.p151,prime2607359,prime15751691,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2741 : Nat.Prime 2741 := verifiedWidePrime 2741 2 2 [5, 137] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5483 : Nat.Prime 5483 := verifiedWidePrime 5483 2 1 [2741] (by decide) (by decide) ⟨prime2741,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime603131 : Nat.Prime 603131 := verifiedWidePrime 603131 2 1 [5, 11, 5483] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,prime5483,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime12062621 : Nat.Prime 12062621 := verifiedWidePrime 12062621 2 2 [5, 603131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,prime603131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1433 : Nat.Prime 1433 := verifiedWidePrime 1433 3 3 [179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2687 : Nat.Prime 2687 := verifiedWidePrime 2687 5 1 [17, 79] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p79,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1381 : Nat.Prime 1381 := verifiedWidePrime 1381 2 2 [3, 5, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime356299 : Nat.Prime 356299 := verifiedWidePrime 356299 2 1 [3, 43, 1381] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,prime1381,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4443181 : Nat.Prime 4443181 := verifiedWidePrime 4443181 10 2 [3, 5, 7, 71, 149] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p71,OMA.FermatPathPrimes.p149,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime33137243899 : Nat.Prime 33137243899 := verifiedWidePrime 33137243899 2 1 [3, 11, 113, 4443181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p113,prime4443181,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := verifiedWidePrime 17547835073985096343806660481 11 7 [3, 3, 5, 109, 881, 2687, 356299, 33137243899] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p109,OMA.FermatPathPrimes.p881,prime2687,prime356299,prime33137243899,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4032409 : Nat.Prime 4032409 := verifiedWidePrime 4032409 7 3 [3, 19, 37, 239] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p37,OMA.SparsePowerPrimes.p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime131101681409 : Nat.Prime 131101681409 := verifiedWidePrime 131101681409 3 8 [127, 4032409] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p127,prime4032409,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime757 : Nat.Prime 757 := verifiedWidePrime 757 2 2 [3, 3, 3, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime457229 : Nat.Prime 457229 := verifiedWidePrime 457229 2 2 [151, 757] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p151,prime757,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime457024161409 : Nat.Prime 457024161409 := verifiedWidePrime 457024161409 11 7 [3, 19, 137, 457229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p137,prime457229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime38219 : Nat.Prime 38219 := verifiedWidePrime 38219 2 1 [97, 197] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime17504303 : Nat.Prime 17504303 := verifiedWidePrime 17504303 5 1 [229, 38219] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p229,prime38219,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime934309676929 : Nat.Prime 934309676929 := verifiedWidePrime 934309676929 11 7 [3, 139, 17504303] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p139,prime17504303,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25889 : Nat.Prime 25889 := verifiedWidePrime 25889 3 5 [809] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p809,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6967 : Nat.Prime 6967 := verifiedWidePrime 6967 5 1 [3, 3, 3, 3, 43] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime360737327 : Nat.Prime 360737327 := verifiedWidePrime 360737327 5 1 [25889, 6967] (by decide) (by decide) ⟨prime25889,prime6967,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime286314449 : Nat.Prime 286314449 := verifiedWidePrime 286314449 3 4 [7, 7, 7, 7, 29, 257] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime17599749180031 : Nat.Prime 17599749180031 := verifiedWidePrime 17599749180031 3 1 [3, 3, 5, 683, 286314449] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p683,prime286314449,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime127686990171183173306497 : Nat.Prime 127686990171183173306497 := verifiedWidePrime 127686990171183173306497 5 7 [3, 3, 3, 73, 149, 193, 17599749180031] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p149,OMA.FermatPathPrimes.p193,prime17599749180031,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5261 : Nat.Prime 5261 := verifiedWidePrime 5261 2 2 [5, 263] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p263,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime42089 : Nat.Prime 42089 := verifiedWidePrime 42089 3 3 [5261] (by decide) (by decide) ⟨prime5261,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3094873 : Nat.Prime 3094873 := verifiedWidePrime 3094873 7 3 [3, 11, 19, 617] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p617,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime222830857 : Nat.Prime 222830857 := verifiedWidePrime 222830857 5 3 [3, 3, 3094873] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime3094873,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime13369851421 : Nat.Prime 13369851421 := verifiedWidePrime 13369851421 6 2 [3, 5, 222830857] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,prime222830857,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1443943953469 : Nat.Prime 1443943953469 := verifiedWidePrime 1443943953469 2 2 [3, 3, 3, 13369851421] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime13369851421,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime11060896584475326863 : Nat.Prime 11060896584475326863 := verifiedWidePrime 11060896584475326863 5 1 [7, 13, 42089, 1443943953469] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,prime42089,prime1443943953469,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4911038083507045127173 : Nat.Prime 4911038083507045127173 := verifiedWidePrime 4911038083507045127173 2 2 [3, 37, 11060896584475326863] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p37,prime11060896584475326863,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime255373980342366346612993 : Nat.Prime 255373980342366346612993 := verifiedWidePrime 255373980342366346612993 5 8 [3, 3, 3, 73, 149, 193, 17599749180031] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p149,OMA.FermatPathPrimes.p193,prime17599749180031,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime677 : Nat.Prime 677 := by norm_num
private theorem prime5737 : Nat.Prime 5737 := verifiedWidePrime 5737 5 3 [3, 239] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime173624569 : Nat.Prime 173624569 := verifiedWidePrime 173624569 7 3 [3, 13, 97, 5737] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p97,prime5737,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime35790914947 : Nat.Prime 35790914947 := verifiedWidePrime 35790914947 2 1 [3, 17, 53, 431, 15361] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p53,OMA.FermatPathPrimes.p431,OMA.SparsePowerPrimes.p15361,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 := verifiedWidePrime 53058511043237064262021661839681 19 6 [3, 3, 3, 5, 7, 151, 677, 1381, 173624569, 35790914947] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p151,prime677,prime1381,prime173624569,prime35790914947,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2281 : Nat.Prime 2281 := verifiedWidePrime 2281 7 3 [3, 5, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime609912029 : Nat.Prime 609912029 := verifiedWidePrime 609912029 2 2 [11, 59, 103, 2281] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p59,OMA.FermatPathPrimes.p103,prime2281,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime907 : Nat.Prime 907 := verifiedWidePrime 907 2 1 [3, 151] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime20897 : Nat.Prime 20897 := verifiedWidePrime 20897 3 5 [653] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p653,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime21341 : Nat.Prime 21341 := verifiedWidePrime 21341 2 2 [5, 11, 97] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2024020769633129857 : Nat.Prime 2024020769633129857 := verifiedWidePrime 2024020769633129857 5 7 [3, 83, 157, 907, 20897, 21341] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p83,OMA.SparsePowerPrimes.p157,prime907,prime20897,prime21341,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime30013 : Nat.Prime 30013 := verifiedWidePrime 30013 2 2 [3, 41, 61] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p41,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime59005559 : Nat.Prime 59005559 := verifiedWidePrime 59005559 7 1 [983, 30013] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p983,prime30013,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime439827436787 : Nat.Prime 439827436787 := verifiedWidePrime 439827436787 2 1 [3727, 59005559] (by decide) (by decide) ⟨prime3727,prime59005559,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6059942424051287 : Nat.Prime 6059942424051287 := verifiedWidePrime 6059942424051287 5 1 [83, 83, 439827436787] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p83,OMA.FermatPathPrimes.p83,prime439827436787,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime46811 : Nat.Prime 46811 := verifiedWidePrime 46811 2 1 [5, 31, 151] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7798338113 : Nat.Prime 7798338113 := verifiedWidePrime 7798338113 3 6 [19, 137, 46811] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p137,prime46811,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4362569 : Nat.Prime 4362569 := verifiedWidePrime 4362569 3 3 [7, 7, 31, 359] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p359,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime8725139 : Nat.Prime 8725139 := verifiedWidePrime 8725139 2 1 [4362569] (by decide) (by decide) ⟨prime4362569,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime51897126773 : Nat.Prime 51897126773 := verifiedWidePrime 51897126773 2 2 [1487, 8725139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p1487,prime8725139,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime76392570609857 : Nat.Prime 76392570609857 := verifiedWidePrime 76392570609857 3 6 [23, 51897126773] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,prime51897126773,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5039 : Nat.Prime 5039 := verifiedWidePrime 5039 11 1 [11, 229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime10079 : Nat.Prime 10079 := verifiedWidePrime 10079 11 1 [5039] (by decide) (by decide) ⟨prime5039,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime748264961 : Nat.Prime 748264961 := verifiedWidePrime 748264961 3 9 [5, 29, 10079] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,prime10079,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime47402561 : Nat.Prime 47402561 := verifiedWidePrime 47402561 11 6 [5, 41, 3613] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,OMA.SevenMultPrimes.p3613,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime77243 : Nat.Prime 77243 := verifiedWidePrime 77243 2 1 [11, 3511] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,prime3511,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime463459 : Nat.Prime 463459 := verifiedWidePrime 463459 2 1 [3, 77243] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime77243,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime528209783809 : Nat.Prime 528209783809 := verifiedWidePrime 528209783809 13 10 [3, 7, 53, 463459] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p53,prime463459,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime6737 : Nat.Prime 6737 := verifiedWidePrime 6737 3 4 [421] (by decide) (by decide) ⟨prime421,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime35908211 : Nat.Prime 35908211 := verifiedWidePrime 35908211 6 1 [5, 13, 41, 6737] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p41,prime6737,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7717 : Nat.Prime 7717 := verifiedWidePrime 7717 2 2 [3, 643] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p643,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime361526017 : Nat.Prime 361526017 := verifiedWidePrime 361526017 5 8 [3, 61, 7717] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p61,prime7717,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6359609 : Nat.Prime 6359609 := verifiedWidePrime 6359609 3 3 [163, 4877] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p163,OMA.FermatPathPrimes.p4877,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1213 : Nat.Prime 1213 := verifiedWidePrime 1213 2 2 [3, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1279 : Nat.Prime 1279 := verifiedWidePrime 1279 3 1 [3, 3, 71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime13176259 : Nat.Prime 13176259 := verifiedWidePrime 13176259 2 1 [3, 17, 101, 1279] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p101,prime1279,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime10267 : Nat.Prime 10267 := verifiedWidePrime 10267 2 1 [3, 29, 59] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime114928799 : Nat.Prime 114928799 := verifiedWidePrime 114928799 13 1 [29, 193, 10267] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p193,prime10267,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4367294363 : Nat.Prime 4367294363 := verifiedWidePrime 4367294363 2 1 [19, 114928799] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,prime114928799,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime12703891529216757801023 : Nat.Prime 12703891529216757801023 := verifiedWidePrime 12703891529216757801023 5 1 [7, 13, 1213, 13176259, 4367294363] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,prime1213,prime13176259,prime4367294363,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime224195258556450368481881179073504833 : Nat.Prime 224195258556450368481881179073504833 := verifiedWidePrime 224195258556450368481881179073504833 7 6 [3, 97, 149, 6359609, 12703891529216757801023] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p97,OMA.FermatPathPrimes.p149,prime6359609,prime12703891529216757801023,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9168689293924594269435012699390053650369 : Nat.Prime 9168689293924594269435012699390053650369 := verifiedWidePrime 9168689293924594269435012699390053650369 29 6 [3, 3, 71, 224195258556450368481881179073504833] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p71,prime224195258556450368481881179073504833,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7243 : Nat.Prime 7243 := verifiedWidePrime 7243 2 1 [3, 17, 71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime93427 : Nat.Prime 93427 := verifiedWidePrime 93427 2 1 [3, 23, 677] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,prime677,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime51817 : Nat.Prime 51817 := verifiedWidePrime 51817 10 3 [3, 17, 127] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p127,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime207269 : Nat.Prime 207269 := verifiedWidePrime 207269 2 2 [51817] (by decide) (by decide) ⟨prime51817,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime8705299 : Nat.Prime 8705299 := verifiedWidePrime 8705299 7 1 [3, 7, 207269] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,prime207269,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime477685305307595397511 : Nat.Prime 477685305307595397511 := verifiedWidePrime 477685305307595397511 3 1 [3, 3, 5, 17, 53, 7243, 93427, 8705299] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p53,prime7243,prime93427,prime8705299,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime73464178473865711374011713 : Nat.Prime 73464178473865711374011713 := verifiedWidePrime 73464178473865711374011713 5 6 [3, 3, 3, 89, 477685305307595397511] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p89,prime477685305307595397511,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime61681 : Nat.Prime 61681 := verifiedWidePrime 61681 29 4 [3, 5, 257] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime30841 : Nat.Prime 30841 := verifiedWidePrime 30841 7 3 [3, 5, 257] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p257,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2203 : Nat.Prime 2203 := verifiedWidePrime 2203 5 1 [3, 367] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p367,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime15790321 : Nat.Prime 15790321 := verifiedWidePrime 15790321 19 4 [3, 3, 5, 7, 13, 241] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p241,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1361 : Nat.Prime 1361 := verifiedWidePrime 1361 3 4 [5, 17] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime858001 : Nat.Prime 858001 := verifiedWidePrime 858001 17 4 [3, 5, 5, 5, 11, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime354689 : Nat.Prime 354689 := verifiedWidePrime 354689 3 7 [17, 163] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime290657 : Nat.Prime 290657 := verifiedWidePrime 290657 3 5 [31, 293] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p31,OMA.SevenMultPrimes.p293,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime13121 : Nat.Prime 13121 := verifiedWidePrime 13121 7 6 [5, 41] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p41,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1889 : Nat.Prime 1889 := verifiedWidePrime 1889 3 5 [59] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p59,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime75041 : Nat.Prime 75041 := verifiedWidePrime 75041 3 5 [5, 7, 67] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p67,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2273 : Nat.Prime 2273 := verifiedWidePrime 2273 3 5 [71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime787 : Nat.Prime 787 := verifiedWidePrime 787 2 1 [3, 131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime994769 : Nat.Prime 994769 := verifiedWidePrime 994769 3 4 [79, 787] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p79,prime787,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime11953 : Nat.Prime 11953 := verifiedWidePrime 11953 5 4 [3, 3, 83] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime454849 : Nat.Prime 454849 := verifiedWidePrime 454849 7 6 [3, 23, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2459 : Nat.Prime 2459 := verifiedWidePrime 2459 2 1 [1229] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p1229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4209809 : Nat.Prime 4209809 := verifiedWidePrime 4209809 3 4 [107, 2459] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p107,prime2459,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime598193 : Nat.Prime 598193 := verifiedWidePrime 598193 5 4 [7, 7, 7, 109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9041 : Nat.Prime 9041 := verifiedWidePrime 9041 3 4 [5, 113] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p113,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3108961 : Nat.Prime 3108961 := verifiedWidePrime 3108961 19 5 [3, 3, 5, 17, 127] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p127,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime42013 : Nat.Prime 42013 := verifiedWidePrime 42013 6 2 [3, 3, 3, 389] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.SevenMultPrimes.p389,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3001 : Nat.Prime 3001 := verifiedWidePrime 3001 14 3 [3, 5, 5, 5] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6673 : Nat.Prime 6673 := verifiedWidePrime 6673 5 4 [3, 139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p139,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7537 : Nat.Prime 7537 := verifiedWidePrime 7537 7 4 [3, 157] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3769 : Nat.Prime 3769 := verifiedWidePrime 3769 7 3 [3, 157] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2609 : Nat.Prime 2609 := verifiedWidePrime 2609 3 4 [163] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime94513 : Nat.Prime 94513 := verifiedWidePrime 94513 5 4 [3, 11, 179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2897 : Nat.Prime 2897 := verifiedWidePrime 2897 3 4 [181] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p181,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime72497 : Nat.Prime 72497 := verifiedWidePrime 72497 5 4 [23, 197] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,OMA.FermatPathPrimes.p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1391521 : Nat.Prime 1391521 := verifiedWidePrime 1391521 7 5 [3, 5, 13, 223] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p223,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3329 : Nat.Prime 3329 := verifiedWidePrime 3329 3 8 [13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime83537 : Nat.Prime 83537 := verifiedWidePrime 83537 3 4 [23, 227] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p23,OMA.SparsePowerPrimes.p227,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime74561 : Nat.Prime 74561 := verifiedWidePrime 74561 3 6 [5, 233] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p233,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4278255361 : Nat.Prime 4278255361 := verifiedWidePrime 4278255361 23 8 [3, 5, 17, 65537] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p65537,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2139127681 : Nat.Prime 2139127681 := verifiedWidePrime 2139127681 14 7 [3, 5, 17, 65537] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.SparsePowerPrimes.p65537,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime75641 : Nat.Prime 75641 := verifiedWidePrime 75641 3 3 [5, 31, 61] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime10589741 : Nat.Prime 10589741 := verifiedWidePrime 10589741 2 2 [5, 7, 75641] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,prime75641,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5153 : Nat.Prime 5153 := verifiedWidePrime 5153 5 5 [7, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime229153 : Nat.Prime 229153 := verifiedWidePrime 229153 15 5 [3, 7, 11, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime114577 : Nat.Prime 114577 := verifiedWidePrime 114577 15 4 [3, 7, 11, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime383521 : Nat.Prime 383521 := verifiedWidePrime 383521 11 5 [3, 5, 17, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1697 : Nat.Prime 1697 := verifiedWidePrime 1697 3 5 [53] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p53,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime27361 : Nat.Prime 27361 := verifiedWidePrime 27361 7 5 [3, 3, 5, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime13681 : Nat.Prime 13681 := verifiedWidePrime 13681 22 4 [3, 3, 5, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6841 : Nat.Prime 6841 := verifiedWidePrime 6841 22 3 [3, 3, 5, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime929 : Nat.Prime 929 := verifiedWidePrime 929 3 5 [29] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime8929 : Nat.Prime 8929 := verifiedWidePrime 8929 11 5 [3, 3, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime80513 : Nat.Prime 80513 := verifiedWidePrime 80513 3 7 [17, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4129 : Nat.Prime 4129 := verifiedWidePrime 4129 13 5 [3, 43] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3308801 : Nat.Prime 3308801 := verifiedWidePrime 3308801 3 8 [5, 5, 11, 47] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p47,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4289 : Nat.Prime 4289 := verifiedWidePrime 4289 3 6 [67] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p67,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime290497 : Nat.Prime 290497 := verifiedWidePrime 290497 5 6 [3, 17, 89] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p89,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime11173 : Nat.Prime 11173 := verifiedWidePrime 11173 5 2 [3, 7, 7, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime782209 : Nat.Prime 782209 := verifiedWidePrime 782209 17 7 [3, 3, 7, 97] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime203617 : Nat.Prime 203617 := verifiedWidePrime 203617 13 5 [3, 3, 7, 101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1669 : Nat.Prime 1669 := verifiedWidePrime 1669 2 2 [3, 139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p139,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime88993 : Nat.Prime 88993 := verifiedWidePrime 88993 5 5 [3, 3, 3, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime44497 : Nat.Prime 44497 := verifiedWidePrime 44497 5 4 [3, 3, 3, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1171 : Nat.Prime 1171 := verifiedWidePrime 1171 2 1 [3, 3, 5, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1489441 : Nat.Prime 1489441 := verifiedWidePrime 1489441 11 5 [3, 5, 29, 107] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime744721 : Nat.Prime 744721 := verifiedWidePrime 744721 33 4 [3, 5, 29, 107] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,OMA.FermatPathPrimes.p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime33851 : Nat.Prime 33851 := verifiedWidePrime 33851 2 1 [5, 5, 677] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,prime677,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1211489 : Nat.Prime 1211489 := verifiedWidePrime 1211489 3 5 [17, 17, 131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime41729 : Nat.Prime 41729 := verifiedWidePrime 41729 3 8 [163] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p163,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3060929 : Nat.Prime 3060929 := verifiedWidePrime 3060929 3 6 [13, 13, 283] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p13,OMA.SparsePowerPrimes.p283,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime166081 : Nat.Prime 166081 := verifiedWidePrime 166081 19 6 [3, 5, 173] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p173,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime659 : Nat.Prime 659 := by norm_num
private theorem prime11863 : Nat.Prime 11863 := verifiedWidePrime 11863 3 1 [3, 3, 659] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,prime659,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1483 : Nat.Prime 1483 := verifiedWidePrime 1483 2 1 [3, 13, 19] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6925153 : Nat.Prime 6925153 := verifiedWidePrime 6925153 5 5 [3, 13, 31, 179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6113 : Nat.Prime 6113 := verifiedWidePrime 6113 3 5 [191] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p191,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime37057 : Nat.Prime 37057 := verifiedWidePrime 37057 5 6 [3, 193] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p193,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime94529 : Nat.Prime 94529 := verifiedWidePrime 94529 3 6 [7, 211] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p211,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime784961 : Nat.Prime 784961 := verifiedWidePrime 784961 3 6 [5, 11, 223] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p223,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime50849 : Nat.Prime 50849 := verifiedWidePrime 50849 3 5 [7, 227] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p227,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime43969 : Nat.Prime 43969 := verifiedWidePrime 43969 11 6 [3, 229] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4397 : Nat.Prime 4397 := verifiedWidePrime 4397 2 2 [7, 157] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.SparsePowerPrimes.p157,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7457 : Nat.Prime 7457 := verifiedWidePrime 7457 3 5 [233] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p233,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime7649 : Nat.Prime 7649 := verifiedWidePrime 7649 3 5 [239] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime414721 : Nat.Prime 414721 := verifiedWidePrime 414721 13 10 [3, 3, 3, 3, 5] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime5304641 : Nat.Prime 5304641 := verifiedWidePrime 5304641 3 6 [5, 11, 11, 137] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p137,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime928513 : Nat.Prime 928513 := verifiedWidePrime 928513 5 8 [3, 3, 13, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime464257 : Nat.Prime 464257 := verifiedWidePrime 464257 7 7 [3, 3, 13, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime232129 : Nat.Prime 232129 := verifiedWidePrime 232129 11 6 [3, 3, 13, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime251969 : Nat.Prime 251969 := verifiedWidePrime 251969 3 6 [31, 127] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p31,OMA.FermatPathPrimes.p127,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4087873 : Nat.Prime 4087873 := verifiedWidePrime 4087873 7 6 [3, 3, 47, 151] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p151,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime107201 : Nat.Prime 107201 := verifiedWidePrime 107201 7 6 [5, 5, 67] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p67,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4673 : Nat.Prime 4673 := verifiedWidePrime 4673 3 6 [73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime15937 : Nat.Prime 15937 := verifiedWidePrime 15937 7 6 [3, 83] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p83,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime613 : Nat.Prime 613 := by norm_num
private theorem prime155201 : Nat.Prime 155201 := verifiedWidePrime 155201 3 6 [5, 5, 97] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p97,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6977 : Nat.Prime 6977 := verifiedWidePrime 6977 3 6 [109] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p109,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime67073 : Nat.Prime 67073 := verifiedWidePrime 67073 3 9 [131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime26180929 : Nat.Prime 26180929 := verifiedWidePrime 26180929 13 6 [3, 3, 3, 109, 139] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p109,OMA.FermatPathPrimes.p139,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime9769 : Nat.Prime 9769 := verifiedWidePrime 9769 13 3 [3, 11, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2618093 : Nat.Prime 2618093 := verifiedWidePrime 2618093 2 2 [67, 9769] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p67,prime9769,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime265729 : Nat.Prime 265729 := verifiedWidePrime 265729 19 9 [3, 173] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p173,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime26573 : Nat.Prime 26573 := verifiedWidePrime 26573 2 2 [7, 13, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime366593 : Nat.Prime 366593 := verifiedWidePrime 366593 3 11 [179] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p179,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime61121 : Nat.Prime 61121 := verifiedWidePrime 61121 3 6 [5, 191] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p191,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1031 : Nat.Prime 1031 := verifiedWidePrime 1031 14 1 [5, 103] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p103,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime12998849 : Nat.Prime 12998849 := verifiedWidePrime 12998849 3 6 [197, 1031] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p197,prime1031,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime14657 : Nat.Prime 14657 := verifiedWidePrime 14657 3 6 [229] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p229,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1125953 : Nat.Prime 1125953 := verifiedWidePrime 1125953 3 6 [73, 241] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p73,OMA.FermatPathPrimes.p241,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime144577 : Nat.Prime 144577 := verifiedWidePrime 144577 5 6 [3, 3, 251] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p251,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime82241 : Nat.Prime 82241 := verifiedWidePrime 82241 3 6 [5, 257] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p257,True.intro⟩ (by decide +kernel) (by decide +kernel)

structure Case (n z : ℕ) extends NamedMultiplicity.Case n z where
  small : ∃p∈n.primeFactors,2<p ∧ p≠z ∧ p≤256 ∧ p%3=2

private theorem large_absent {n z q : ℕ} (C : Case n z) (qm : q∈n.primeFactors)
    (ne : q≠z) (big : 256<q) (res : q%3=2) : False := by
  obtain ⟨p,pm,pg,pz,cap,pr⟩ := C.small
  have a := simple_at C.perfect C.only pm pg pz
  have b := simple_at C.perfect C.only qm (by omega) ne
  have hit := collision C.perfect pm qm (by omega) Nat.prime_three (by decide)
    (by rw [a]; omega) (by rw [b]; omega)
  have eq := C.only 3 Nat.prime_three (by decide) hit
  have gt := C.gt
  omega

private theorem begins {n z p t d : ℕ} (C : Case n z) (level : padicValNat 2 n%(2*2^t)=2^t)
    (oddD : Odd d) (divides : d∣padicValNat 2 n) (prime : p.Prime) (gt : 2<p)
    (hit : (iterSquare p (2^d) t+1)%p=0) : p∈n.primeFactors := by
  obtain ⟨k,oddK,val⟩ := split_odd_multiplier level oddD divides
  have small : p∣(2^d)^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [iter_spec,Nat.mod_add_mod] using hit
  rw [←pow_mul] at small
  have larger : p∣2^(padicValNat 2 n)+1 := by
    rw [val,pow_mul]
    exact small.trans (by simpa using oddK.nat_add_dvd_pow_add_pow (2^(d*2^t)) 1)
  apply member C.perfect (two_member C.perfect) prime gt
  simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using larger

private theorem no2at3 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬3∣padicValNat 2 n := by
  intro dv
  have m241 := begins C level (by decide : Odd 3) dv OMA.FermatPathPrimes.p241 (by decide) (by decide +kernel)
  have s241 := simple_at C.perfect C.only m241 (by decide : 2<241) (by decide)
  exact (by decide : 11≠17) (C.only 11 OMA.FermatPathPrimes.p11 (by decide) (square C.perfect m241 OMA.FermatPathPrimes.p11 (by decide) (by rw [s241]; decide)))

private theorem no2at5 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬5∣padicValNat 2 n := by
  intro dv
  have m61681 := begins C level (by decide : Odd 5) dv prime61681 (by decide) (by decide +kernel)
  have s61681 := simple_at C.perfect C.only m61681 (by decide : 2<61681) (by decide)
  have m30841 := member C.perfect m61681 prime30841 (by decide) (by rw [s61681]; decide)
  have s30841 := simple_at C.perfect C.only m30841 (by decide : 2<30841) (by decide)
  have m2203 := member C.perfect m30841 prime2203 (by decide) (by rw [s30841]; decide)
  have s2203 := simple_at C.perfect C.only m2203 (by decide : 2<2203) (by decide)
  have m29 := member C.perfect m2203 OMA.FermatPathPrimes.p29 (by decide) (by rw [s2203]; decide)
  have s29 := simple_at C.perfect C.only m29 (by decide : 2<29) (by decide)
  have m19 := member C.perfect m2203 OMA.FermatPathPrimes.p19 (by decide) (by rw [s2203]; decide)
  have s19 := simple_at C.perfect C.only m19 (by decide : 2<19) (by decide)
  exact (by decide : 5≠17) (C.only 5 OMA.FermatPathPrimes.p5 (by decide) (collision C.perfect m29 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) (by rw [s29]; decide) (by rw [s19]; decide)))

private theorem no2at7 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬7∣padicValNat 2 n := by
  intro dv
  have m15790321 := begins C level (by decide : Odd 7) dv prime15790321 (by decide) (by decide +kernel)
  have s15790321 := simple_at C.perfect C.only m15790321 (by decide : 2<15790321) (by decide)
  have m1361 := member C.perfect m15790321 prime1361 (by decide) (by rw [s15790321]; decide)
  exact large_absent C m1361 (by decide) (by decide) (by decide)

private theorem no2at11 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬11∣padicValNat 2 n := by
  intro dv
  have m353 := begins C level (by decide : Odd 11) dv OMA.FermatPathPrimes.p353 (by decide) (by decide +kernel)
  exact large_absent C m353 (by decide) (by decide) (by decide)

private theorem no2at13 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬13∣padicValNat 2 n := by
  intro dv
  have m858001 := begins C level (by decide : Odd 13) dv prime858001 (by decide) (by decide +kernel)
  have s858001 := simple_at C.perfect C.only m858001 (by decide : 2<858001) (by decide)
  have m337 := member C.perfect m858001 OMA.SparsePowerPrimes.p337 (by decide) (by rw [s858001]; decide)
  have s337 := simple_at C.perfect C.only m337 (by decide : 2<337) (by decide)
  exact (by decide : 13≠17) (C.only 13 OMA.FermatPathPrimes.p13 (by decide) (square C.perfect m337 OMA.FermatPathPrimes.p13 (by decide) (by rw [s337]; decide)))

private theorem no2at17 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬17∣padicValNat 2 n := by
  intro dv
  have m354689 := begins C level (by decide : Odd 17) dv prime354689 (by decide) (by decide +kernel)
  exact large_absent C m354689 (by decide) (by decide) (by decide)

private theorem no2at19 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬19∣padicValNat 2 n := by
  intro dv
  have m1217 := begins C level (by decide : Odd 19) dv OMA.SparsePowerPrimes.p1217 (by decide) (by decide +kernel)
  exact large_absent C m1217 (by decide) (by decide) (by decide)

private theorem no2at23 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬23∣padicValNat 2 n := by
  intro dv
  have m291280009243618888211558641 := begins C level (by decide : Odd 23) dv prime291280009243618888211558641 (by decide) (by decide +kernel)
  have s291280009243618888211558641 := simple_at C.perfect C.only m291280009243618888211558641 (by decide : 2<291280009243618888211558641) (by decide)
  have m135667172247150443 := member C.perfect m291280009243618888211558641 prime135667172247150443 (by decide) (by rw [s291280009243618888211558641]; decide)
  exact large_absent C m135667172247150443 (by decide) (by decide) (by decide)

private theorem no2at29 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬29∣padicValNat 2 n := by
  intro dv
  have m59393 := begins C level (by decide : Odd 29) dv OMA.SparsePowerPrimes.p59393 (by decide) (by decide +kernel)
  exact large_absent C m59393 (by decide) (by decide) (by decide)

private theorem no2at31 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬31∣padicValNat 2 n := by
  intro dv
  have m290657 := begins C level (by decide : Odd 31) dv prime290657 (by decide) (by decide +kernel)
  exact large_absent C m290657 (by decide) (by decide) (by decide)

private theorem no2at41 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬41∣padicValNat 2 n := by
  intro dv
  have m13121 := begins C level (by decide : Odd 41) dv prime13121 (by decide) (by decide +kernel)
  exact large_absent C m13121 (by decide) (by decide) (by decide)

private theorem no2at43 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬43∣padicValNat 2 n := by
  intro dv
  have m3855260977 := begins C level (by decide : Odd 43) dv prime3855260977 (by decide) (by decide +kernel)
  have s3855260977 := simple_at C.perfect C.only m3855260977 (by decide : 2<3855260977) (by decide)
  have m3727 := member C.perfect m3855260977 prime3727 (by decide) (by rw [s3855260977]; decide)
  have s3727 := simple_at C.perfect C.only m3727 (by decide : 2<3727) (by decide)
  have m233 := member C.perfect m3727 OMA.SparsePowerPrimes.p233 (by decide) (by rw [s3727]; decide)
  have s233 := simple_at C.perfect C.only m233 (by decide : 2<233) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m233 OMA.FermatPathPrimes.p3 (by decide) (by rw [s233]; decide)))

private theorem no2at47 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬47∣padicValNat 2 n := by
  intro dv
  have m1198107457 := begins C level (by decide : Odd 47) dv prime1198107457 (by decide) (by decide +kernel)
  have s1198107457 := simple_at C.perfect C.only m1198107457 (by decide : 2<1198107457) (by decide)
  have m599053729 := member C.perfect m1198107457 prime599053729 (by decide) (by rw [s1198107457]; decide)
  have s599053729 := simple_at C.perfect C.only m599053729 (by decide : 2<599053729) (by decide)
  have m11 := member C.perfect m599053729 OMA.FermatPathPrimes.p11 (by decide) (by rw [s599053729]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m599053729 OMA.FermatPathPrimes.p5 (by decide) (by rw [s599053729]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no2at53 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬53∣padicValNat 2 n := by
  intro dv
  have m1692645313 := begins C level (by decide : Odd 53) dv prime1692645313 (by decide) (by decide +kernel)
  have s1692645313 := simple_at C.perfect C.only m1692645313 (by decide : 2<1692645313) (by decide)
  have m846322657 := member C.perfect m1692645313 prime846322657 (by decide) (by rw [s1692645313]; decide)
  have s846322657 := simple_at C.perfect C.only m846322657 (by decide : 2<846322657) (by decide)
  have m423161329 := member C.perfect m846322657 prime423161329 (by decide) (by rw [s846322657]; decide)
  have s423161329 := simple_at C.perfect C.only m423161329 (by decide : 2<423161329) (by decide)
  have m29 := member C.perfect m423161329 OMA.FermatPathPrimes.p29 (by decide) (by rw [s423161329]; decide)
  have s29 := simple_at C.perfect C.only m29 (by decide : 2<29) (by decide)
  have m5 := member C.perfect m423161329 OMA.FermatPathPrimes.p5 (by decide) (by rw [s423161329]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m29 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s29]; decide) (by rw [s5]; decide)))

private theorem no2at59 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬59∣padicValNat 2 n := by
  intro dv
  have m1889 := begins C level (by decide : Odd 59) dv prime1889 (by decide) (by decide +kernel)
  exact large_absent C m1889 (by decide) (by decide) (by decide)

private theorem no2at61 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬61∣padicValNat 2 n := by
  intro dv
  have m977 := begins C level (by decide : Odd 61) dv OMA.SparsePowerPrimes.p977 (by decide) (by decide +kernel)
  exact large_absent C m977 (by decide) (by decide) (by decide)

private theorem no2at67 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬67∣padicValNat 2 n := by
  intro dv
  have m75041 := begins C level (by decide : Odd 67) dv prime75041 (by decide) (by decide +kernel)
  exact large_absent C m75041 (by decide) (by decide) (by decide)

private theorem no2at71 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬71∣padicValNat 2 n := by
  intro dv
  have m2273 := begins C level (by decide : Odd 71) dv prime2273 (by decide) (by decide +kernel)
  exact large_absent C m2273 (by decide) (by decide) (by decide)

private theorem no2at73 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬73∣padicValNat 2 n := by
  intro dv
  have m19602880710043505617 := begins C level (by decide : Odd 73) dv prime19602880710043505617 (by decide) (by decide +kernel)
  have s19602880710043505617 := simple_at C.perfect C.only m19602880710043505617 (by decide : 2<19602880710043505617) (by decide)
  have m29 := member C.perfect m19602880710043505617 OMA.FermatPathPrimes.p29 (by decide) (by rw [s19602880710043505617]; decide)
  have s29 := simple_at C.perfect C.only m29 (by decide : 2<29) (by decide)
  have m5 := member C.perfect m29 OMA.FermatPathPrimes.p5 (by decide) (by rw [s29]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m5 m29 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s5]; decide) (by rw [s29]; decide)))

private theorem no2at79 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬79∣padicValNat 2 n := by
  intro dv
  have m994769 := begins C level (by decide : Odd 79) dv prime994769 (by decide) (by decide +kernel)
  exact large_absent C m994769 (by decide) (by decide) (by decide)

private theorem no2at83 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬83∣padicValNat 2 n := by
  intro dv
  have m11953 := begins C level (by decide : Odd 83) dv prime11953 (by decide) (by decide +kernel)
  have s11953 := simple_at C.perfect C.only m11953 (by decide : 2<11953) (by decide)
  have m139 := member C.perfect m11953 OMA.FermatPathPrimes.p139 (by decide) (by rw [s11953]; decide)
  have s139 := simple_at C.perfect C.only m139 (by decide : 2<139) (by decide)
  have m5 := member C.perfect m139 OMA.FermatPathPrimes.p5 (by decide) (by rw [s139]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  have m43 := member C.perfect m11953 OMA.FermatPathPrimes.p43 (by decide) (by rw [s11953]; decide)
  have s43 := simple_at C.perfect C.only m43 (by decide : 2<43) (by decide)
  have m11 := member C.perfect m43 OMA.FermatPathPrimes.p11 (by decide) (by rw [s43]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m5 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s5]; decide) (by rw [s11]; decide)))

private theorem no2at97 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬97∣padicValNat 2 n := by
  intro dv
  have m25507121 := begins C level (by decide : Odd 97) dv prime25507121 (by decide) (by decide +kernel)
  exact large_absent C m25507121 (by decide) (by decide) (by decide)

private theorem no2at101 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬101∣padicValNat 2 n := by
  intro dv
  have m4126631533969610752526181761 := begins C level (by decide : Odd 101) dv prime4126631533969610752526181761 (by decide) (by decide +kernel)
  exact large_absent C m4126631533969610752526181761 (by decide) (by decide) (by decide)

private theorem no2at103 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬103∣padicValNat 2 n := by
  intro dv
  have m454849 := begins C level (by decide : Odd 103) dv prime454849 (by decide) (by decide +kernel)
  have s454849 := simple_at C.perfect C.only m454849 (by decide : 2<454849) (by decide)
  exact (by decide : 5≠17) (C.only 5 OMA.FermatPathPrimes.p5 (by decide) (square C.perfect m454849 OMA.FermatPathPrimes.p5 (by decide) (by rw [s454849]; decide)))

private theorem no2at107 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬107∣padicValNat 2 n := by
  intro dv
  have m4209809 := begins C level (by decide : Odd 107) dv prime4209809 (by decide) (by decide +kernel)
  exact large_absent C m4209809 (by decide) (by decide) (by decide)

private theorem no2at109 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬109∣padicValNat 2 n := by
  intro dv
  have m598193 := begins C level (by decide : Odd 109) dv prime598193 (by decide) (by decide +kernel)
  exact large_absent C m598193 (by decide) (by decide) (by decide)

private theorem no2at113 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬113∣padicValNat 2 n := by
  intro dv
  have m9041 := begins C level (by decide : Odd 113) dv prime9041 (by decide) (by decide +kernel)
  exact large_absent C m9041 (by decide) (by decide) (by decide)

private theorem no2at127 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬127∣padicValNat 2 n := by
  intro dv
  have m3108961 := begins C level (by decide : Odd 127) dv prime3108961 (by decide) (by decide +kernel)
  have s3108961 := simple_at C.perfect C.only m3108961 (by decide : 2<3108961) (by decide)
  have m42013 := member C.perfect m3108961 prime42013 (by decide) (by rw [s3108961]; decide)
  have s42013 := simple_at C.perfect C.only m42013 (by decide : 2<42013) (by decide)
  have m3001 := member C.perfect m42013 prime3001 (by decide) (by rw [s42013]; decide)
  have s3001 := simple_at C.perfect C.only m3001 (by decide : 2<3001) (by decide)
  have m37 := member C.perfect m3108961 OMA.FermatPathPrimes.p37 (by decide) (by rw [s3108961]; decide)
  have s37 := simple_at C.perfect C.only m37 (by decide : 2<37) (by decide)
  exact (by decide : 19≠17) (C.only 19 OMA.FermatPathPrimes.p19 (by decide) (collision C.perfect m3001 m37 (by decide) OMA.FermatPathPrimes.p19 (by decide) (by rw [s3001]; decide) (by rw [s37]; decide)))

private theorem no2at131 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬131∣padicValNat 2 n := by
  intro dv
  have m1271332666556177 := begins C level (by decide : Odd 131) dv prime1271332666556177 (by decide) (by decide +kernel)
  exact large_absent C m1271332666556177 (by decide) (by decide) (by decide)

private theorem no2at137 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬137∣padicValNat 2 n := by
  intro dv
  have m38226289 := begins C level (by decide : Odd 137) dv prime38226289 (by decide) (by decide +kernel)
  have s38226289 := simple_at C.perfect C.only m38226289 (by decide : 2<38226289) (by decide)
  exact (by decide : 19≠17) (C.only 19 OMA.FermatPathPrimes.p19 (by decide) (square C.perfect m38226289 OMA.FermatPathPrimes.p19 (by decide) (by rw [s38226289]; decide)))

private theorem no2at139 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬139∣padicValNat 2 n := by
  intro dv
  have m6673 := begins C level (by decide : Odd 139) dv prime6673 (by decide) (by decide +kernel)
  have s6673 := simple_at C.perfect C.only m6673 (by decide : 2<6673) (by decide)
  have m71 := member C.perfect m6673 OMA.FermatPathPrimes.p71 (by decide) (by rw [s6673]; decide)
  have s71 := simple_at C.perfect C.only m71 (by decide : 2<71) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m71 OMA.FermatPathPrimes.p3 (by decide) (by rw [s71]; decide)))

private theorem no2at151 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬151∣padicValNat 2 n := by
  intro dv
  have m2417 := begins C level (by decide : Odd 151) dv OMA.SevenMultPrimes.p2417 (by decide) (by decide +kernel)
  exact large_absent C m2417 (by decide) (by decide) (by decide)

private theorem no2at157 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬157∣padicValNat 2 n := by
  intro dv
  have m7537 := begins C level (by decide : Odd 157) dv prime7537 (by decide) (by decide +kernel)
  have s7537 := simple_at C.perfect C.only m7537 (by decide : 2<7537) (by decide)
  have m3769 := member C.perfect m7537 prime3769 (by decide) (by rw [s7537]; decide)
  have s3769 := simple_at C.perfect C.only m3769 (by decide : 2<3769) (by decide)
  have m29 := member C.perfect m3769 OMA.FermatPathPrimes.p29 (by decide) (by rw [s3769]; decide)
  have s29 := simple_at C.perfect C.only m29 (by decide : 2<29) (by decide)
  have m5 := member C.perfect m3769 OMA.FermatPathPrimes.p5 (by decide) (by rw [s3769]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m29 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s29]; decide) (by rw [s5]; decide)))

private theorem no2at163 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬163∣padicValNat 2 n := by
  intro dv
  have m2609 := begins C level (by decide : Odd 163) dv prime2609 (by decide) (by decide +kernel)
  exact large_absent C m2609 (by decide) (by decide) (by decide)

private theorem no2at167 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬167∣padicValNat 2 n := by
  intro dv
  have m482851777 := begins C level (by decide : Odd 167) dv prime482851777 (by decide) (by decide +kernel)
  have s482851777 := simple_at C.perfect C.only m482851777 (by decide : 2<482851777) (by decide)
  have m241425889 := member C.perfect m482851777 prime241425889 (by decide) (by rw [s482851777]; decide)
  have s241425889 := simple_at C.perfect C.only m241425889 (by decide : 2<241425889) (by decide)
  have m24142589 := member C.perfect m241425889 prime24142589 (by decide) (by rw [s241425889]; decide)
  exact large_absent C m24142589 (by decide) (by decide) (by decide)

private theorem no2at179 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬179∣padicValNat 2 n := by
  intro dv
  have m94513 := begins C level (by decide : Odd 179) dv prime94513 (by decide) (by decide +kernel)
  have s94513 := simple_at C.perfect C.only m94513 (by decide : 2<94513) (by decide)
  have m157 := member C.perfect m94513 OMA.SparsePowerPrimes.p157 (by decide) (by rw [s94513]; decide)
  have s157 := simple_at C.perfect C.only m157 (by decide : 2<157) (by decide)
  have m79 := member C.perfect m157 OMA.FermatPathPrimes.p79 (by decide) (by rw [s157]; decide)
  have s79 := simple_at C.perfect C.only m79 (by decide : 2<79) (by decide)
  have m5 := member C.perfect m79 OMA.FermatPathPrimes.p5 (by decide) (by rw [s79]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  have m43 := member C.perfect m94513 OMA.FermatPathPrimes.p43 (by decide) (by rw [s94513]; decide)
  have s43 := simple_at C.perfect C.only m43 (by decide : 2<43) (by decide)
  have m11 := member C.perfect m43 OMA.FermatPathPrimes.p11 (by decide) (by rw [s43]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m5 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s5]; decide) (by rw [s11]; decide)))

private theorem no2at181 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬181∣padicValNat 2 n := by
  intro dv
  have m2897 := begins C level (by decide : Odd 181) dv prime2897 (by decide) (by decide +kernel)
  exact large_absent C m2897 (by decide) (by decide) (by decide)

private theorem no2at191 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬191∣padicValNat 2 n := by
  intro dv
  have m827467009 := begins C level (by decide : Odd 191) dv prime827467009 (by decide) (by decide +kernel)
  have s827467009 := simple_at C.perfect C.only m827467009 (by decide : 2<827467009) (by decide)
  have m4867453 := member C.perfect m827467009 prime4867453 (by decide) (by rw [s827467009]; decide)
  have s4867453 := simple_at C.perfect C.only m4867453 (by decide : 2<4867453) (by decide)
  have m2433727 := member C.perfect m4867453 prime2433727 (by decide) (by rw [s4867453]; decide)
  have s2433727 := simple_at C.perfect C.only m2433727 (by decide : 2<2433727) (by decide)
  have m11 := member C.perfect m2433727 OMA.FermatPathPrimes.p11 (by decide) (by rw [s2433727]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m827467009 OMA.FermatPathPrimes.p5 (by decide) (by rw [s827467009]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no2at193 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬193∣padicValNat 2 n := by
  intro dv
  have m43464340002838801 := begins C level (by decide : Odd 193) dv prime43464340002838801 (by decide) (by decide +kernel)
  have s43464340002838801 := simple_at C.perfect C.only m43464340002838801 (by decide : 2<43464340002838801) (by decide)
  have m701037741981271 := member C.perfect m43464340002838801 prime701037741981271 (by decide) (by rw [s43464340002838801]; decide)
  have s701037741981271 := simple_at C.perfect C.only m701037741981271 (by decide : 2<701037741981271) (by decide)
  have m977 := member C.perfect m701037741981271 OMA.SparsePowerPrimes.p977 (by decide) (by rw [s701037741981271]; decide)
  exact large_absent C m977 (by decide) (by decide) (by decide)

private theorem no2at197 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬197∣padicValNat 2 n := by
  intro dv
  have m72497 := begins C level (by decide : Odd 197) dv prime72497 (by decide) (by decide +kernel)
  exact large_absent C m72497 (by decide) (by decide) (by decide)

private theorem no2at199 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬199∣padicValNat 2 n := by
  intro dv
  have m8214796852906477415899530941807101361 := begins C level (by decide : Odd 199) dv prime8214796852906477415899530941807101361 (by decide) (by decide +kernel)
  exact large_absent C m8214796852906477415899530941807101361 (by decide) (by decide) (by decide)

private theorem no2at211 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬211∣padicValNat 2 n := by
  intro dv
  have m91185761 := begins C level (by decide : Odd 211) dv prime91185761 (by decide) (by decide +kernel)
  exact large_absent C m91185761 (by decide) (by decide) (by decide)

private theorem no2at223 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬223∣padicValNat 2 n := by
  intro dv
  have m1391521 := begins C level (by decide : Odd 223) dv prime1391521 (by decide) (by decide +kernel)
  have s1391521 := simple_at C.perfect C.only m1391521 (by decide : 2<1391521) (by decide)
  have m3329 := member C.perfect m1391521 prime3329 (by decide) (by rw [s1391521]; decide)
  exact large_absent C m3329 (by decide) (by decide) (by decide)

private theorem no2at227 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬227∣padicValNat 2 n := by
  intro dv
  have m83537 := begins C level (by decide : Odd 227) dv prime83537 (by decide) (by decide +kernel)
  exact large_absent C m83537 (by decide) (by decide) (by decide)

private theorem no2at229 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬229∣padicValNat 2 n := by
  intro dv
  have m24060283912401409 := begins C level (by decide : Odd 229) dv prime24060283912401409 (by decide) (by decide +kernel)
  have s24060283912401409 := simple_at C.perfect C.only m24060283912401409 (by decide : 2<24060283912401409) (by decide)
  have m2406028391240141 := member C.perfect m24060283912401409 prime2406028391240141 (by decide) (by rw [s24060283912401409]; decide)
  exact large_absent C m2406028391240141 (by decide) (by decide) (by decide)

private theorem no2at233 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬233∣padicValNat 2 n := by
  intro dv
  have m74561 := begins C level (by decide : Odd 233) dv prime74561 (by decide) (by decide +kernel)
  exact large_absent C m74561 (by decide) (by decide) (by decide)

private theorem no2at239 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬239∣padicValNat 2 n := by
  intro dv
  have m765459043457 := begins C level (by decide : Odd 239) dv prime765459043457 (by decide) (by decide +kernel)
  exact large_absent C m765459043457 (by decide) (by decide) (by decide)

private theorem no2at241 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬241∣padicValNat 2 n := by
  intro dv
  have m1602657713 := begins C level (by decide : Odd 241) dv prime1602657713 (by decide) (by decide +kernel)
  exact large_absent C m1602657713 (by decide) (by decide) (by decide)

private theorem no2at257 {n : ℕ} (C : Case n 17) (level : padicValNat 2 n%(2*2^2)=2^2) : ¬257∣padicValNat 2 n := by
  intro dv
  have m2685107860437307121 := begins C level (by decide : Odd 257) dv prime2685107860437307121 (by decide) (by decide +kernel)
  exact large_absent C m2685107860437307121 (by decide) (by decide) (by decide)

def blocked2 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,41,43,47,53,59,61,67,71,73,79,83,97,101,103,107,109,113,127,131,137,139,151,157,163,167,179,181,191,193,197,199,211,223,227,229,233,239,241,257}

theorem omit2 {n d : ℕ} (C : Case n 17) (lv : padicValNat 2 n%(2*2^2)=2^2) (idx : d∈blocked2) : ¬d∣padicValNat 2 n := by
  simp only [blocked2,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no2at3 C lv
  · exact no2at5 C lv
  · exact no2at7 C lv
  · exact no2at11 C lv
  · exact no2at13 C lv
  · exact no2at17 C lv
  · exact no2at19 C lv
  · exact no2at23 C lv
  · exact no2at29 C lv
  · exact no2at31 C lv
  · exact no2at41 C lv
  · exact no2at43 C lv
  · exact no2at47 C lv
  · exact no2at53 C lv
  · exact no2at59 C lv
  · exact no2at61 C lv
  · exact no2at67 C lv
  · exact no2at71 C lv
  · exact no2at73 C lv
  · exact no2at79 C lv
  · exact no2at83 C lv
  · exact no2at97 C lv
  · exact no2at101 C lv
  · exact no2at103 C lv
  · exact no2at107 C lv
  · exact no2at109 C lv
  · exact no2at113 C lv
  · exact no2at127 C lv
  · exact no2at131 C lv
  · exact no2at137 C lv
  · exact no2at139 C lv
  · exact no2at151 C lv
  · exact no2at157 C lv
  · exact no2at163 C lv
  · exact no2at167 C lv
  · exact no2at179 C lv
  · exact no2at181 C lv
  · exact no2at191 C lv
  · exact no2at193 C lv
  · exact no2at197 C lv
  · exact no2at199 C lv
  · exact no2at211 C lv
  · exact no2at223 C lv
  · exact no2at227 C lv
  · exact no2at229 C lv
  · exact no2at233 C lv
  · exact no2at239 C lv
  · exact no2at241 C lv
  · exact no2at257 C lv

private theorem no3at3 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬3∣padicValNat 2 n := by
  intro dv
  have m97 := begins C level (by decide : Odd 3) dv OMA.FermatPathPrimes.p97 (by decide) (by decide +kernel)
  have s97 := simple_at C.perfect C.only m97 (by decide : 2<97) (by decide)
  exact (by decide : 7≠257) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m97 OMA.FermatPathPrimes.p7 (by decide) (by rw [s97]; decide)))

private theorem no3at5 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬5∣padicValNat 2 n := by
  intro dv
  have m4278255361 := begins C level (by decide : Odd 5) dv prime4278255361 (by decide) (by decide +kernel)
  have s4278255361 := simple_at C.perfect C.only m4278255361 (by decide : 2<4278255361) (by decide)
  have m2139127681 := member C.perfect m4278255361 prime2139127681 (by decide) (by rw [s4278255361]; decide)
  have s2139127681 := simple_at C.perfect C.only m2139127681 (by decide : 2<2139127681) (by decide)
  have m10589741 := member C.perfect m2139127681 prime10589741 (by decide) (by rw [s2139127681]; decide)
  exact large_absent C m10589741 (by decide) (by decide) (by decide)

private theorem no3at7 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬7∣padicValNat 2 n := by
  intro dv
  have m5153 := begins C level (by decide : Odd 7) dv prime5153 (by decide) (by decide +kernel)
  exact large_absent C m5153 (by decide) (by decide) (by decide)

private theorem no3at11 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬11∣padicValNat 2 n := by
  intro dv
  have m229153 := begins C level (by decide : Odd 11) dv prime229153 (by decide) (by decide +kernel)
  have s229153 := simple_at C.perfect C.only m229153 (by decide : 2<229153) (by decide)
  have m114577 := member C.perfect m229153 prime114577 (by decide) (by rw [s229153]; decide)
  have s114577 := simple_at C.perfect C.only m114577 (by decide : 2<114577) (by decide)
  have m971 := member C.perfect m114577 OMA.WidePathPrimes.p971 (by decide) (by rw [s114577]; decide)
  exact large_absent C m971 (by decide) (by decide) (by decide)

private theorem no3at13 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬13∣padicValNat 2 n := by
  intro dv
  have m78919881726271091143763623681 := begins C level (by decide : Odd 13) dv prime78919881726271091143763623681 (by decide) (by decide +kernel)
  have s78919881726271091143763623681 := simple_at C.perfect C.only m78919881726271091143763623681 (by decide : 2<78919881726271091143763623681) (by decide)
  have m39459940863135545571881811841 := member C.perfect m78919881726271091143763623681 prime39459940863135545571881811841 (by decide) (by rw [s78919881726271091143763623681]; decide)
  have s39459940863135545571881811841 := simple_at C.perfect C.only m39459940863135545571881811841 (by decide : 2<39459940863135545571881811841) (by decide)
  have m19729970431567772785940905921 := member C.perfect m39459940863135545571881811841 prime19729970431567772785940905921 (by decide) (by rw [s39459940863135545571881811841]; decide)
  have s19729970431567772785940905921 := simple_at C.perfect C.only m19729970431567772785940905921 (by decide : 2<19729970431567772785940905921) (by decide)
  have m9864985215783886392970452961 := member C.perfect m19729970431567772785940905921 prime9864985215783886392970452961 (by decide) (by rw [s19729970431567772785940905921]; decide)
  have s9864985215783886392970452961 := simple_at C.perfect C.only m9864985215783886392970452961 (by decide : 2<9864985215783886392970452961) (by decide)
  have m18457 := member C.perfect m9864985215783886392970452961 prime18457 (by decide) (by rw [s9864985215783886392970452961]; decide)
  have s18457 := simple_at C.perfect C.only m18457 (by decide : 2<18457) (by decide)
  exact (by decide : 11≠257) (C.only 11 OMA.FermatPathPrimes.p11 (by decide) (collision C.perfect m18457 m9864985215783886392970452961 (by decide) OMA.FermatPathPrimes.p11 (by decide) (by rw [s18457]; decide) (by rw [s9864985215783886392970452961]; decide)))

private theorem no3at17 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬17∣padicValNat 2 n := by
  intro dv
  have m383521 := begins C level (by decide : Odd 17) dv prime383521 (by decide) (by decide +kernel)
  have s383521 := simple_at C.perfect C.only m383521 (by decide : 2<383521) (by decide)
  have m1697 := member C.perfect m383521 prime1697 (by decide) (by rw [s383521]; decide)
  exact large_absent C m1697 (by decide) (by decide) (by decide)

private theorem no3at19 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬19∣padicValNat 2 n := by
  intro dv
  have m27361 := begins C level (by decide : Odd 19) dv prime27361 (by decide) (by decide +kernel)
  have s27361 := simple_at C.perfect C.only m27361 (by decide : 2<27361) (by decide)
  have m13681 := member C.perfect m27361 prime13681 (by decide) (by rw [s27361]; decide)
  have s13681 := simple_at C.perfect C.only m13681 (by decide : 2<13681) (by decide)
  have m6841 := member C.perfect m13681 prime6841 (by decide) (by rw [s13681]; decide)
  have s6841 := simple_at C.perfect C.only m6841 (by decide : 2<6841) (by decide)
  have m311 := member C.perfect m6841 OMA.FermatPathPrimes.p311 (by decide) (by rw [s6841]; decide)
  exact large_absent C m311 (by decide) (by decide) (by decide)

private theorem no3at23 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬23∣padicValNat 2 n := by
  intro dv
  have m43717618369 := begins C level (by decide : Odd 23) dv prime43717618369 (by decide) (by decide +kernel)
  have s43717618369 := simple_at C.perfect C.only m43717618369 (by decide : 2<43717618369) (by decide)
  have m17 := member C.perfect m43717618369 OMA.FermatPathPrimes.p17 (by decide) (by rw [s43717618369]; decide)
  have s17 := simple_at C.perfect C.only m17 (by decide : 2<17) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m17 OMA.FermatPathPrimes.p3 (by decide) (by rw [s17]; decide)))

private theorem no3at29 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬29∣padicValNat 2 n := by
  intro dv
  have m929 := begins C level (by decide : Odd 29) dv prime929 (by decide) (by decide +kernel)
  exact large_absent C m929 (by decide) (by decide) (by decide)

private theorem no3at31 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬31∣padicValNat 2 n := by
  intro dv
  have m8929 := begins C level (by decide : Odd 31) dv prime8929 (by decide) (by decide +kernel)
  have s8929 := simple_at C.perfect C.only m8929 (by decide : 2<8929) (by decide)
  have m19 := member C.perfect m8929 OMA.FermatPathPrimes.p19 (by decide) (by rw [s8929]; decide)
  have s19 := simple_at C.perfect C.only m19 (by decide : 2<19) (by decide)
  exact (by decide : 5≠257) (C.only 5 OMA.FermatPathPrimes.p5 (by decide) (collision C.perfect m19 m8929 (by decide) OMA.FermatPathPrimes.p5 (by decide) (by rw [s19]; decide) (by rw [s8929]; decide)))

private theorem no3at37 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬37∣padicValNat 2 n := by
  intro dv
  have m80513 := begins C level (by decide : Odd 37) dv prime80513 (by decide) (by decide +kernel)
  exact large_absent C m80513 (by decide) (by decide) (by decide)

private theorem no3at41 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬41∣padicValNat 2 n := by
  intro dv
  have m12239719573537 := begins C level (by decide : Odd 41) dv prime12239719573537 (by decide) (by decide +kernel)
  have s12239719573537 := simple_at C.perfect C.only m12239719573537 (by decide : 2<12239719573537) (by decide)
  have m260541521 := member C.perfect m12239719573537 prime260541521 (by decide) (by rw [s12239719573537]; decide)
  exact large_absent C m260541521 (by decide) (by decide) (by decide)

private theorem no3at43 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬43∣padicValNat 2 n := by
  intro dv
  have m4129 := begins C level (by decide : Odd 43) dv prime4129 (by decide) (by decide +kernel)
  have s4129 := simple_at C.perfect C.only m4129 (by decide : 2<4129) (by decide)
  have m59 := member C.perfect m4129 OMA.FermatPathPrimes.p59 (by decide) (by rw [s4129]; decide)
  have s59 := simple_at C.perfect C.only m59 (by decide : 2<59) (by decide)
  have m5 := member C.perfect m4129 OMA.FermatPathPrimes.p5 (by decide) (by rw [s4129]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m59 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s59]; decide) (by rw [s5]; decide)))

private theorem no3at47 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬47∣padicValNat 2 n := by
  intro dv
  have m3308801 := begins C level (by decide : Odd 47) dv prime3308801 (by decide) (by decide +kernel)
  exact large_absent C m3308801 (by decide) (by decide) (by decide)

private theorem no3at53 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬53∣padicValNat 2 n := by
  intro dv
  have m1697 := begins C level (by decide : Odd 53) dv prime1697 (by decide) (by decide +kernel)
  exact large_absent C m1697 (by decide) (by decide) (by decide)

private theorem no3at59 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬59∣padicValNat 2 n := by
  intro dv
  have m25342605037666235678081 := begins C level (by decide : Odd 59) dv prime25342605037666235678081 (by decide) (by decide +kernel)
  exact large_absent C m25342605037666235678081 (by decide) (by decide) (by decide)

private theorem no3at67 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬67∣padicValNat 2 n := by
  intro dv
  have m4289 := begins C level (by decide : Odd 67) dv prime4289 (by decide) (by decide +kernel)
  exact large_absent C m4289 (by decide) (by decide) (by decide)

private theorem no3at71 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬71∣padicValNat 2 n := by
  intro dv
  have m14254355329 := begins C level (by decide : Odd 71) dv prime14254355329 (by decide) (by decide +kernel)
  have s14254355329 := simple_at C.perfect C.only m14254355329 (by decide : 2<14254355329) (by decide)
  have m17 := member C.perfect m14254355329 OMA.FermatPathPrimes.p17 (by decide) (by rw [s14254355329]; decide)
  have s17 := simple_at C.perfect C.only m17 (by decide : 2<17) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m17 OMA.FermatPathPrimes.p3 (by decide) (by rw [s17]; decide)))

private theorem no3at73 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬73∣padicValNat 2 n := by
  intro dv
  have m32871186029052837857 := begins C level (by decide : Odd 73) dv prime32871186029052837857 (by decide) (by decide +kernel)
  exact large_absent C m32871186029052837857 (by decide) (by decide) (by decide)

private theorem no3at79 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬79∣padicValNat 2 n := by
  intro dv
  have m286297736737 := begins C level (by decide : Odd 79) dv prime286297736737 (by decide) (by decide +kernel)
  have s286297736737 := simple_at C.perfect C.only m286297736737 (by decide : 2<286297736737) (by decide)
  have m11011451413 := member C.perfect m286297736737 prime11011451413 (by decide) (by rw [s286297736737]; decide)
  have s11011451413 := simple_at C.perfect C.only m11011451413 (by decide : 2<11011451413) (by decide)
  have m59113 := member C.perfect m11011451413 prime59113 (by decide) (by rw [s11011451413]; decide)
  have s59113 := simple_at C.perfect C.only m59113 (by decide : 2<59113) (by decide)
  have m11 := member C.perfect m59113 OMA.FermatPathPrimes.p11 (by decide) (by rw [s59113]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m93139 := member C.perfect m11011451413 prime93139 (by decide) (by rw [s11011451413]; decide)
  have s93139 := simple_at C.perfect C.only m93139 (by decide : 2<93139) (by decide)
  have m5 := member C.perfect m93139 OMA.FermatPathPrimes.p5 (by decide) (by rw [s93139]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no3at83 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬83∣padicValNat 2 n := by
  intro dv
  have m3508428556083287152033 := begins C level (by decide : Odd 83) dv prime3508428556083287152033 (by decide) (by decide +kernel)
  have s3508428556083287152033 := simple_at C.perfect C.only m3508428556083287152033 (by decide : 2<3508428556083287152033) (by decide)
  have m12062621 := member C.perfect m3508428556083287152033 prime12062621 (by decide) (by rw [s3508428556083287152033]; decide)
  exact large_absent C m12062621 (by decide) (by decide) (by decide)

private theorem no3at89 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬89∣padicValNat 2 n := by
  intro dv
  have m290497 := begins C level (by decide : Odd 89) dv prime290497 (by decide) (by decide +kernel)
  have s290497 := simple_at C.perfect C.only m290497 (by decide : 2<290497) (by decide)
  have m11173 := member C.perfect m290497 prime11173 (by decide) (by rw [s290497]; decide)
  have s11173 := simple_at C.perfect C.only m11173 (by decide : 2<11173) (by decide)
  have m151 := member C.perfect m11173 OMA.FermatPathPrimes.p151 (by decide) (by rw [s11173]; decide)
  have s151 := simple_at C.perfect C.only m151 (by decide : 2<151) (by decide)
  have m37 := member C.perfect m11173 OMA.FermatPathPrimes.p37 (by decide) (by rw [s11173]; decide)
  have s37 := simple_at C.perfect C.only m37 (by decide : 2<37) (by decide)
  exact (by decide : 19≠257) (C.only 19 OMA.FermatPathPrimes.p19 (by decide) (collision C.perfect m151 m37 (by decide) OMA.FermatPathPrimes.p19 (by decide) (by rw [s151]; decide) (by rw [s37]; decide)))

private theorem no3at97 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬97∣padicValNat 2 n := by
  intro dv
  have m782209 := begins C level (by decide : Odd 97) dv prime782209 (by decide) (by decide +kernel)
  have s782209 := simple_at C.perfect C.only m782209 (by decide : 2<782209) (by decide)
  have m11 := member C.perfect m782209 OMA.FermatPathPrimes.p11 (by decide) (by rw [s782209]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m782209 OMA.FermatPathPrimes.p5 (by decide) (by rw [s782209]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no3at101 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬101∣padicValNat 2 n := by
  intro dv
  have m203617 := begins C level (by decide : Odd 101) dv prime203617 (by decide) (by decide +kernel)
  have s203617 := simple_at C.perfect C.only m203617 (by decide : 2<203617) (by decide)
  have m1669 := member C.perfect m203617 prime1669 (by decide) (by rw [s203617]; decide)
  have s1669 := simple_at C.perfect C.only m1669 (by decide : 2<1669) (by decide)
  have m167 := member C.perfect m1669 OMA.FermatPathPrimes.p167 (by decide) (by rw [s1669]; decide)
  have s167 := simple_at C.perfect C.only m167 (by decide : 2<167) (by decide)
  have m5 := member C.perfect m1669 OMA.FermatPathPrimes.p5 (by decide) (by rw [s1669]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m167 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s167]; decide) (by rw [s5]; decide)))

private theorem no3at103 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬103∣padicValNat 2 n := by
  intro dv
  have m88993 := begins C level (by decide : Odd 103) dv prime88993 (by decide) (by decide +kernel)
  have s88993 := simple_at C.perfect C.only m88993 (by decide : 2<88993) (by decide)
  have m44497 := member C.perfect m88993 prime44497 (by decide) (by rw [s88993]; decide)
  have s44497 := simple_at C.perfect C.only m44497 (by decide : 2<44497) (by decide)
  have m1171 := member C.perfect m44497 prime1171 (by decide) (by rw [s44497]; decide)
  have s1171 := simple_at C.perfect C.only m1171 (by decide : 2<1171) (by decide)
  have m293 := member C.perfect m1171 OMA.SevenMultPrimes.p293 (by decide) (by rw [s1171]; decide)
  exact large_absent C m293 (by decide) (by decide) (by decide)

private theorem no3at107 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬107∣padicValNat 2 n := by
  intro dv
  have m1489441 := begins C level (by decide : Odd 107) dv prime1489441 (by decide) (by decide +kernel)
  have s1489441 := simple_at C.perfect C.only m1489441 (by decide : 2<1489441) (by decide)
  have m744721 := member C.perfect m1489441 prime744721 (by decide) (by rw [s1489441]; decide)
  have s744721 := simple_at C.perfect C.only m744721 (by decide : 2<744721) (by decide)
  have m33851 := member C.perfect m744721 prime33851 (by decide) (by rw [s744721]; decide)
  exact large_absent C m33851 (by decide) (by decide) (by decide)

private theorem no3at109 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬109∣padicValNat 2 n := by
  intro dv
  have m17547835073985096343806660481 := begins C level (by decide : Odd 109) dv prime17547835073985096343806660481 (by decide) (by decide +kernel)
  have s17547835073985096343806660481 := simple_at C.perfect C.only m17547835073985096343806660481 (by decide : 2<17547835073985096343806660481) (by decide)
  have m1433 := member C.perfect m17547835073985096343806660481 prime1433 (by decide) (by rw [s17547835073985096343806660481]; decide)
  exact large_absent C m1433 (by decide) (by decide) (by decide)

private theorem no3at113 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬113∣padicValNat 2 n := by
  intro dv
  have m3617 := begins C level (by decide : Odd 113) dv OMA.SparsePowerPrimes.p3617 (by decide) (by decide +kernel)
  exact large_absent C m3617 (by decide) (by decide) (by decide)

private theorem no3at127 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬127∣padicValNat 2 n := by
  intro dv
  have m131101681409 := begins C level (by decide : Odd 127) dv prime131101681409 (by decide) (by decide +kernel)
  exact large_absent C m131101681409 (by decide) (by decide) (by decide)

private theorem no3at131 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬131∣padicValNat 2 n := by
  intro dv
  have m1211489 := begins C level (by decide : Odd 131) dv prime1211489 (by decide) (by decide +kernel)
  exact large_absent C m1211489 (by decide) (by decide) (by decide)

private theorem no3at137 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬137∣padicValNat 2 n := by
  intro dv
  have m457024161409 := begins C level (by decide : Odd 137) dv prime457024161409 (by decide) (by decide +kernel)
  have s457024161409 := simple_at C.perfect C.only m457024161409 (by decide : 2<457024161409) (by decide)
  have m43 := member C.perfect m457024161409 OMA.FermatPathPrimes.p43 (by decide) (by rw [s457024161409]; decide)
  have s43 := simple_at C.perfect C.only m43 (by decide : 2<43) (by decide)
  have m11 := member C.perfect m43 OMA.FermatPathPrimes.p11 (by decide) (by rw [s43]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m457024161409 OMA.FermatPathPrimes.p5 (by decide) (by rw [s457024161409]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no3at139 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬139∣padicValNat 2 n := by
  intro dv
  have m934309676929 := begins C level (by decide : Odd 139) dv prime934309676929 (by decide) (by decide +kernel)
  have s934309676929 := simple_at C.perfect C.only m934309676929 (by decide : 2<934309676929) (by decide)
  have m360737327 := member C.perfect m934309676929 prime360737327 (by decide) (by rw [s934309676929]; decide)
  exact large_absent C m360737327 (by decide) (by decide) (by decide)

private theorem no3at149 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬149∣padicValNat 2 n := by
  intro dv
  have m255373980342366346612993 := begins C level (by decide : Odd 149) dv prime255373980342366346612993 (by decide) (by decide +kernel)
  have s255373980342366346612993 := simple_at C.perfect C.only m255373980342366346612993 (by decide : 2<255373980342366346612993) (by decide)
  have m127686990171183173306497 := member C.perfect m255373980342366346612993 prime127686990171183173306497 (by decide) (by rw [s255373980342366346612993]; decide)
  have s127686990171183173306497 := simple_at C.perfect C.only m127686990171183173306497 (by decide : 2<127686990171183173306497) (by decide)
  have m4911038083507045127173 := member C.perfect m127686990171183173306497 prime4911038083507045127173 (by decide) (by rw [s127686990171183173306497]; decide)
  have s4911038083507045127173 := simple_at C.perfect C.only m4911038083507045127173 (by decide : 2<4911038083507045127173) (by decide)
  exact (by decide : 29≠257) (C.only 29 OMA.FermatPathPrimes.p29 (by decide) (square C.perfect m4911038083507045127173 OMA.FermatPathPrimes.p29 (by decide) (by rw [s4911038083507045127173]; decide)))

private theorem no3at151 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬151∣padicValNat 2 n := by
  intro dv
  have m53058511043237064262021661839681 := begins C level (by decide : Odd 151) dv prime53058511043237064262021661839681 (by decide) (by decide +kernel)
  have s53058511043237064262021661839681 := simple_at C.perfect C.only m53058511043237064262021661839681 (by decide : 2<53058511043237064262021661839681) (by decide)
  have m609912029 := member C.perfect m53058511043237064262021661839681 prime609912029 (by decide) (by rw [s53058511043237064262021661839681]; decide)
  exact large_absent C m609912029 (by decide) (by decide) (by decide)

private theorem no3at157 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬157∣padicValNat 2 n := by
  intro dv
  have m2024020769633129857 := begins C level (by decide : Odd 157) dv prime2024020769633129857 (by decide) (by decide +kernel)
  have s2024020769633129857 := simple_at C.perfect C.only m2024020769633129857 (by decide : 2<2024020769633129857) (by decide)
  have m6059942424051287 := member C.perfect m2024020769633129857 prime6059942424051287 (by decide) (by rw [s2024020769633129857]; decide)
  exact large_absent C m6059942424051287 (by decide) (by decide) (by decide)

private theorem no3at163 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬163∣padicValNat 2 n := by
  intro dv
  have m41729 := begins C level (by decide : Odd 163) dv prime41729 (by decide) (by decide +kernel)
  exact large_absent C m41729 (by decide) (by decide) (by decide)

private theorem no3at169 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬169∣padicValNat 2 n := by
  intro dv
  have m3060929 := begins C level (by decide : Odd 169) dv prime3060929 (by decide) (by decide +kernel)
  exact large_absent C m3060929 (by decide) (by decide) (by decide)

private theorem no3at173 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬173∣padicValNat 2 n := by
  intro dv
  have m166081 := begins C level (by decide : Odd 173) dv prime166081 (by decide) (by decide +kernel)
  have s166081 := simple_at C.perfect C.only m166081 (by decide : 2<166081) (by decide)
  have m11863 := member C.perfect m166081 prime11863 (by decide) (by rw [s166081]; decide)
  have s11863 := simple_at C.perfect C.only m11863 (by decide : 2<11863) (by decide)
  have m1483 := member C.perfect m11863 prime1483 (by decide) (by rw [s11863]; decide)
  have s1483 := simple_at C.perfect C.only m1483 (by decide : 2<1483) (by decide)
  exact (by decide : 7≠257) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (collision C.perfect m1483 m166081 (by decide) OMA.FermatPathPrimes.p7 (by decide) (by rw [s1483]; decide) (by rw [s166081]; decide)))

private theorem no3at179 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬179∣padicValNat 2 n := by
  intro dv
  have m6925153 := begins C level (by decide : Odd 179) dv prime6925153 (by decide) (by decide +kernel)
  have s6925153 := simple_at C.perfect C.only m6925153 (by decide : 2<6925153) (by decide)
  have m17 := member C.perfect m6925153 OMA.FermatPathPrimes.p17 (by decide) (by rw [s6925153]; decide)
  have s17 := simple_at C.perfect C.only m17 (by decide : 2<17) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m17 OMA.FermatPathPrimes.p3 (by decide) (by rw [s17]; decide)))

private theorem no3at191 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬191∣padicValNat 2 n := by
  intro dv
  have m6113 := begins C level (by decide : Odd 191) dv prime6113 (by decide) (by decide +kernel)
  exact large_absent C m6113 (by decide) (by decide) (by decide)

private theorem no3at193 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬193∣padicValNat 2 n := by
  intro dv
  have m37057 := begins C level (by decide : Odd 193) dv prime37057 (by decide) (by decide +kernel)
  have s37057 := simple_at C.perfect C.only m37057 (by decide : 2<37057) (by decide)
  have m2647 := member C.perfect m37057 OMA.WidePathPrimes.p2647 (by decide) (by rw [s37057]; decide)
  have s2647 := simple_at C.perfect C.only m2647 (by decide : 2<2647) (by decide)
  have m331 := member C.perfect m2647 OMA.FermatPathPrimes.p331 (by decide) (by rw [s2647]; decide)
  have s331 := simple_at C.perfect C.only m331 (by decide : 2<331) (by decide)
  have m83 := member C.perfect m331 OMA.FermatPathPrimes.p83 (by decide) (by rw [s331]; decide)
  have s83 := simple_at C.perfect C.only m83 (by decide : 2<83) (by decide)
  exact (by decide : 7≠257) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (collision C.perfect m83 m37057 (by decide) OMA.FermatPathPrimes.p7 (by decide) (by rw [s83]; decide) (by rw [s37057]; decide)))

private theorem no3at211 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬211∣padicValNat 2 n := by
  intro dv
  have m94529 := begins C level (by decide : Odd 211) dv prime94529 (by decide) (by decide +kernel)
  exact large_absent C m94529 (by decide) (by decide) (by decide)

private theorem no3at223 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬223∣padicValNat 2 n := by
  intro dv
  have m784961 := begins C level (by decide : Odd 223) dv prime784961 (by decide) (by decide +kernel)
  exact large_absent C m784961 (by decide) (by decide) (by decide)

private theorem no3at227 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬227∣padicValNat 2 n := by
  intro dv
  have m50849 := begins C level (by decide : Odd 227) dv prime50849 (by decide) (by decide +kernel)
  exact large_absent C m50849 (by decide) (by decide) (by decide)

private theorem no3at229 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬229∣padicValNat 2 n := by
  intro dv
  have m43969 := begins C level (by decide : Odd 229) dv prime43969 (by decide) (by decide +kernel)
  have s43969 := simple_at C.perfect C.only m43969 (by decide : 2<43969) (by decide)
  have m4397 := member C.perfect m43969 prime4397 (by decide) (by rw [s43969]; decide)
  exact large_absent C m4397 (by decide) (by decide) (by decide)

private theorem no3at233 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬233∣padicValNat 2 n := by
  intro dv
  have m7457 := begins C level (by decide : Odd 233) dv prime7457 (by decide) (by decide +kernel)
  exact large_absent C m7457 (by decide) (by decide) (by decide)

private theorem no3at239 {n : ℕ} (C : Case n 257) (level : padicValNat 2 n%(2*2^3)=2^3) : ¬239∣padicValNat 2 n := by
  intro dv
  have m7649 := begins C level (by decide : Odd 239) dv prime7649 (by decide) (by decide +kernel)
  exact large_absent C m7649 (by decide) (by decide) (by decide)

def blocked3 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,169,173,179,191,193,211,223,227,229,233,239}

theorem omit3 {n d : ℕ} (C : Case n 257) (lv : padicValNat 2 n%(2*2^3)=2^3) (idx : d∈blocked3) : ¬d∣padicValNat 2 n := by
  simp only [blocked3,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no3at3 C lv
  · exact no3at5 C lv
  · exact no3at7 C lv
  · exact no3at11 C lv
  · exact no3at13 C lv
  · exact no3at17 C lv
  · exact no3at19 C lv
  · exact no3at23 C lv
  · exact no3at29 C lv
  · exact no3at31 C lv
  · exact no3at37 C lv
  · exact no3at41 C lv
  · exact no3at43 C lv
  · exact no3at47 C lv
  · exact no3at53 C lv
  · exact no3at59 C lv
  · exact no3at67 C lv
  · exact no3at71 C lv
  · exact no3at73 C lv
  · exact no3at79 C lv
  · exact no3at83 C lv
  · exact no3at89 C lv
  · exact no3at97 C lv
  · exact no3at101 C lv
  · exact no3at103 C lv
  · exact no3at107 C lv
  · exact no3at109 C lv
  · exact no3at113 C lv
  · exact no3at127 C lv
  · exact no3at131 C lv
  · exact no3at137 C lv
  · exact no3at139 C lv
  · exact no3at149 C lv
  · exact no3at151 C lv
  · exact no3at157 C lv
  · exact no3at163 C lv
  · exact no3at169 C lv
  · exact no3at173 C lv
  · exact no3at179 C lv
  · exact no3at191 C lv
  · exact no3at193 C lv
  · exact no3at211 C lv
  · exact no3at223 C lv
  · exact no3at227 C lv
  · exact no3at229 C lv
  · exact no3at233 C lv
  · exact no3at239 C lv

private theorem no4at3 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬3∣padicValNat 2 n := by
  intro dv
  have m193 := begins C level (by decide : Odd 3) dv OMA.FermatPathPrimes.p193 (by decide) (by decide +kernel)
  have s193 := simple_at C.perfect C.only m193 (by decide : 2<193) (by decide)
  have m97 := member C.perfect m193 OMA.FermatPathPrimes.p97 (by decide) (by rw [s193]; decide)
  have s97 := simple_at C.perfect C.only m97 (by decide : 2<97) (by decide)
  exact (by decide : 7≠65537) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m97 OMA.FermatPathPrimes.p7 (by decide) (by rw [s97]; decide)))

private theorem no4at5 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬5∣padicValNat 2 n := by
  intro dv
  have m414721 := begins C level (by decide : Odd 5) dv prime414721 (by decide) (by decide +kernel)
  have s414721 := simple_at C.perfect C.only m414721 (by decide : 2<414721) (by decide)
  have m2693 := member C.perfect m414721 OMA.SevenMultPrimes.p2693 (by decide) (by rw [s414721]; decide)
  exact large_absent C m2693 (by decide) (by decide) (by decide)

private theorem no4at7 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬7∣padicValNat 2 n := by
  intro dv
  have m449 := begins C level (by decide : Odd 7) dv OMA.SparsePowerPrimes.p449 (by decide) (by decide +kernel)
  exact large_absent C m449 (by decide) (by decide) (by decide)

private theorem no4at11 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬11∣padicValNat 2 n := by
  intro dv
  have m5304641 := begins C level (by decide : Odd 11) dv prime5304641 (by decide) (by decide +kernel)
  exact large_absent C m5304641 (by decide) (by decide) (by decide)

private theorem no4at13 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬13∣padicValNat 2 n := by
  intro dv
  have m928513 := begins C level (by decide : Odd 13) dv prime928513 (by decide) (by decide +kernel)
  have s928513 := simple_at C.perfect C.only m928513 (by decide : 2<928513) (by decide)
  have m464257 := member C.perfect m928513 prime464257 (by decide) (by rw [s928513]; decide)
  have s464257 := simple_at C.perfect C.only m464257 (by decide : 2<464257) (by decide)
  have m232129 := member C.perfect m464257 prime232129 (by decide) (by rw [s464257]; decide)
  have s232129 := simple_at C.perfect C.only m232129 (by decide : 2<232129) (by decide)
  have m139 := member C.perfect m232129 OMA.FermatPathPrimes.p139 (by decide) (by rw [s232129]; decide)
  have s139 := simple_at C.perfect C.only m139 (by decide : 2<139) (by decide)
  exact (by decide : 5≠65537) (C.only 5 OMA.FermatPathPrimes.p5 (by decide) (collision C.perfect m139 m232129 (by decide) OMA.FermatPathPrimes.p5 (by decide) (by rw [s139]; decide) (by rw [s232129]; decide)))

private theorem no4at17 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬17∣padicValNat 2 n := by
  intro dv
  have m5441 := begins C level (by decide : Odd 17) dv OMA.SevenMultPrimes.p5441 (by decide) (by decide +kernel)
  exact large_absent C m5441 (by decide) (by decide) (by decide)

private theorem no4at19 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬19∣padicValNat 2 n := by
  intro dv
  have m7798338113 := begins C level (by decide : Odd 19) dv prime7798338113 (by decide) (by decide +kernel)
  exact large_absent C m7798338113 (by decide) (by decide) (by decide)

private theorem no4at23 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬23∣padicValNat 2 n := by
  intro dv
  have m76392570609857 := begins C level (by decide : Odd 23) dv prime76392570609857 (by decide) (by decide +kernel)
  exact large_absent C m76392570609857 (by decide) (by decide) (by decide)

private theorem no4at29 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬29∣padicValNat 2 n := by
  intro dv
  have m748264961 := begins C level (by decide : Odd 29) dv prime748264961 (by decide) (by decide +kernel)
  exact large_absent C m748264961 (by decide) (by decide) (by decide)

private theorem no4at31 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬31∣padicValNat 2 n := by
  intro dv
  have m251969 := begins C level (by decide : Odd 31) dv prime251969 (by decide) (by decide +kernel)
  exact large_absent C m251969 (by decide) (by decide) (by decide)

private theorem no4at41 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬41∣padicValNat 2 n := by
  intro dv
  have m47402561 := begins C level (by decide : Odd 41) dv prime47402561 (by decide) (by decide +kernel)
  exact large_absent C m47402561 (by decide) (by decide) (by decide)

private theorem no4at43 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬43∣padicValNat 2 n := by
  intro dv
  have m2753 := begins C level (by decide : Odd 43) dv OMA.SevenMultPrimes.p2753 (by decide) (by decide +kernel)
  exact large_absent C m2753 (by decide) (by decide) (by decide)

private theorem no4at47 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬47∣padicValNat 2 n := by
  intro dv
  have m4087873 := begins C level (by decide : Odd 47) dv prime4087873 (by decide) (by decide +kernel)
  have s4087873 := simple_at C.perfect C.only m4087873 (by decide : 2<4087873) (by decide)
  exact (by decide : 7≠65537) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m4087873 OMA.FermatPathPrimes.p7 (by decide) (by rw [s4087873]; decide)))

private theorem no4at53 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬53∣padicValNat 2 n := by
  intro dv
  have m528209783809 := begins C level (by decide : Odd 53) dv prime528209783809 (by decide) (by decide +kernel)
  have s528209783809 := simple_at C.perfect C.only m528209783809 (by decide : 2<528209783809) (by decide)
  have m35908211 := member C.perfect m528209783809 prime35908211 (by decide) (by rw [s528209783809]; decide)
  exact large_absent C m35908211 (by decide) (by decide) (by decide)

private theorem no4at61 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬61∣padicValNat 2 n := by
  intro dv
  have m361526017 := begins C level (by decide : Odd 61) dv prime361526017 (by decide) (by decide +kernel)
  have s361526017 := simple_at C.perfect C.only m361526017 (by decide : 2<361526017) (by decide)
  exact (by decide : 7≠65537) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m361526017 OMA.FermatPathPrimes.p7 (by decide) (by rw [s361526017]; decide)))

private theorem no4at67 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬67∣padicValNat 2 n := by
  intro dv
  have m107201 := begins C level (by decide : Odd 67) dv prime107201 (by decide) (by decide +kernel)
  exact large_absent C m107201 (by decide) (by decide) (by decide)

private theorem no4at71 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬71∣padicValNat 2 n := by
  intro dv
  have m9168689293924594269435012699390053650369 := begins C level (by decide : Odd 71) dv prime9168689293924594269435012699390053650369 (by decide) (by decide +kernel)
  have s9168689293924594269435012699390053650369 := simple_at C.perfect C.only m9168689293924594269435012699390053650369 (by decide : 2<9168689293924594269435012699390053650369) (by decide)
  have m941 := member C.perfect m9168689293924594269435012699390053650369 OMA.SevenMultPrimes.p941 (by decide) (by rw [s9168689293924594269435012699390053650369]; decide)
  exact large_absent C m941 (by decide) (by decide) (by decide)

private theorem no4at73 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬73∣padicValNat 2 n := by
  intro dv
  have m4673 := begins C level (by decide : Odd 73) dv prime4673 (by decide) (by decide +kernel)
  exact large_absent C m4673 (by decide) (by decide) (by decide)

private theorem no4at83 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬83∣padicValNat 2 n := by
  intro dv
  have m15937 := begins C level (by decide : Odd 83) dv prime15937 (by decide) (by decide +kernel)
  have s15937 := simple_at C.perfect C.only m15937 (by decide : 2<15937) (by decide)
  have m613 := member C.perfect m15937 prime613 (by decide) (by rw [s15937]; decide)
  have s613 := simple_at C.perfect C.only m613 (by decide : 2<613) (by decide)
  have m307 := member C.perfect m613 OMA.SparsePowerPrimes.p307 (by decide) (by rw [s613]; decide)
  have s307 := simple_at C.perfect C.only m307 (by decide : 2<307) (by decide)
  have m13 := member C.perfect m15937 OMA.FermatPathPrimes.p13 (by decide) (by rw [s15937]; decide)
  have s13 := simple_at C.perfect C.only m13 (by decide : 2<13) (by decide)
  exact (by decide : 7≠65537) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (collision C.perfect m307 m13 (by decide) OMA.FermatPathPrimes.p7 (by decide) (by rw [s307]; decide) (by rw [s13]; decide)))

private theorem no4at89 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬89∣padicValNat 2 n := by
  intro dv
  have m73464178473865711374011713 := begins C level (by decide : Odd 89) dv prime73464178473865711374011713 (by decide) (by decide +kernel)
  have s73464178473865711374011713 := simple_at C.perfect C.only m73464178473865711374011713 (by decide : 2<73464178473865711374011713) (by decide)
  have m179 := member C.perfect m73464178473865711374011713 OMA.FermatPathPrimes.p179 (by decide) (by rw [s73464178473865711374011713]; decide)
  have s179 := simple_at C.perfect C.only m179 (by decide : 2<179) (by decide)
  exact (by decide : 3≠65537) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m179 OMA.FermatPathPrimes.p3 (by decide) (by rw [s179]; decide)))

private theorem no4at97 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬97∣padicValNat 2 n := by
  intro dv
  have m155201 := begins C level (by decide : Odd 97) dv prime155201 (by decide) (by decide +kernel)
  exact large_absent C m155201 (by decide) (by decide) (by decide)

private theorem no4at109 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬109∣padicValNat 2 n := by
  intro dv
  have m6977 := begins C level (by decide : Odd 109) dv prime6977 (by decide) (by decide +kernel)
  exact large_absent C m6977 (by decide) (by decide) (by decide)

private theorem no4at131 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬131∣padicValNat 2 n := by
  intro dv
  have m67073 := begins C level (by decide : Odd 131) dv prime67073 (by decide) (by decide +kernel)
  exact large_absent C m67073 (by decide) (by decide) (by decide)

private theorem no4at139 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬139∣padicValNat 2 n := by
  intro dv
  have m26180929 := begins C level (by decide : Odd 139) dv prime26180929 (by decide) (by decide +kernel)
  have s26180929 := simple_at C.perfect C.only m26180929 (by decide : 2<26180929) (by decide)
  have m2618093 := member C.perfect m26180929 prime2618093 (by decide) (by rw [s26180929]; decide)
  exact large_absent C m2618093 (by decide) (by decide) (by decide)

private theorem no4at173 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬173∣padicValNat 2 n := by
  intro dv
  have m265729 := begins C level (by decide : Odd 173) dv prime265729 (by decide) (by decide +kernel)
  have s265729 := simple_at C.perfect C.only m265729 (by decide : 2<265729) (by decide)
  have m26573 := member C.perfect m265729 prime26573 (by decide) (by rw [s265729]; decide)
  exact large_absent C m26573 (by decide) (by decide) (by decide)

private theorem no4at179 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬179∣padicValNat 2 n := by
  intro dv
  have m366593 := begins C level (by decide : Odd 179) dv prime366593 (by decide) (by decide +kernel)
  exact large_absent C m366593 (by decide) (by decide) (by decide)

private theorem no4at191 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬191∣padicValNat 2 n := by
  intro dv
  have m61121 := begins C level (by decide : Odd 191) dv prime61121 (by decide) (by decide +kernel)
  exact large_absent C m61121 (by decide) (by decide) (by decide)

private theorem no4at197 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬197∣padicValNat 2 n := by
  intro dv
  have m12998849 := begins C level (by decide : Odd 197) dv prime12998849 (by decide) (by decide +kernel)
  exact large_absent C m12998849 (by decide) (by decide) (by decide)

private theorem no4at229 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬229∣padicValNat 2 n := by
  intro dv
  have m14657 := begins C level (by decide : Odd 229) dv prime14657 (by decide) (by decide +kernel)
  exact large_absent C m14657 (by decide) (by decide) (by decide)

private theorem no4at241 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬241∣padicValNat 2 n := by
  intro dv
  have m1125953 := begins C level (by decide : Odd 241) dv prime1125953 (by decide) (by decide +kernel)
  exact large_absent C m1125953 (by decide) (by decide) (by decide)

private theorem no4at251 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬251∣padicValNat 2 n := by
  intro dv
  have m144577 := begins C level (by decide : Odd 251) dv prime144577 (by decide) (by decide +kernel)
  have s144577 := simple_at C.perfect C.only m144577 (by decide : 2<144577) (by decide)
  have m449 := member C.perfect m144577 OMA.SparsePowerPrimes.p449 (by decide) (by rw [s144577]; decide)
  exact large_absent C m449 (by decide) (by decide) (by decide)

private theorem no4at257 {n : ℕ} (C : Case n 65537) (level : padicValNat 2 n%(2*2^4)=2^4) : ¬257∣padicValNat 2 n := by
  intro dv
  have m82241 := begins C level (by decide : Odd 257) dv prime82241 (by decide) (by decide +kernel)
  exact large_absent C m82241 (by decide) (by decide) (by decide)

def blocked4 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,41,43,47,53,61,67,71,73,83,89,97,109,131,139,173,179,191,197,229,241,251,257}

theorem omit4 {n d : ℕ} (C : Case n 65537) (lv : padicValNat 2 n%(2*2^4)=2^4) (idx : d∈blocked4) : ¬d∣padicValNat 2 n := by
  simp only [blocked4,Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no4at3 C lv
  · exact no4at5 C lv
  · exact no4at7 C lv
  · exact no4at11 C lv
  · exact no4at13 C lv
  · exact no4at17 C lv
  · exact no4at19 C lv
  · exact no4at23 C lv
  · exact no4at29 C lv
  · exact no4at31 C lv
  · exact no4at41 C lv
  · exact no4at43 C lv
  · exact no4at47 C lv
  · exact no4at53 C lv
  · exact no4at61 C lv
  · exact no4at67 C lv
  · exact no4at71 C lv
  · exact no4at73 C lv
  · exact no4at83 C lv
  · exact no4at89 C lv
  · exact no4at97 C lv
  · exact no4at109 C lv
  · exact no4at131 C lv
  · exact no4at139 C lv
  · exact no4at173 C lv
  · exact no4at179 C lv
  · exact no4at191 C lv
  · exact no4at197 C lv
  · exact no4at229 C lv
  · exact no4at241 C lv
  · exact no4at251 C lv
  · exact no4at257 C lv

end OMA.FermatPaths.NamedDivisors
#print axioms OMA.FermatPaths.NamedDivisors.omit2
#print axioms OMA.FermatPaths.NamedDivisors.omit3
#print axioms OMA.FermatPaths.NamedDivisors.omit4
