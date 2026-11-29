import DayEvenOddComponent
import DayWidePathPrimes
namespace OMA.FermatPaths.NamedMultiplicity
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
private theorem prime41761 : Nat.Prime 41761 := verifiedWidePrime 41761 19 5 [3, 3, 5, 29] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime18913 : Nat.Prime 18913 := verifiedWidePrime 18913 7 5 [3, 197] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime138497 : Nat.Prime 138497 := verifiedWidePrime 138497 3 8 [541] (by decide) (by decide) ⟨OMA.SevenMultPrimes.p541,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3329 : Nat.Prime 3329 := verifiedWidePrime 3329 3 8 [13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime146477 : Nat.Prime 146477 := verifiedWidePrime 146477 2 2 [11, 3329] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,prime3329,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6115414751 : Nat.Prime 6115414751 := verifiedWidePrime 6115414751 19 1 [5, 5, 5, 167, 146477] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p167,prime146477,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime150292432920577 : Nat.Prime 150292432920577 := verifiedWidePrime 150292432920577 5 13 [3, 6115414751] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,prime6115414751,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime43721 : Nat.Prime 43721 := verifiedWidePrime 43721 3 3 [5, 1093] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.SevenMultPrimes.p1093,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime87443 : Nat.Prime 87443 := verifiedWidePrime 87443 2 1 [43721] (by decide) (by decide) ⟨prime43721,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1709 : Nat.Prime 1709 := verifiedWidePrime 1709 3 2 [7, 61] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p61,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime52556480513 : Nat.Prime 52556480513 := verifiedWidePrime 52556480513 3 14 [1709, 1877] (by decide) (by decide) ⟨prime1709,OMA.WidePathPrimes.p1877,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4169729 : Nat.Prime 4169729 := verifiedWidePrime 4169729 3 13 [509] (by decide) (by decide) ⟨OMA.SparsePowerPrimes.p509,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime330301441 : Nat.Prime 330301441 := verifiedWidePrime 330301441 22 20 [3, 3, 5, 7] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p7,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25409 : Nat.Prime 25409 := verifiedWidePrime 25409 3 6 [397] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p397,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime25601 : Nat.Prime 25601 := verifiedWidePrime 25601 3 10 [5, 5] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime40961 : Nat.Prime 40961 := verifiedWidePrime 40961 3 13 [5] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime319489 : Nat.Prime 319489 := verifiedWidePrime 319489 23 13 [3, 13] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p13,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime124665857 : Nat.Prime 124665857 := verifiedWidePrime 124665857 3 14 [7, 1087] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.SevenMultPrimes.p1087,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime11272193 : Nat.Prime 11272193 := verifiedWidePrime 11272193 3 18 [43] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p43,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime786433 : Nat.Prime 786433 := verifiedWidePrime 786433 10 18 [3] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime35747 : Nat.Prime 35747 := verifiedWidePrime 35747 2 1 [61, 293] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p61,OMA.SevenMultPrimes.p293,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime409993217 : Nat.Prime 409993217 := verifiedWidePrime 409993217 3 20 [17, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime26214401 : Nat.Prime 26214401 := verifiedWidePrime 26214401 3 20 [5, 5] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p5,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime715128833 : Nat.Prime 715128833 := verifiedWidePrime 715128833 3 21 [11, 31] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p11,OMA.FermatPathPrimes.p31,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime10410262529 : Nat.Prime 10410262529 := verifiedWidePrime 10410262529 3 23 [17, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime1499 : Nat.Prime 1499 := verifiedWidePrime 1499 2 1 [7, 107] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p107,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4365089 : Nat.Prime 4365089 := verifiedWidePrime 4365089 12 5 [7, 13, 1499] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p7,OMA.FermatPathPrimes.p13,prime1499,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2131 : Nat.Prime 2131 := verifiedWidePrime 2131 2 1 [3, 5, 71] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime14379237889 : Nat.Prime 14379237889 := verifiedWidePrime 14379237889 29 9 [3, 23, 191, 2131] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,OMA.SparsePowerPrimes.p191,prime2131,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime427327 : Nat.Prime 427327 := verifiedWidePrime 427327 3 1 [3, 67, 1063] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p67,OMA.FermatPathPrimes.p1063,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2478250459649 : Nat.Prime 2478250459649 := verifiedWidePrime 2478250459649 3 9 [47, 241, 427327] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p241,prime427327,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime70657 : Nat.Prime 70657 := verifiedWidePrime 70657 7 10 [3, 23] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime341114881 : Nat.Prime 341114881 := verifiedWidePrime 341114881 11 16 [3, 5, 347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p347,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime170557441 : Nat.Prime 170557441 := verifiedWidePrime 170557441 11 15 [3, 5, 347] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p5,OMA.SparsePowerPrimes.p347,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime6863 : Nat.Prime 6863 := verifiedWidePrime 6863 5 1 [47, 73] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p47,OMA.FermatPathPrimes.p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime730882049 : Nat.Prime 730882049 := verifiedWidePrime 730882049 3 13 [13, 6863] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p13,prime6863,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime4513793 : Nat.Prime 4513793 := verifiedWidePrime 4513793 3 13 [19, 29] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p19,OMA.FermatPathPrimes.p29,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime3604481 : Nat.Prime 3604481 := verifiedWidePrime 3604481 3 16 [5, 11] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p5,OMA.FermatPathPrimes.p11,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime2967994369 : Nat.Prime 2967994369 := verifiedWidePrime 2967994369 13 19 [3, 3, 17, 37] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p3,OMA.FermatPathPrimes.p17,OMA.FermatPathPrimes.p37,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem prime211812353 : Nat.Prime 211812353 := verifiedWidePrime 211812353 3 21 [101] (by decide) (by decide) ⟨OMA.FermatPathPrimes.p101,True.intro⟩ (by decide +kernel) (by decide +kernel)

structure Case (n z : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  only : Only n z
  mem : z∈n.primeFactors
  gt : 3<z
  even : Even (n.factorization z)

private theorem layer_hits {n z j p : ℕ} (C : Case n z) (level : n.factorization z%(2*2^j)=2^j)
    (hit : (iterSquare p z j+1)%p=0) : p∣component n z := by
  have d : p∣z^(2^j)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [iter_spec,Nat.mod_add_mod] using hit
  simpa only [component,Nat.add_comm 1] using d.trans (layer_divisor (z:=z) level)

private theorem no17at1 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^1)≠2^1 := by
  intro level
  have hit := layer_hits (p:=5) C level (by decide +kernel)
  exact (by decide : 5%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p5 (by decide) hit)

private theorem no17at2 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^2)≠2^2 := by
  intro level
  have hit := layer_hits (p:=41761) C level (by decide +kernel)
  have m41761 := member C.perfect C.mem prime41761 (by decide) hit
  have s41761 := simple_at C.perfect C.only m41761 (by decide : 2<41761) (by decide)
  have m157 := member C.perfect m41761 OMA.SparsePowerPrimes.p157 (by decide) (by rw [s41761]; decide)
  have s157 := simple_at C.perfect C.only m157 (by decide : 2<157) (by decide)
  have m79 := member C.perfect m157 OMA.FermatPathPrimes.p79 (by decide) (by rw [s157]; decide)
  have s79 := simple_at C.perfect C.only m79 (by decide : 2<79) (by decide)
  have m19 := member C.perfect m41761 OMA.FermatPathPrimes.p19 (by decide) (by rw [s41761]; decide)
  have s19 := simple_at C.perfect C.only m19 (by decide : 2<19) (by decide)
  exact (by decide : 5≠17) (C.only 5 OMA.FermatPathPrimes.p5 (by decide) (collision C.perfect m79 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) (by rw [s79]; decide) (by rw [s19]; decide)))

private theorem no17at3 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^3)≠2^3 := by
  intro level
  have hit := layer_hits (p:=18913) C level (by decide +kernel)
  have m18913 := member C.perfect C.mem prime18913 (by decide) hit
  have s18913 := simple_at C.perfect C.only m18913 (by decide : 2<18913) (by decide)
  exact (by decide : 7≠17) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m18913 OMA.FermatPathPrimes.p7 (by decide) (by rw [s18913]; decide)))

private theorem no17at4 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^4)≠2^4 := by
  intro level
  have hit := layer_hits (p:=257) C level (by decide +kernel)
  exact (by decide : 257%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p257 (by decide) hit)

private theorem no17at5 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^5)≠2^5 := by
  intro level
  have hit := layer_hits (p:=1409) C level (by decide +kernel)
  exact (by decide : 1409%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p1409 (by decide) hit)

private theorem no17at6 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^6)≠2^6 := by
  intro level
  have hit := layer_hits (p:=138497) C level (by decide +kernel)
  exact (by decide : 138497%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime138497 (by decide) hit)

private theorem no17at7 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^7)≠2^7 := by
  intro level
  have hit := layer_hits (p:=3329) C level (by decide +kernel)
  exact (by decide : 3329%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime3329 (by decide) hit)

private theorem no17at8 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^8)≠2^8 := by
  intro level
  have hit := layer_hits (p:=150292432920577) C level (by decide +kernel)
  have m150292432920577 := member C.perfect C.mem prime150292432920577 (by decide) hit
  have s150292432920577 := simple_at C.perfect C.only m150292432920577 (by decide : 2<150292432920577) (by decide)
  have m87443 := member C.perfect m150292432920577 prime87443 (by decide) (by rw [s150292432920577]; decide)
  have s87443 := simple_at C.perfect C.only m87443 (by decide : 2<87443) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m87443 OMA.FermatPathPrimes.p3 (by decide) (by rw [s87443]; decide)))

private theorem no17at11 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^11)≠2^11 := by
  intro level
  have hit := layer_hits (p:=52556480513) C level (by decide +kernel)
  exact (by decide : 52556480513%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime52556480513 (by decide) hit)

private theorem no17at12 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^12)≠2^12 := by
  intro level
  have hit := layer_hits (p:=4169729) C level (by decide +kernel)
  exact (by decide : 4169729%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime4169729 (by decide) hit)

private theorem no17at13 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^13)≠2^13 := by
  intro level
  have hit := layer_hits (p:=65537) C level (by decide +kernel)
  exact (by decide : 65537%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p65537 (by decide) hit)

private theorem no17at17 {n : ℕ} (C : Case n 17) : n.factorization 17%(2*2^17)≠2^17 := by
  intro level
  have hit := layer_hits (p:=330301441) C level (by decide +kernel)
  have m330301441 := member C.perfect C.mem prime330301441 (by decide) hit
  have s330301441 := simple_at C.perfect C.only m330301441 (by decide : 2<330301441) (by decide)
  have m251 := member C.perfect m330301441 OMA.FermatPathPrimes.p251 (by decide) (by rw [s330301441]; decide)
  have s251 := simple_at C.perfect C.only m251 (by decide : 2<251) (by decide)
  exact (by decide : 3≠17) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m251 OMA.FermatPathPrimes.p3 (by decide) (by rw [s251]; decide)))

theorem bound17 {n : ℕ} (C : Case n 17) : 512∣n.factorization 17 := by
  have d2 := even_iff_two_dvd.mp C.even
  have d4 : 4∣n.factorization 17 := by
    have bad := no17at1 C
    clear * - d2 bad
    change n.factorization 17%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 17 := by
    have bad := no17at2 C
    clear * - d4 bad
    change n.factorization 17%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 17 := by
    have bad := no17at3 C
    clear * - d8 bad
    change n.factorization 17%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 17 := by
    have bad := no17at4 C
    clear * - d16 bad
    change n.factorization 17%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 17 := by
    have bad := no17at5 C
    clear * - d32 bad
    change n.factorization 17%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 17 := by
    have bad := no17at6 C
    clear * - d64 bad
    change n.factorization 17%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 17 := by
    have bad := no17at7 C
    clear * - d128 bad
    change n.factorization 17%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 17 := by
    have bad := no17at8 C
    clear * - d256 bad
    change n.factorization 17%512≠256 at bad
    omega
  exact d512

theorem exclusions17 {n j : ℕ} (C : Case n 17) (idx : j∈({1,2,3,4,5,6,7,8,11,12,13,17}:Finset ℕ)) : n.factorization 17%(2*2^j)≠2^j := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no17at1 C
  · exact no17at2 C
  · exact no17at3 C
  · exact no17at4 C
  · exact no17at5 C
  · exact no17at6 C
  · exact no17at7 C
  · exact no17at8 C
  · exact no17at11 C
  · exact no17at12 C
  · exact no17at13 C
  · exact no17at17 C

private theorem no257at1 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^1)≠2^1 := by
  intro level
  have hit := layer_hits (p:=5) C level (by decide +kernel)
  exact (by decide : 5%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p5 (by decide) hit)

private theorem no257at2 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^2)≠2^2 := by
  intro level
  have hit := layer_hits (p:=17) C level (by decide +kernel)
  exact (by decide : 17%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p17 (by decide) hit)

private theorem no257at3 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^3)≠2^3 := by
  intro level
  have hit := layer_hits (p:=1601) C level (by decide +kernel)
  exact (by decide : 1601%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p1601 (by decide) hit)

private theorem no257at4 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^4)≠2^4 := by
  intro level
  have hit := layer_hits (p:=25409) C level (by decide +kernel)
  exact (by decide : 25409%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime25409 (by decide) hit)

private theorem no257at5 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^5)≠2^5 := by
  intro level
  have hit := layer_hits (p:=65537) C level (by decide +kernel)
  exact (by decide : 65537%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p65537 (by decide) hit)

private theorem no257at6 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^6)≠2^6 := by
  intro level
  have hit := layer_hits (p:=769) C level (by decide +kernel)
  have m769 := member C.perfect C.mem OMA.SparsePowerPrimes.p769 (by decide) hit
  have s769 := simple_at C.perfect C.only m769 (by decide : 2<769) (by decide)
  have m11 := member C.perfect m769 OMA.FermatPathPrimes.p11 (by decide) (by rw [s769]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m769 OMA.FermatPathPrimes.p5 (by decide) (by rw [s769]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no257at7 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^7)≠2^7 := by
  intro level
  have hit := layer_hits (p:=7681) C level (by decide +kernel)
  have m7681 := member C.perfect C.mem OMA.SparsePowerPrimes.p7681 (by decide) hit
  have s7681 := simple_at C.perfect C.only m7681 (by decide : 2<7681) (by decide)
  have m167 := member C.perfect m7681 OMA.FermatPathPrimes.p167 (by decide) (by rw [s7681]; decide)
  have s167 := simple_at C.perfect C.only m167 (by decide : 2<167) (by decide)
  have m23 := member C.perfect m7681 OMA.FermatPathPrimes.p23 (by decide) (by rw [s7681]; decide)
  have s23 := simple_at C.perfect C.only m23 (by decide : 2<23) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m167 m23 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s167]; decide) (by rw [s23]; decide)))

private theorem no257at8 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^8)≠2^8 := by
  intro level
  have hit := layer_hits (p:=25601) C level (by decide +kernel)
  exact (by decide : 25601%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime25601 (by decide) hit)

private theorem no257at9 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^9)≠2^9 := by
  intro level
  have hit := layer_hits (p:=40961) C level (by decide +kernel)
  exact (by decide : 40961%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime40961 (by decide) hit)

private theorem no257at11 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^11)≠2^11 := by
  intro level
  have hit := layer_hits (p:=114689) C level (by decide +kernel)
  exact (by decide : 114689%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p114689 (by decide) hit)

private theorem no257at12 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^12)≠2^12 := by
  intro level
  have hit := layer_hits (p:=319489) C level (by decide +kernel)
  have m319489 := member C.perfect C.mem prime319489 (by decide) hit
  have s319489 := simple_at C.perfect C.only m319489 (by decide : 2<319489) (by decide)
  have m743 := member C.perfect m319489 OMA.FermatPathPrimes.p743 (by decide) (by rw [s319489]; decide)
  have s743 := simple_at C.perfect C.only m743 (by decide : 2<743) (by decide)
  have m5 := member C.perfect m319489 OMA.FermatPathPrimes.p5 (by decide) (by rw [s319489]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m743 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s743]; decide) (by rw [s5]; decide)))

private theorem no257at13 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^13)≠2^13 := by
  intro level
  have hit := layer_hits (p:=124665857) C level (by decide +kernel)
  exact (by decide : 124665857%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime124665857 (by decide) hit)

private theorem no257at14 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^14)≠2^14 := by
  intro level
  have hit := layer_hits (p:=163841) C level (by decide +kernel)
  exact (by decide : 163841%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p163841 (by decide) hit)

private theorem no257at15 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^15)≠2^15 := by
  intro level
  have hit := layer_hits (p:=11272193) C level (by decide +kernel)
  exact (by decide : 11272193%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime11272193 (by decide) hit)

private theorem no257at16 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^16)≠2^16 := by
  intro level
  have hit := layer_hits (p:=786433) C level (by decide +kernel)
  have m786433 := member C.perfect C.mem prime786433 (by decide) hit
  have s786433 := simple_at C.perfect C.only m786433 (by decide : 2<786433) (by decide)
  have m35747 := member C.perfect m786433 prime35747 (by decide) (by rw [s786433]; decide)
  have s35747 := simple_at C.perfect C.only m35747 (by decide : 2<35747) (by decide)
  exact (by decide : 3≠257) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m35747 OMA.FermatPathPrimes.p3 (by decide) (by rw [s35747]; decide)))

private theorem no257at17 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^17)≠2^17 := by
  intro level
  have hit := layer_hits (p:=409993217) C level (by decide +kernel)
  exact (by decide : 409993217%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime409993217 (by decide) hit)

private theorem no257at18 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^18)≠2^18 := by
  intro level
  have hit := layer_hits (p:=26214401) C level (by decide +kernel)
  exact (by decide : 26214401%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime26214401 (by decide) hit)

private theorem no257at20 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^20)≠2^20 := by
  intro level
  have hit := layer_hits (p:=715128833) C level (by decide +kernel)
  exact (by decide : 715128833%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime715128833 (by decide) hit)

private theorem no257at21 {n : ℕ} (C : Case n 257) : n.factorization 257%(2*2^21)≠2^21 := by
  intro level
  have hit := layer_hits (p:=10410262529) C level (by decide +kernel)
  exact (by decide : 10410262529%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime10410262529 (by decide) hit)

theorem bound257 {n : ℕ} (C : Case n 257) : 1024∣n.factorization 257 := by
  have d2 := even_iff_two_dvd.mp C.even
  have d4 : 4∣n.factorization 257 := by
    have bad := no257at1 C
    clear * - d2 bad
    change n.factorization 257%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 257 := by
    have bad := no257at2 C
    clear * - d4 bad
    change n.factorization 257%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 257 := by
    have bad := no257at3 C
    clear * - d8 bad
    change n.factorization 257%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 257 := by
    have bad := no257at4 C
    clear * - d16 bad
    change n.factorization 257%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 257 := by
    have bad := no257at5 C
    clear * - d32 bad
    change n.factorization 257%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 257 := by
    have bad := no257at6 C
    clear * - d64 bad
    change n.factorization 257%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 257 := by
    have bad := no257at7 C
    clear * - d128 bad
    change n.factorization 257%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 257 := by
    have bad := no257at8 C
    clear * - d256 bad
    change n.factorization 257%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 257 := by
    have bad := no257at9 C
    clear * - d512 bad
    change n.factorization 257%1024≠512 at bad
    omega
  exact d1024

theorem exclusions257 {n j : ℕ} (C : Case n 257) (idx : j∈({1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20,21}:Finset ℕ)) : n.factorization 257%(2*2^j)≠2^j := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no257at1 C
  · exact no257at2 C
  · exact no257at3 C
  · exact no257at4 C
  · exact no257at5 C
  · exact no257at6 C
  · exact no257at7 C
  · exact no257at8 C
  · exact no257at9 C
  · exact no257at11 C
  · exact no257at12 C
  · exact no257at13 C
  · exact no257at14 C
  · exact no257at15 C
  · exact no257at16 C
  · exact no257at17 C
  · exact no257at18 C
  · exact no257at20 C
  · exact no257at21 C

private theorem no65537at1 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^1)≠2^1 := by
  intro level
  have hit := layer_hits (p:=5) C level (by decide +kernel)
  exact (by decide : 5%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p5 (by decide) hit)

private theorem no65537at2 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^2)≠2^2 := by
  intro level
  have hit := layer_hits (p:=17) C level (by decide +kernel)
  exact (by decide : 17%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p17 (by decide) hit)

private theorem no65537at3 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^3)≠2^3 := by
  intro level
  have hit := layer_hits (p:=257) C level (by decide +kernel)
  exact (by decide : 257%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.FermatPathPrimes.p257 (by decide) hit)

private theorem no65537at4 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^4)≠2^4 := by
  intro level
  have hit := layer_hits (p:=4365089) C level (by decide +kernel)
  exact (by decide : 4365089%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime4365089 (by decide) hit)

private theorem no65537at5 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^5)≠2^5 := by
  intro level
  have hit := layer_hits (p:=1409) C level (by decide +kernel)
  exact (by decide : 1409%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p1409 (by decide) hit)

private theorem no65537at6 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^6)≠2^6 := by
  intro level
  have hit := layer_hits (p:=641) C level (by decide +kernel)
  exact (by decide : 641%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even OMA.SparsePowerPrimes.p641 (by decide) hit)

private theorem no65537at7 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^7)≠2^7 := by
  intro level
  have hit := layer_hits (p:=14379237889) C level (by decide +kernel)
  have m14379237889 := member C.perfect C.mem prime14379237889 (by decide) hit
  have s14379237889 := simple_at C.perfect C.only m14379237889 (by decide : 2<14379237889) (by decide)
  have m83 := member C.perfect m14379237889 OMA.FermatPathPrimes.p83 (by decide) (by rw [s14379237889]; decide)
  have s83 := simple_at C.perfect C.only m83 (by decide : 2<83) (by decide)
  have m5 := member C.perfect m14379237889 OMA.FermatPathPrimes.p5 (by decide) (by rw [s14379237889]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠65537) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m83 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s83]; decide) (by rw [s5]; decide)))

private theorem no65537at8 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^8)≠2^8 := by
  intro level
  have hit := layer_hits (p:=2478250459649) C level (by decide +kernel)
  exact (by decide : 2478250459649%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime2478250459649 (by decide) hit)

private theorem no65537at9 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^9)≠2^9 := by
  intro level
  have hit := layer_hits (p:=70657) C level (by decide +kernel)
  have m70657 := member C.perfect C.mem prime70657 (by decide) hit
  have s70657 := simple_at C.perfect C.only m70657 (by decide : 2<70657) (by decide)
  exact (by decide : 7≠65537) (C.only 7 OMA.FermatPathPrimes.p7 (by decide) (square C.perfect m70657 OMA.FermatPathPrimes.p7 (by decide) (by rw [s70657]; decide)))

private theorem no65537at10 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^10)≠2^10 := by
  intro level
  have hit := layer_hits (p:=341114881) C level (by decide +kernel)
  have m341114881 := member C.perfect C.mem prime341114881 (by decide) hit
  have s341114881 := simple_at C.perfect C.only m341114881 (by decide : 2<341114881) (by decide)
  have m170557441 := member C.perfect m341114881 prime170557441 (by decide) (by rw [s341114881]; decide)
  have s170557441 := simple_at C.perfect C.only m170557441 (by decide : 2<170557441) (by decide)
  have m12647 := member C.perfect m170557441 OMA.WidePathPrimes.p12647 (by decide) (by rw [s170557441]; decide)
  have s12647 := simple_at C.perfect C.only m12647 (by decide : 2<12647) (by decide)
  have m11 := member C.perfect m170557441 OMA.FermatPathPrimes.p11 (by decide) (by rw [s170557441]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  exact (by decide : 3≠65537) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m12647 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s12647]; decide) (by rw [s11]; decide)))

private theorem no65537at11 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^11)≠2^11 := by
  intro level
  have hit := layer_hits (p:=730882049) C level (by decide +kernel)
  exact (by decide : 730882049%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime730882049 (by decide) hit)

private theorem no65537at12 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^12)≠2^12 := by
  intro level
  have hit := layer_hits (p:=4513793) C level (by decide +kernel)
  exact (by decide : 4513793%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime4513793 (by decide) hit)

private theorem no65537at15 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^15)≠2^15 := by
  intro level
  have hit := layer_hits (p:=3604481) C level (by decide +kernel)
  exact (by decide : 3604481%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime3604481 (by decide) hit)

private theorem no65537at17 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^17)≠2^17 := by
  intro level
  have hit := layer_hits (p:=786433) C level (by decide +kernel)
  have m786433 := member C.perfect C.mem prime786433 (by decide) hit
  have s786433 := simple_at C.perfect C.only m786433 (by decide : 2<786433) (by decide)
  have m35747 := member C.perfect m786433 prime35747 (by decide) (by rw [s786433]; decide)
  have s35747 := simple_at C.perfect C.only m35747 (by decide : 2<35747) (by decide)
  exact (by decide : 3≠65537) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (square C.perfect m35747 OMA.FermatPathPrimes.p3 (by decide) (by rw [s35747]; decide)))

private theorem no65537at18 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^18)≠2^18 := by
  intro level
  have hit := layer_hits (p:=2967994369) C level (by decide +kernel)
  have m2967994369 := member C.perfect C.mem prime2967994369 (by decide) hit
  have s2967994369 := simple_at C.perfect C.only m2967994369 (by decide : 2<2967994369) (by decide)
  have m11 := member C.perfect m2967994369 OMA.FermatPathPrimes.p11 (by decide) (by rw [s2967994369]; decide)
  have s11 := simple_at C.perfect C.only m11 (by decide : 2<11) (by decide)
  have m5 := member C.perfect m2967994369 OMA.FermatPathPrimes.p5 (by decide) (by rw [s2967994369]; decide)
  have s5 := simple_at C.perfect C.only m5 (by decide : 2<5) (by decide)
  exact (by decide : 3≠65537) (C.only 3 OMA.FermatPathPrimes.p3 (by decide) (collision C.perfect m11 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) (by rw [s11]; decide) (by rw [s5]; decide)))

private theorem no65537at20 {n : ℕ} (C : Case n 65537) : n.factorization 65537%(2*2^20)≠2^20 := by
  intro level
  have hit := layer_hits (p:=211812353) C level (by decide +kernel)
  exact (by decide : 211812353%3≠1) (even_component_prime C.perfect C.only C.mem C.gt C.even prime211812353 (by decide) hit)

theorem bound65537 {n : ℕ} (C : Case n 65537) : 8192∣n.factorization 65537 := by
  have d2 := even_iff_two_dvd.mp C.even
  have d4 : 4∣n.factorization 65537 := by
    have bad := no65537at1 C
    clear * - d2 bad
    change n.factorization 65537%4≠2 at bad
    omega
  have d8 : 8∣n.factorization 65537 := by
    have bad := no65537at2 C
    clear * - d4 bad
    change n.factorization 65537%8≠4 at bad
    omega
  have d16 : 16∣n.factorization 65537 := by
    have bad := no65537at3 C
    clear * - d8 bad
    change n.factorization 65537%16≠8 at bad
    omega
  have d32 : 32∣n.factorization 65537 := by
    have bad := no65537at4 C
    clear * - d16 bad
    change n.factorization 65537%32≠16 at bad
    omega
  have d64 : 64∣n.factorization 65537 := by
    have bad := no65537at5 C
    clear * - d32 bad
    change n.factorization 65537%64≠32 at bad
    omega
  have d128 : 128∣n.factorization 65537 := by
    have bad := no65537at6 C
    clear * - d64 bad
    change n.factorization 65537%128≠64 at bad
    omega
  have d256 : 256∣n.factorization 65537 := by
    have bad := no65537at7 C
    clear * - d128 bad
    change n.factorization 65537%256≠128 at bad
    omega
  have d512 : 512∣n.factorization 65537 := by
    have bad := no65537at8 C
    clear * - d256 bad
    change n.factorization 65537%512≠256 at bad
    omega
  have d1024 : 1024∣n.factorization 65537 := by
    have bad := no65537at9 C
    clear * - d512 bad
    change n.factorization 65537%1024≠512 at bad
    omega
  have d2048 : 2048∣n.factorization 65537 := by
    have bad := no65537at10 C
    clear * - d1024 bad
    change n.factorization 65537%2048≠1024 at bad
    omega
  have d4096 : 4096∣n.factorization 65537 := by
    have bad := no65537at11 C
    clear * - d2048 bad
    change n.factorization 65537%4096≠2048 at bad
    omega
  have d8192 : 8192∣n.factorization 65537 := by
    have bad := no65537at12 C
    clear * - d4096 bad
    change n.factorization 65537%8192≠4096 at bad
    omega
  exact d8192

theorem exclusions65537 {n j : ℕ} (C : Case n 65537) (idx : j∈({1,2,3,4,5,6,7,8,9,10,11,12,15,17,18,20}:Finset ℕ)) : n.factorization 65537%(2*2^j)≠2^j := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no65537at1 C
  · exact no65537at2 C
  · exact no65537at3 C
  · exact no65537at4 C
  · exact no65537at5 C
  · exact no65537at6 C
  · exact no65537at7 C
  · exact no65537at8 C
  · exact no65537at9 C
  · exact no65537at10 C
  · exact no65537at11 C
  · exact no65537at12 C
  · exact no65537at15 C
  · exact no65537at17 C
  · exact no65537at18 C
  · exact no65537at20 C

end OMA.FermatPaths.NamedMultiplicity
#print axioms OMA.FermatPaths.NamedMultiplicity.bound17
#print axioms OMA.FermatPaths.NamedMultiplicity.exclusions17
#print axioms OMA.FermatPaths.NamedMultiplicity.bound257
#print axioms OMA.FermatPaths.NamedMultiplicity.exclusions257
#print axioms OMA.FermatPaths.NamedMultiplicity.bound65537
#print axioms OMA.FermatPaths.NamedMultiplicity.exclusions65537
