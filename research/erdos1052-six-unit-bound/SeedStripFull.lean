import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! Small multipliers of the distinguished Fermat divisor in the seven-factor
gap of @nocluetoday (upstream #50413) can be exhaustively eliminated. The
finite modular screen uses exact squaring. For the surviving divisors, prime
factors of their successors either repeat or require eight factors of three.
All numerical facts below are checked by the Lean kernel. -/

namespace OMA.SevenSeedWindow

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512
set_option Elab.async false
/- A prime divisor of the Fermat number at level t is one more than a
multiple of 2^(t+2). The finite screen checks small multipliers by modular
squaring. The remaining Fermat divisors contradict the successor ledger. -/

private def tower (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let u := tower q t; (u*u)%q

private theorem tower_eq (q t : ℕ) : tower q t=2^(2^t)%q := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    simp only [tower,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

private def cell (exceptions : List ℕ) (t k : ℕ) : Bool :=
  let q := k*2^(t+2)+1
  let factor := Nat.gcd q 384261327324253070792183691221959345
  decide (q%3≠2) || decide (2^258≤q) || decide (1<factor ∧ factor<q) ||
    decide ((tower q t+1)%q≠0) || exceptions.contains q

private theorem cell_sound {q t k : ℕ} (exceptions : List ℕ) (prime : q.Prime)
    (window : q<2^258) (residue : q%3=2) (form : q=k*2^(t+2)+1)
    (div : q∣2^(2^t)+1) (pass : cell exceptions t k = true) : q∈exceptions := by
  let factor := Nat.gcd q 384261327324253070792183691221959345
  have divides : factor∣q := Nat.gcd_dvd_left _ _
  have terminal := (Nat.dvd_prime prime).mp divides
  have good : ¬(1<factor ∧ factor<q) := by omega
  have modval : (tower q t+1)%q=0 := by
    rw [tower_eq,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd div
  unfold cell at pass
  rw [← form] at pass
  have alternatives : 2^258≤q ∨ q∈exceptions := by
    simpa [residue,good,modval,factor] using pass
  exact alternatives.resolve_left (not_le.mpr window)

private def row (exceptions : List ℕ) (width t : ℕ) : Bool :=
  (List.range (width+1)).all (cell exceptions t)

private def block (exceptions : List ℕ) (width start len : ℕ) : Bool :=
  (List.range len).all (fun j => row exceptions width (start+j))

private theorem use_block {xs : List ℕ} {width start len t k : ℕ}
    (checked : block xs width start len=true) (lo : start≤t) (hi : t<start+len)
    (inrange : k≤width) : cell xs t k=true := by
  have rowOK := List.all_eq_true.mp checked (t-start) (List.mem_range.mpr (by omega))
  rw [show start+(t-start)=t by omega] at rowOK
  exact List.all_eq_true.mp rowOK k (List.mem_range.mpr (by omega))

private def exceptions : List ℕ := [167772161, 2748779069441, 4179340454199820289, 219055085875300925441, 12857380619375557476353, 6450752615599935361908737, 188894659314785808547841, 256896736668108699625062401, 5241902353849032101525979137, 14072902366596202965053244178433, 9304595970494411110326649421962412033, 850705917302346158658436518579420528641, 3032901347000164747248857685080177164813336577, 100075322028463174917803960003016869060541080096470605049856601245089793]
structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1


private theorem ledger_rules {P : Finset ℕ} {a : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (ledger : (∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) :
    Divisors P ∧ ¬3^8∣∏p∈P,(p+1) := by
  let V := P.erase 547
  have vpr (p : ℕ) (h : p∈V) := pr p (Finset.mem_erase.mp h).2
  have cop (q : ℕ) (hq : q.Prime) (gt : 3<q) : q.Coprime (2^a*3^7) := by
    have c2 := hq.coprime_iff_not_dvd.mpr (fun dv : q∣2 => (not_lt_of_ge
      (Nat.le_of_dvd (by decide : 0<2) dv)) (by omega : 2<q))
    have c3 := hq.coprime_iff_not_dvd.mpr (fun dv : q∣3 => (not_lt_of_ge
      (Nat.le_of_dvd (by decide : 0<3) dv)) gt)
    exact (c2.pow_right _).mul_right (c3.pow_right _)
  have member {q : ℕ} (hq : q.Prime) (gt : 3<q) {p : ℕ} (hp : p∈P) (dv : q∣p+1) : q∈V := by
    have whole := (dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)).trans ledger
    have part := (cop q hq gt).dvd_of_dvd_mul_left whole
    obtain ⟨r,hr,div⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp part
    rwa [(Nat.prime_dvd_prime_iff_eq hq (vpr r hr).1).mp div]
  have sf : Squarefree (∏p∈V,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq different
      change IsRelPrime p q
      intro d pd qd
      have one := (vpr p hp).1.coprime_iff_not_dvd.mpr
        (fun dv => different ((Nat.prime_dvd_prime_iff_eq (vpr p hp).1 (vpr q hq).1).mp dv))
      have both := Nat.dvd_gcd pd qd
      rw [show Nat.gcd p q=1 from one] at both
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp both)
    · intro p hp
      exact (vpr p hp).1.squarefree
  have square {q : ℕ} (hq : q.Prime) (gt : 3<q) : ¬q*q∣(∏p∈P,(p+1)) := by
    intro dv
    have cop2 : (q*q).Coprime (2^a*3^7) := (cop q hq gt).mul_left (cop q hq gt)
    have unit := sf q (cop2.dvd_of_dvd_mul_left (dv.trans ledger))
    have := Nat.isUnit_iff.mp unit
    omega
  have rules : Divisors P := by
    refine ⟨pr,?_,?_,?_⟩
    · exact fun q hq gt p hp dv => (Finset.mem_erase.mp (member hq gt hp dv)).2
    · intro q hq gt p hp r hr d1 d2
      by_contra ne
      have sub : ({p,r} : Finset ℕ)⊆P := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
      have parts := Finset.prod_dvd_prod_of_subset _ _ (fun j : ℕ => j+1) sub
      rw [Finset.prod_pair ne] at parts
      exact square hq gt ((Nat.mul_dvd_mul d1 d2).trans parts)
    · exact fun q hq gt p hp dv => square hq gt (dv.trans (Finset.dvd_prod_of_mem _ hp))
  refine ⟨rules,?_⟩
  intro impossible
  have hd := impossible.trans ledger
  have swapped : 2^a*3^7*(∏p∈P.erase 547,p)=3^7*(2^a*∏p∈V,p) := by dsimp only [V]; ring
  rw [swapped] at hd
  have wrapped : 3^7*3∣3^7*(2^a*∏p∈V,p) := hd
  have one := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^7) wrapped
  rcases Nat.prime_three.dvd_mul.mp one with two|some
  · have := Nat.prime_three.dvd_of_dvd_pow two
    norm_num at this
  · obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp some
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (vpr p hp).1).mp dv
    have := (vpr p hp).2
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
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p291271 : Nat.Prime 291271 :=
  verifiedPrime 291271 15 [2, 3, 5, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p5,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3495253 : Nat.Prime 3495253 :=
  verifiedPrime 3495253 2 [2, 2, 3, 291271] (by decide) (by decide)
    ⟨p2,p2,p3,p291271,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13981013 : Nat.Prime 13981013 :=
  verifiedPrime 13981013 2 [2, 2, 3495253] (by decide) (by decide)
    ⟨p2,p2,p3495253,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p27962027 : Nat.Prime 27962027 :=
  verifiedPrime 27962027 2 [2, 13981013] (by decide) (by decide)
    ⟨p2,p13981013,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p7541 : Nat.Prime 7541 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p11299 : Nat.Prime 11299 :=
  verifiedPrime 11299 3 [2, 3, 7, 269] (by decide) (by decide)
    ⟨p2,p3,p7,p269,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p2699 : Nat.Prime 2699 := by norm_num
private theorem p101055959 : Nat.Prime 101055959 :=
  verifiedPrime 101055959 7 [2, 97, 193, 2699] (by decide) (by decide)
    ⟨p2,p97,p193,p2699,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p1168093 : Nat.Prime 1168093 :=
  verifiedPrime 1168093 2 [2, 2, 3, 3, 71, 457] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p71,p457,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1044275143 : Nat.Prime 1044275143 :=
  verifiedPrime 1044275143 13 [2, 3, 149, 1168093] (by decide) (by decide)
    ⟨p2,p3,p149,p1168093,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p148287070307 : Nat.Prime 148287070307 :=
  verifiedPrime 148287070307 2 [2, 71, 1044275143] (by decide) (by decide)
    ⟨p2,p71,p1044275143,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 := by norm_num
private theorem p247069 : Nat.Prime 247069 :=
  verifiedPrime 247069 2 [2, 2, 3, 3, 6863] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p6863,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p5435519 : Nat.Prime 5435519 :=
  verifiedPrime 5435519 11 [2, 11, 247069] (by decide) (by decide)
    ⟨p2,p11,p247069,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p6220567 : Nat.Prime 6220567 :=
  verifiedPrime 6220567 5 [2, 3, 3, 11, 89, 353] (by decide) (by decide)
    ⟨p2,p3,p3,p11,p89,p353,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p1831 : Nat.Prime 1831 := by norm_num
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p41681 : Nat.Prime 41681 :=
  verifiedPrime 41681 3 [2, 2, 2, 2, 5, 521] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p5,p521,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2084051 : Nat.Prime 2084051 :=
  verifiedPrime 2084051 2 [2, 5, 5, 41681] (by decide) (by decide)
    ⟨p2,p5,p5,p41681,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p75025837 : Nat.Prime 75025837 :=
  verifiedPrime 75025837 2 [2, 2, 3, 3, 2084051] (by decide) (by decide)
    ⟨p2,p2,p3,p3,p2084051,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p4335470026183321 : Nat.Prime 4335470026183321 :=
  verifiedPrime 4335470026183321 29 [2, 2, 2, 3, 5, 263, 1831, 75025837] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p5,p263,p1831,p75025837,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p3398104303570002922938883 : Nat.Prime 3398104303570002922938883 :=
  verifiedPrime 3398104303570002922938883 2 [2, 3, 3, 7, 6220567, 4335470026183321] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p6220567,p4335470026183321,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p690233 : Nat.Prime 690233 :=
  verifiedPrime 690233 3 [2, 2, 2, 19, 19, 239] (by decide) (by decide)
    ⟨p2,p2,p2,p19,p19,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p3863 : Nat.Prime 3863 := by norm_num
private theorem p749423 : Nat.Prime 749423 :=
  verifiedPrime 749423 5 [2, 97, 3863] (by decide) (by decide)
    ⟨p2,p97,p3863,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p14341 : Nat.Prime 14341 :=
  verifiedPrime 14341 2 [2, 2, 3, 5, 239] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p239,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p7715459 : Nat.Prime 7715459 :=
  verifiedPrime 7715459 2 [2, 269, 14341] (by decide) (by decide)
    ⟨p2,p269,p14341,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p2468946881 : Nat.Prime 2468946881 :=
  verifiedPrime 2468946881 6 [2, 2, 2, 2, 2, 2, 5, 7715459] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p5,p7715459,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p174763 : Nat.Prime 174763 :=
  verifiedPrime 174763 17 [2, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p32377 : Nat.Prime 32377 :=
  verifiedPrime 32377 5 [2, 2, 2, 3, 19, 71] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p19,p71,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p131101 : Nat.Prime 131101 :=
  verifiedPrime 131101 17 [2, 2, 3, 5, 5, 19, 23] (by decide) (by decide)
    ⟨p2,p2,p3,p5,p5,p19,p23,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p524287 : Nat.Prime 524287 :=
  verifiedPrime 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p7,p19,p73,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p160969 : Nat.Prime 160969 :=
  verifiedPrime 160969 11 [2, 2, 2, 3, 19, 353] (by decide) (by decide)
    ⟨p2,p2,p2,p3,p19,p353,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p10639 : Nat.Prime 10639 :=
  verifiedPrime 10639 6 [2, 3, 3, 3, 197] (by decide) (by decide)
    ⟨p2,p3,p3,p3,p197,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p1212847 : Nat.Prime 1212847 :=
  verifiedPrime 1212847 5 [2, 3, 19, 10639] (by decide) (by decide)
    ⟨p2,p3,p19,p10639,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p525313 : Nat.Prime 525313 :=
  verifiedPrime 525313 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p19,True.intro⟩ (by decide +kernel) (by decide +kernel)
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
private theorem p275415303169 : Nat.Prime 275415303169 :=
  verifiedPrime 275415303169 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763] (by decide) (by decide)
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p19,p174763,True.intro⟩ (by decide +kernel) (by decide +kernel)
private theorem p427672316360953738964974188047080637010859316651583782264344449765341 : Nat.Prime 427672316360953738964974188047080637010859316651583782264344449765341 :=
  verifiedPrime 427672316360953738964974188047080637010859316651583782264344449765341 2 [2, 2, 5, 7, 29, 229, 457, 571, 174763, 32377, 131101, 524287, 160969, 1212847, 525313, 160465489, 275415303169] (by decide) (by decide)
    ⟨p2,p2,p5,p7,p29,p229,p457,p571,p174763,p32377,p131101,p524287,p160969,p1212847,p525313,p160465489,p275415303169,True.intro⟩ (by decide +kernel) (by decide +kernel)

private theorem exclude167772161 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m167772161 : 167772161∈P) : False := by
  have m27962027 : 27962027∈P := D.step 27962027 p27962027 (by decide) 167772161 m167772161 (by decide)
  have m7541 : 7541∈P := D.step 7541 p7541 (by decide) 27962027 m27962027 (by decide)
  have m5 : 5∈P := anchor (by decide)
  have m23 : 23∈P := anchor (by decide)
  have m137 : 137∈P := anchor (by decide)
  let S : Finset ℕ := {27962027,7541,5,23,137,167772161}
  have sub : S⊆P := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hd : 3^8∣∏p∈S,(p+1) := by decide +kernel
  exact limit (hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub))

private theorem exclude2748779069441 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m2748779069441 : 2748779069441∈P) : False := by
  have m137 : 137∈P := anchor (by decide)
  exact (by decide : 2748779069441≠137) (D.single 23 p23 (by decide) 2748779069441 m2748779069441 137 m137 (by decide) (by decide))

private theorem exclude4179340454199820289 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m4179340454199820289 : 4179340454199820289∈P) : False := by
  have m11299 : 11299∈P := D.step 11299 p11299 (by decide) 4179340454199820289 m4179340454199820289 (by decide)
  exact D.sq 5 p5 (by decide) 11299 m11299 (by decide)

private theorem exclude219055085875300925441 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m219055085875300925441 : 219055085875300925441∈P) : False := by
  have m1667 : 1667∈P := D.step 1667 p1667 (by decide) 219055085875300925441 m219055085875300925441 (by decide)
  exact (by decide : 1667≠219055085875300925441) (D.single 139 p139 (by decide) 1667 m1667 219055085875300925441 m219055085875300925441 (by decide) (by decide))

private theorem exclude12857380619375557476353 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m12857380619375557476353 : 12857380619375557476353∈P) : False := by
  have m101055959 : 101055959∈P := D.step 101055959 p101055959 (by decide) 12857380619375557476353 m12857380619375557476353 (by decide)
  have m5 : 5∈P := anchor (by decide)
  have m23 : 23∈P := anchor (by decide)
  have m137 : 137∈P := anchor (by decide)
  have m11 : 11∈P := D.step 11 p11 (by decide) 12857380619375557476353 m12857380619375557476353 (by decide)
  have m148287070307 : 148287070307∈P := D.step 148287070307 p148287070307 (by decide) 12857380619375557476353 m12857380619375557476353 (by decide)
  let S : Finset ℕ := {101055959,5,23,137,12857380619375557476353,11,148287070307}
  have sub : S⊆P := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hd : 3^8∣∏p∈S,(p+1) := by decide +kernel
  exact limit (hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub))

private theorem exclude6450752615599935361908737 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m6450752615599935361908737 : 6450752615599935361908737∈P) : False := by
  have m5435519 : 5435519∈P := D.step 5435519 p5435519 (by decide) 6450752615599935361908737 m6450752615599935361908737 (by decide)
  have m19 : 19∈P := D.step 19 p19 (by decide) 6450752615599935361908737 m6450752615599935361908737 (by decide)
  exact (by decide : 5435519≠19) (D.single 5 p5 (by decide) 5435519 m5435519 19 m19 (by decide) (by decide))

private theorem exclude188894659314785808547841 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m188894659314785808547841 : 188894659314785808547841∈P) : False := by
  exact D.sq 7 p7 (by decide) 188894659314785808547841 m188894659314785808547841 (by decide)

private theorem exclude256896736668108699625062401 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m256896736668108699625062401 : 256896736668108699625062401∈P) : False := by
  exact D.sq 11 p11 (by decide) 256896736668108699625062401 m256896736668108699625062401 (by decide)

private theorem exclude5241902353849032101525979137 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m5241902353849032101525979137 : 5241902353849032101525979137∈P) : False := by
  have m13 : 13∈P := D.step 13 p13 (by decide) 5241902353849032101525979137 m5241902353849032101525979137 (by decide)
  exact (by decide : 13≠5241902353849032101525979137) (D.single 7 p7 (by decide) 13 m13 5241902353849032101525979137 m5241902353849032101525979137 (by decide) (by decide))

private theorem exclude14072902366596202965053244178433 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m14072902366596202965053244178433 : 14072902366596202965053244178433∈P) : False := by
  have m3398104303570002922938883 : 3398104303570002922938883∈P := D.step 3398104303570002922938883 p3398104303570002922938883 (by decide) 14072902366596202965053244178433 m14072902366596202965053244178433 (by decide)
  have m690233 : 690233∈P := D.step 690233 p690233 (by decide) 14072902366596202965053244178433 m14072902366596202965053244178433 (by decide)
  exact (by decide : 3398104303570002922938883≠690233) (D.single 101 p101 (by decide) 3398104303570002922938883 m3398104303570002922938883 690233 m690233 (by decide) (by decide))

private theorem exclude9304595970494411110326649421962412033 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m9304595970494411110326649421962412033 : 9304595970494411110326649421962412033∈P) : False := by
  have m971 : 971∈P := D.step 971 p971 (by decide) 9304595970494411110326649421962412033 m9304595970494411110326649421962412033 (by decide)
  let S : Finset ℕ := {971,9304595970494411110326649421962412033}
  have sub : S⊆P := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl <;> assumption
  have hd : 3^8∣∏p∈S,(p+1) := by decide +kernel
  exact limit (hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub))

private theorem exclude850705917302346158658436518579420528641 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m850705917302346158658436518579420528641 : 850705917302346158658436518579420528641∈P) : False := by
  have m137 : 137∈P := anchor (by decide)
  exact (by decide : 850705917302346158658436518579420528641≠137) (D.single 23 p23 (by decide) 850705917302346158658436518579420528641 m850705917302346158658436518579420528641 137 m137 (by decide) (by decide))

private theorem exclude3032901347000164747248857685080177164813336577 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m3032901347000164747248857685080177164813336577 : 3032901347000164747248857685080177164813336577∈P) : False := by
  have m5 : 5∈P := anchor (by decide)
  have m23 : 23∈P := anchor (by decide)
  have m137 : 137∈P := anchor (by decide)
  have m11 : 11∈P := D.step 11 p11 (by decide) 3032901347000164747248857685080177164813336577 m3032901347000164747248857685080177164813336577 (by decide)
  have m167 : 167∈P := D.step 167 p167 (by decide) 3032901347000164747248857685080177164813336577 m3032901347000164747248857685080177164813336577 (by decide)
  have m749423 : 749423∈P := D.step 749423 p749423 (by decide) 3032901347000164747248857685080177164813336577 m3032901347000164747248857685080177164813336577 (by decide)
  have m2468946881 : 2468946881∈P := D.step 2468946881 p2468946881 (by decide) 3032901347000164747248857685080177164813336577 m3032901347000164747248857685080177164813336577 (by decide)
  let S : Finset ℕ := {5,23,137,3032901347000164747248857685080177164813336577,11,167,749423,2468946881}
  have sub : S⊆P := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hd : 3^8∣∏p∈S,(p+1) := by decide +kernel
  exact limit (hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub))

private theorem exclude100075322028463174917803960003016869060541080096470605049856601245089793 {P : Finset ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1)) (m100075322028463174917803960003016869060541080096470605049856601245089793 : 100075322028463174917803960003016869060541080096470605049856601245089793∈P) : False := by
  have m427672316360953738964974188047080637010859316651583782264344449765341 : 427672316360953738964974188047080637010859316651583782264344449765341∈P := D.step 427672316360953738964974188047080637010859316651583782264344449765341 p427672316360953738964974188047080637010859316651583782264344449765341 (by decide) 100075322028463174917803960003016869060541080096470605049856601245089793 m100075322028463174917803960003016869060541080096470605049856601245089793 (by decide)
  exact (by decide : 427672316360953738964974188047080637010859316651583782264344449765341≠100075322028463174917803960003016869060541080096470605049856601245089793) (D.single 13 p13 (by decide) 427672316360953738964974188047080637010859316651583782264344449765341 m427672316360953738964974188047080637010859316651583782264344449765341 100075322028463174917803960003016869060541080096470605049856601245089793 m100075322028463174917803960003016869060541080096470605049856601245089793 (by decide) (by decide))

private theorem no_exception {P : Finset ℕ} {q : ℕ} (D : Divisors P)
    (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P) (limit : ¬3^8∣∏p∈P,(p+1))
    (mq : q∈P) (hit : q∈exceptions) : False := by
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude167772161 D anchor limit mq
  · exact exclude2748779069441 D anchor limit mq
  · exact exclude4179340454199820289 D anchor limit mq
  · exact exclude219055085875300925441 D anchor limit mq
  · exact exclude12857380619375557476353 D anchor limit mq
  · exact exclude6450752615599935361908737 D anchor limit mq
  · exact exclude188894659314785808547841 D anchor limit mq
  · exact exclude256896736668108699625062401 D anchor limit mq
  · exact exclude5241902353849032101525979137 D anchor limit mq
  · exact exclude14072902366596202965053244178433 D anchor limit mq
  · exact exclude9304595970494411110326649421962412033 D anchor limit mq
  · exact exclude850705917302346158658436518579420528641 D anchor limit mq
  · exact exclude3032901347000164747248857685080177164813336577 D anchor limit mq
  · exact exclude100075322028463174917803960003016869060541080096470605049856601245089793 D anchor limit mq
private theorem rows20 : block exceptions 2048 20 4=true := by decide +kernel
private theorem rows24 : block exceptions 2048 24 4=true := by decide +kernel
private theorem rows28 : block exceptions 2048 28 4=true := by decide +kernel
private theorem rows32 : block exceptions 2048 32 4=true := by decide +kernel
private theorem rows36 : block exceptions 2048 36 4=true := by decide +kernel
private theorem rows40 : block exceptions 2048 40 4=true := by decide +kernel
private theorem rows44 : block exceptions 2048 44 4=true := by decide +kernel
private theorem rows48 : block exceptions 2048 48 4=true := by decide +kernel
private theorem rows52 : block exceptions 2048 52 4=true := by decide +kernel
private theorem rows56 : block exceptions 2048 56 4=true := by decide +kernel
private theorem rows60 : block exceptions 2048 60 4=true := by decide +kernel
private theorem rows64 : block exceptions 2048 64 4=true := by decide +kernel
private theorem rows68 : block exceptions 2048 68 4=true := by decide +kernel
private theorem rows72 : block exceptions 2048 72 4=true := by decide +kernel
private theorem rows76 : block exceptions 2048 76 4=true := by decide +kernel
private theorem rows80 : block exceptions 2048 80 4=true := by decide +kernel
private theorem rows84 : block exceptions 2048 84 4=true := by decide +kernel
private theorem rows88 : block exceptions 2048 88 4=true := by decide +kernel
private theorem rows92 : block exceptions 2048 92 4=true := by decide +kernel
private theorem rows96 : block exceptions 2048 96 4=true := by decide +kernel
private theorem rows100 : block exceptions 2048 100 4=true := by decide +kernel
private theorem rows104 : block exceptions 2048 104 4=true := by decide +kernel
private theorem rows108 : block exceptions 2048 108 4=true := by decide +kernel
private theorem rows112 : block exceptions 2048 112 4=true := by decide +kernel
private theorem rows116 : block exceptions 2048 116 4=true := by decide +kernel
private theorem rows120 : block exceptions 2048 120 4=true := by decide +kernel
private theorem rows124 : block exceptions 2048 124 4=true := by decide +kernel
private theorem rows128 : block exceptions 2048 128 4=true := by decide +kernel
private theorem rows132 : block exceptions 2048 132 4=true := by decide +kernel
private theorem rows136 : block exceptions 2048 136 4=true := by decide +kernel
private theorem rows140 : block exceptions 2048 140 4=true := by decide +kernel
private theorem rows144 : block exceptions 2048 144 4=true := by decide +kernel
private theorem rows148 : block exceptions 2048 148 4=true := by decide +kernel
private theorem rows152 : block exceptions 2048 152 4=true := by decide +kernel
private theorem rows156 : block exceptions 2048 156 4=true := by decide +kernel
private theorem rows160 : block exceptions 2048 160 4=true := by decide +kernel
private theorem rows164 : block exceptions 2048 164 4=true := by decide +kernel
private theorem rows168 : block exceptions 2048 168 4=true := by decide +kernel
private theorem rows172 : block exceptions 2048 172 4=true := by decide +kernel
private theorem rows176 : block exceptions 2048 176 4=true := by decide +kernel
private theorem rows180 : block exceptions 2048 180 4=true := by decide +kernel
private theorem rows184 : block exceptions 2048 184 4=true := by decide +kernel
private theorem rows188 : block exceptions 2048 188 4=true := by decide +kernel
private theorem rows192 : block exceptions 2048 192 4=true := by decide +kernel
private theorem rows196 : block exceptions 2048 196 4=true := by decide +kernel
private theorem rows200 : block exceptions 2048 200 4=true := by decide +kernel
private theorem rows204 : block exceptions 2048 204 4=true := by decide +kernel
private theorem rows208 : block exceptions 2048 208 4=true := by decide +kernel
private theorem rows212 : block exceptions 2048 212 4=true := by decide +kernel
private theorem rows216 : block exceptions 2048 216 4=true := by decide +kernel
private theorem rows220 : block exceptions 2048 220 4=true := by decide +kernel
private theorem rows224 : block exceptions 2048 224 4=true := by decide +kernel
private theorem rows228 : block exceptions 2048 228 4=true := by decide +kernel
private theorem rows232 : block exceptions 2048 232 4=true := by decide +kernel
private theorem rows236 : block exceptions 2048 236 4=true := by decide +kernel
private theorem rows240 : block exceptions 2048 240 4=true := by decide +kernel
private theorem rows244 : block exceptions 2048 244 4=true := by decide +kernel
private theorem rows248 : block exceptions 2048 248 4=true := by decide +kernel
private theorem rows252 : block exceptions 2048 252 4=true := by decide +kernel
private theorem rows256 : block exceptions 2048 256 1=true := by decide +kernel

private theorem screened {t k : ℕ} (lo : 20≤t) (hi : t≤256) (inside : k≤2048) : cell exceptions t k=true := by
  by_cases h20 : t<24
  · exact use_block rows20 (by omega) (by omega) inside
  by_cases h24 : t<28
  · exact use_block rows24 (by omega) (by omega) inside
  by_cases h28 : t<32
  · exact use_block rows28 (by omega) (by omega) inside
  by_cases h32 : t<36
  · exact use_block rows32 (by omega) (by omega) inside
  by_cases h36 : t<40
  · exact use_block rows36 (by omega) (by omega) inside
  by_cases h40 : t<44
  · exact use_block rows40 (by omega) (by omega) inside
  by_cases h44 : t<48
  · exact use_block rows44 (by omega) (by omega) inside
  by_cases h48 : t<52
  · exact use_block rows48 (by omega) (by omega) inside
  by_cases h52 : t<56
  · exact use_block rows52 (by omega) (by omega) inside
  by_cases h56 : t<60
  · exact use_block rows56 (by omega) (by omega) inside
  by_cases h60 : t<64
  · exact use_block rows60 (by omega) (by omega) inside
  by_cases h64 : t<68
  · exact use_block rows64 (by omega) (by omega) inside
  by_cases h68 : t<72
  · exact use_block rows68 (by omega) (by omega) inside
  by_cases h72 : t<76
  · exact use_block rows72 (by omega) (by omega) inside
  by_cases h76 : t<80
  · exact use_block rows76 (by omega) (by omega) inside
  by_cases h80 : t<84
  · exact use_block rows80 (by omega) (by omega) inside
  by_cases h84 : t<88
  · exact use_block rows84 (by omega) (by omega) inside
  by_cases h88 : t<92
  · exact use_block rows88 (by omega) (by omega) inside
  by_cases h92 : t<96
  · exact use_block rows92 (by omega) (by omega) inside
  by_cases h96 : t<100
  · exact use_block rows96 (by omega) (by omega) inside
  by_cases h100 : t<104
  · exact use_block rows100 (by omega) (by omega) inside
  by_cases h104 : t<108
  · exact use_block rows104 (by omega) (by omega) inside
  by_cases h108 : t<112
  · exact use_block rows108 (by omega) (by omega) inside
  by_cases h112 : t<116
  · exact use_block rows112 (by omega) (by omega) inside
  by_cases h116 : t<120
  · exact use_block rows116 (by omega) (by omega) inside
  by_cases h120 : t<124
  · exact use_block rows120 (by omega) (by omega) inside
  by_cases h124 : t<128
  · exact use_block rows124 (by omega) (by omega) inside
  by_cases h128 : t<132
  · exact use_block rows128 (by omega) (by omega) inside
  by_cases h132 : t<136
  · exact use_block rows132 (by omega) (by omega) inside
  by_cases h136 : t<140
  · exact use_block rows136 (by omega) (by omega) inside
  by_cases h140 : t<144
  · exact use_block rows140 (by omega) (by omega) inside
  by_cases h144 : t<148
  · exact use_block rows144 (by omega) (by omega) inside
  by_cases h148 : t<152
  · exact use_block rows148 (by omega) (by omega) inside
  by_cases h152 : t<156
  · exact use_block rows152 (by omega) (by omega) inside
  by_cases h156 : t<160
  · exact use_block rows156 (by omega) (by omega) inside
  by_cases h160 : t<164
  · exact use_block rows160 (by omega) (by omega) inside
  by_cases h164 : t<168
  · exact use_block rows164 (by omega) (by omega) inside
  by_cases h168 : t<172
  · exact use_block rows168 (by omega) (by omega) inside
  by_cases h172 : t<176
  · exact use_block rows172 (by omega) (by omega) inside
  by_cases h176 : t<180
  · exact use_block rows176 (by omega) (by omega) inside
  by_cases h180 : t<184
  · exact use_block rows180 (by omega) (by omega) inside
  by_cases h184 : t<188
  · exact use_block rows184 (by omega) (by omega) inside
  by_cases h188 : t<192
  · exact use_block rows188 (by omega) (by omega) inside
  by_cases h192 : t<196
  · exact use_block rows192 (by omega) (by omega) inside
  by_cases h196 : t<200
  · exact use_block rows196 (by omega) (by omega) inside
  by_cases h200 : t<204
  · exact use_block rows200 (by omega) (by omega) inside
  by_cases h204 : t<208
  · exact use_block rows204 (by omega) (by omega) inside
  by_cases h208 : t<212
  · exact use_block rows208 (by omega) (by omega) inside
  by_cases h212 : t<216
  · exact use_block rows212 (by omega) (by omega) inside
  by_cases h216 : t<220
  · exact use_block rows216 (by omega) (by omega) inside
  by_cases h220 : t<224
  · exact use_block rows220 (by omega) (by omega) inside
  by_cases h224 : t<228
  · exact use_block rows224 (by omega) (by omega) inside
  by_cases h228 : t<232
  · exact use_block rows228 (by omega) (by omega) inside
  by_cases h232 : t<236
  · exact use_block rows232 (by omega) (by omega) inside
  by_cases h236 : t<240
  · exact use_block rows236 (by omega) (by omega) inside
  by_cases h240 : t<244
  · exact use_block rows240 (by omega) (by omega) inside
  by_cases h244 : t<248
  · exact use_block rows244 (by omega) (by omega) inside
  by_cases h248 : t<252
  · exact use_block rows248 (by omega) (by omega) inside
  by_cases h252 : t<256
  · exact use_block rows252 (by omega) (by omega) inside
  exact use_block rows256 (by omega) (by omega) inside

/-- Every possible distinguished divisor has multiplier exceeding 2048. -/
theorem multiplier_bound {P : Finset ℕ} {q t : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (anchor : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (mq : q∈P) (window : q<2^258) (residue : q%3=2) (lo : 20≤t) (hi : t≤256)
    (div : q∣2^(2^t)+1) : ∃k : ℕ, 2048<k ∧ q=k*2^(t+2)+1 := by
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) (pr q mq).1 div
  refine ⟨k,?_,form⟩
  by_contra! small
  have hit := cell_sound exceptions (pr q mq).1 window residue form div (screened lo hi small)
  obtain ⟨a,divides⟩ := ledger
  obtain ⟨D,limit⟩ := ledger_rules pr divides
  exact no_exception D anchor limit mq hit

/-- The size cap acts on the Fermat level once small multipliers are excluded. -/
theorem level_below {q t k v : ℕ} (form : q=k*2^(t+2)+1) (large : 2048<k)
    (cap : q≤2^v) : t+13<v := by
  by_contra! opposite
  have small : (2:ℕ)^v≤2^(t+13) := Nat.pow_le_pow_right (by decide) opposite
  have power : (2:ℕ)^(t+13)=2048*2^(t+2) := by
    rw [show t+13=11+(t+2) by omega,pow_add]
    rfl
  have grow := Nat.mul_lt_mul_of_pos_right large (by positivity : 0<(2:ℕ)^(t+2))
  omega

end OMA.SevenSeedWindow

#print axioms OMA.SevenSeedWindow.multiplier_bound
#print axioms OMA.SevenSeedWindow.level_below
