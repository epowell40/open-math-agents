import Mathlib

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1



/-! Standalone proof excluding binary exponent nineteen in Erdős #1052.

The finite computation checks its proposed denominator-prime cutoffs at each step. -/



namespace OMA.SquarefreeRecovery

open Finset

def denominator (s : Finset ℕ) := ∏ p ∈ s, p
def numerator (s : Finset ℕ) := ∏ p ∈ s, (p+1)

def fits (a b : ℕ) (s : Finset ℕ) := a * denominator s = b * numerator s

theorem normalize {a b : ℕ} (ha : 0 < a) (s : Finset ℕ) :
    fits (a / a.gcd b) (b / a.gcd b) s ↔ fits a b s := by
  have g := Nat.gcd_pos_of_pos_left b ha
  have A := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have B := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  unfold fits
  constructor
  · intro eq
    calc
      a * denominator s = (a / a.gcd b * denominator s) * a.gcd b := by
        rw [Nat.mul_right_comm, A]
      _ = (b / a.gcd b * numerator s) * a.gcd b := by rw [eq]
      _ = b * numerator s := by rw [Nat.mul_right_comm, B]
  · intro eq
    apply Nat.eq_of_mul_eq_mul_right g
    simpa only [Nat.mul_right_comm (a / a.gcd b), Nat.mul_right_comm (b / a.gcd b), A, B] using eq

theorem remove_factor {a b p : ℕ} {s : Finset ℕ} (h : p ∈ s) :
    fits a b s ↔ fits (a*p) (b*(p+1)) (s.erase p) := by
  have D : p * denominator (s.erase p) = denominator s := mul_prod_erase s id h
  have N : (p+1) * numerator (s.erase p) = numerator s := mul_prod_erase s (fun q => q+1) h
  simp only [fits, Nat.mul_assoc, D, N]

end OMA.SquarefreeRecovery



namespace OMA.BinarySearch

def charge (q : ℕ) := if (q+1)%16=0 then 4 else if (q+1)%8=0 then 3 else if (q+1)%4=0 then 2 else 1
def recognised (n : ℕ) := decide (n=6 ∨ n=60 ∨ n=90 ∨ n=87360 ∨ n=146361946186458562560000)

def walk (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, used, _, a,b => if a=b then recognised (scale*used) else true
  | fuel+1, last,used,r,a,b =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    if ¬ B.Coprime (2*used) then true else
    if A=B then recognised (scale*used) else
    if A<B then true else
    let first := max (last+1) (B/(A-B))
    let high := B*r/(A-B)
    (List.range (high+1-first)).all fun i =>
      let q := first+i
      if q%2=1 ∧ charge q≤r ∧ q.Coprime used then
        walk scale fuel q (used*q) (r-charge q) (A*q) (B*(q+1))
      else true

def check (m : ℕ) := walk (2^m) (m+1) 1 1 (m+1) (2^(m+1)) (2^m+1)

end OMA.BinarySearch

namespace OMA.BinarySearch
open Finset OMA.SquarefreeRecovery

theorem telescope (s : Finset ℕ) (x : ℕ) (below : ∀q∈s,x≤q) :
    x*numerator s ≤ (x+s.card)*denominator s := by
  classical
  by_cases ne : s.Nonempty
  · let p := s.min' ne
    have member : p∈s := min'_mem _ _
    have smallest (q) (h : q∈s) : p≤q := min'_le _ _ h
    let t := s.erase p
    have bound (q) (h : q∈t) : p+1≤q := by
      have le := smallest q (mem_of_mem_erase h)
      have diff := ne_of_mem_erase h
      omega
    have next := telescope t (p+1) bound
    have D : p*denominator t = denominator s := mul_prod_erase s id member
    have N : (p+1)*numerator t = numerator s := mul_prod_erase s (fun q=>q+1) member
    have size : t.card+1=s.card := card_erase_add_one member
    have gap := below p member
    rw [←N,←D,←size]
    calc
      x*((p+1)*numerator t) ≤ x*((p+1+t.card)*denominator t) := Nat.mul_le_mul_left _ next
      _ = (x*(p+1+t.card))*denominator t := by ring
      _ ≤ ((x+(t.card+1))*p)*denominator t := Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_right (t.card+1) gap
        nlinarith only [this])
      _ = (x+(t.card+1))*(p*denominator t) := by ring
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty,numerator,denominator]
termination_by s.card
decreasing_by exact card_erase_lt_of_mem member

theorem strict_product {s : Finset ℕ} (has : s.Nonempty) (positive : ∀q∈s,0<q) :
    denominator s < numerator s := by
  obtain ⟨p,mem⟩ := has
  let t := s.erase p
  have dpos : 0<denominator t := Finset.prod_pos (fun q h => positive q (mem_of_mem_erase h))
  have weak : denominator t≤numerator t := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have D : p*denominator t = denominator s := mul_prod_erase s id mem
  have N : (p+1)*numerator t = numerator s := mul_prod_erase s (fun q=>q+1) mem
  rw [←D,←N]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) dpos).trans_le (Nat.mul_le_mul_left _ weak)

theorem bounds {a b p r : ℕ} {s : Finset ℕ} (ba : b<a) (bp : 0<b) (member : p∈s)
    (smallest : ∀q∈s,p≤q) (pos : ∀q∈s,0<q) (fit : fits a b s) (card : s.card≤r) :
    b/(a-b)≤p ∧ p≤b*r/(a-b) := by
  let t := s.erase p
  have D : p*denominator t = denominator s := mul_prod_erase s id member
  have N : (p+1)*numerator t = numerator s := mul_prod_erase s (fun q=>q+1) member
  have remain := (remove_factor member).mp fit
  have dpos : 0<denominator t := Finset.prod_pos (fun q h => pos q (mem_of_mem_erase h))
  have nondec : denominator t≤numerator t := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have lower : b*(p+1)≤a*p := by
    have expanded : (b*(p+1))*denominator t ≤ (a*p)*denominator t :=
      (Nat.mul_le_mul_left _ nondec).trans (by exact remain.symm.le)
    exact Nat.le_of_mul_le_mul_right expanded dpos
  have subpos : 0<a-b := by omega
  have eq : a-b+b=a := Nat.sub_add_cancel ba.le
  constructor
  · apply Nat.div_le_of_le_mul
    nlinarith only [lower,congrArg (·*p) eq]
  · apply (Nat.le_div_iff_mul_le subpos).mpr
    have cover := telescope s p smallest
    have dp : 0<denominator s := Finset.prod_pos pos
    have product : (p*a)*denominator s ≤ (b*(p+s.card))*denominator s := by
      calc
        (p*a)*denominator s = b*(p*numerator s) := by
          unfold fits at fit
          rw [Nat.mul_assoc,fit]
          ring
        _ ≤ b*((p+s.card)*denominator s) := Nat.mul_le_mul_left b cover
        _ = _ := by ring
    have simple := Nat.le_of_mul_le_mul_right product dp
    have slack := Nat.mul_le_mul_left b card
    nlinarith only [simple,slack,congrArg (p*·) eq]

end OMA.BinarySearch

namespace OMA.BinarySearch
open Finset OMA.SquarefreeRecovery

structure Admissible (s : Finset ℕ) (last used r : ℕ) : Prop where
  lower : ∀q∈s, last<q
  odd : ∀q∈s, Odd q
  fresh : ∀q∈s, q.Coprime used
  distinct : ∀p∈s, ∀q∈s, p≠q → p.Coprime q
  budget : ∑q∈s,charge q ≤ r

theorem charge_pos (q : ℕ) : 0<charge q := by
  unfold charge
  split_ifs <;> decide

theorem small_card {s : Finset ℕ} {last used r : ℕ} (v : Admissible s last used r) : s.card≤r := by
  have := sum_le_sum (s:=s) (f:=fun _=>1) (g:=charge) (fun q _=>charge_pos q)
  simpa using this.trans v.budget

theorem reduced_coprime {s : Finset ℕ} {last used r A B : ℕ} (v : Admissible s last used r)
    (cop : A.Coprime B) (f : fits A B s) : B.Coprime (2*used) := by
  have d : B∣denominator s := cop.symm.dvd_of_dvd_mul_left (f ▸ dvd_mul_right B (numerator s))
  have clean : (2*used).Coprime (denominator s) :=
    Nat.coprime_prod_right_iff.mpr (fun q h => (Nat.coprime_two_left.mpr (v.odd q h)).mul_left
      (v.fresh q h).symm)
  exact clean.symm.of_dvd_left d

theorem walk_sound {scale fuel last used r a b : ℕ} {s : Finset ℕ}
    (valid : Admissible s last used r) (count : s.card≤fuel) (ap : 0<a) (bp : 0<b)
    (fit : fits a b s) (pass : walk scale fuel last used r a b=true) :
    recognised (scale*used*denominator s)=true := by
  induction fuel generalizing last used r a b s with
  | zero =>
    have empty : s=∅ := card_eq_zero.mp (by omega)
    subst s
    have equal : a=b := by simpa [fits,denominator,numerator] using fit
    simpa [walk,equal,denominator] using pass
  | succ fuel ih =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    have f : fits A B s := (normalize ap s).mpr fit
    have cop : A.Coprime B := Nat.gcd_div_gcd_div_gcd_of_pos_left ap
    have clean := reduced_coprime valid cop f
    have gpos := Nat.gcd_pos_of_pos_left b ap
    have apos : 0<A := Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left a b)) gpos
    have bpos : 0<B := Nat.div_pos (Nat.le_of_dvd bp (Nat.gcd_dvd_right a b)) gpos
    have pos (q) (h : q∈s) : 0<q := by have := valid.lower q h; omega
    rw [walk] at pass
    simp only [show a / a.gcd b = A from rfl,show b / a.gcd b = B from rfl] at pass
    rw [if_neg (not_not_intro clean)] at pass
    by_cases eq : A=B
    · rw [if_pos eq] at pass
      have empty : s=∅ := by
        by_contra bad
        have strict := strict_product (nonempty_iff_ne_empty.mpr bad) pos
        have cancel : denominator s=numerator s := Nat.eq_of_mul_eq_mul_left bpos (by simpa [fits,eq] using f)
        omega
      simpa [empty,denominator] using pass
    · rw [if_neg eq] at pass
      have ba : B<A := by
        have weak : denominator s≤numerator s := Finset.prod_le_prod' (fun q _=>Nat.le_succ q)
        have dpos : 0<denominator s := prod_pos pos
        have ge : B≤A := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left B weak).trans f.symm.le) dpos
        omega
      rw [if_neg (by omega : ¬A<B)] at pass
      have ne : s.Nonempty := by
        by_contra no
        have empty := Finset.not_nonempty_iff_eq_empty.mp no
        apply eq
        simpa [fits,empty,denominator,numerator] using f
      let p := s.min' ne
      let tail := s.erase p
      have member : p∈s := min'_mem _ _
      have smallest (q) (h : q∈s) : p≤q := min'_le _ _ h
      obtain ⟨lo,hi⟩ := bounds ba bpos member smallest pos f (small_card valid)
      let first := max (last+1) (B/(A-B))
      have low : first≤p := max_le (valid.lower p member) lo
      have index : p-first ∈ List.range (B*r/(A-B)+1-first) := List.mem_range.mpr (by omega)
      have chosen := List.all_eq_true.mp pass (p-first) index
      have exactP : max (last+1) (B/(A-B)) + (p-first) = p := by change first+(p-first)=p; omega
      have cost : charge p + (∑q∈tail, charge q) = ∑q∈s,charge q := add_sum_erase s charge member
      have enough : charge p≤r := by have := valid.budget; omega
      have remainder : p%2=1 := Nat.odd_iff.mp (valid.odd p member)
      simp only [exactP] at chosen
      rw [if_pos (And.intro remainder (And.intro enough (valid.fresh p member)))] at chosen
      have tvalid : Admissible tail p (used*p) (r-charge p) := by
        constructor
        · intro q hq
          exact lt_of_le_of_ne (smallest q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        · exact fun q h => valid.odd q (mem_of_mem_erase h)
        · intro q h
          have old := mem_of_mem_erase h
          exact (valid.fresh q old).mul_right (valid.distinct q old p member (ne_of_mem_erase h))
        · exact fun q h t h' => valid.distinct q (mem_of_mem_erase h) t (mem_of_mem_erase h')
        · have := valid.budget; omega
      have size : tail.card+1=s.card := card_erase_add_one member
      have sub := ih tvalid (by omega) (Nat.mul_pos apos (pos p member)) (Nat.mul_pos bpos (Nat.succ_pos p))
        ((remove_factor member).mp f) chosen
      have D : p*denominator tail=denominator s := mul_prod_erase s id member
      simpa only [←D,Nat.mul_assoc] using sub

end OMA.BinarySearch

namespace OMA.BinarySearch
open Finset OMA.SquarefreeRecovery

theorem charge_dvd {q : ℕ} (odd : Odd q) : 2^(charge q)∣q+1 := by
  have rem := Nat.odd_iff.mp odd
  unfold charge
  split_ifs with h16 h8 h4
  · exact Nat.dvd_of_mod_eq_zero h16
  · exact Nat.dvd_of_mod_eq_zero h8
  · exact Nat.dvd_of_mod_eq_zero h4
  · simp only [pow_one]; omega

theorem actual {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pass : check (n.factorization 2)=true) :
    recognised n=true := by
  let m := n.factorization 2
  let P := n.primeFactors.erase 2
  let v (p : ℕ) := p^(n.factorization p)
  let S := P.image v
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have facts (p) (mem : p∈P) : p.Prime ∧ p≠2 ∧ 0<n.factorization p := by
    obtain ⟨ne,pf⟩ := mem_erase.mp mem
    have prime := Nat.prime_of_mem_primeFactors pf
    exact ⟨prime,ne,prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)⟩
  have inj : Set.InjOn v ↑P := by
    intro p hp q hq eq
    obtain ⟨pr,_,e⟩ := facts p hp
    have dvd : p∣v p := dvd_pow_self p e.ne'
    rw [eq] at dvd
    exact (Nat.prime_dvd_prime_iff_eq pr (facts q hq).1).mp (pr.dvd_of_dvd_pow dvd)
  have prodV : denominator S=∏p∈P,v p := Finset.prod_image inj
  have prodN : numerator S=∏p∈P,(v p+1) := Finset.prod_image inj
  have product : 2^m * denominator S=n := by
    rw [prodV]
    exact (Finset.mul_prod_erase n.primeFactors v two).trans (Nat.prod_factorization_pow_eq_self h.2.ne')
  have sum : (2^m+1)*numerator S=2*n := by
    rw [prodN]
    have all := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
    simp only [Nat.add_comm 1] at all
    exact (Finset.mul_prod_erase n.primeFactors (fun p=>v p+1) two).trans all
  have odd (q) (mem : q∈S) : Odd q := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact ((facts p hp).1.odd_of_ne_two (facts p hp).2.1).pow
  have pow_dvd : 2^(∑q∈S,charge q)∣numerator S := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q mem=>charge_dvd (odd q mem))
  have budget : ∑q∈S,charge q ≤ m+1 := by
    have divides : 2^(∑q∈S,charge q) ∣ 2*n := sum ▸ dvd_mul_of_dvd_right pow_dvd _
    have limit := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp divides
    simpa [Nat.factorization_mul (by decide : (2:ℕ)≠0) h.2.ne',Nat.prime_two.factorization_self,m,Nat.add_comm] using limit
  have valid : Admissible S 1 1 (m+1) := by
    constructor
    · intro q mem
      obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
      obtain ⟨prime,_,e⟩ := facts p hp
      have low := Nat.pow_le_pow_right prime.pos (show 1≤n.factorization p from e)
      simpa [v] using prime.one_lt.trans_le (by simpa using low : p≤p^n.factorization p)
    · exact odd
    · simp
    · intro p hp q hq ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      have unequal : x≠y := fun eq=>ne (congrArg v eq)
      exact (((Nat.coprime_primes (facts x hx).1 (facts y hy).1).mpr unequal).pow_left _).pow_right _
    · exact budget
  have ratio : fits (2^(m+1)) (2^m+1) S := by
    unfold fits
    rw [sum,pow_succ,←product]
    ring
  have done := walk_sound valid (small_card valid) (Nat.pow_pos (by decide : 0<2)) (Nat.succ_pos (2^m)) ratio pass
  change recognised (2^m*1*denominator S)=true at done
  rw [Nat.mul_one,product] at done
  exact done

end OMA.BinarySearch


namespace OMA.ProfileCheck
def noSmallDivisor (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (p%(k+2)≠0) && noSmallDivisor p k

def primeTest (p : ℕ) := decide (2≤p) && noSmallDivisor p (p.sqrt-1)

theorem primeTest_sound {p : ℕ} (pass : primeTest p=true) : p.Prime := by
  obtain ⟨min,all⟩ := Bool.and_eq_true_iff.mp pass
  have two : 2≤p := of_decide_eq_true min
  have no {k} (checked : noSmallDivisor p k=true) :
      ∀d, 2≤d → d≤k+1 → ¬d∣p := by
    induction k with
    | zero => intro d h bound; omega
    | succ k ih =>
      obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp checked
      intro d low high
      by_cases eq : d=k+2
      · subst d
        exact fun dv => (of_decide_eq_true top) (Nat.mod_eq_zero_of_dvd dv)
      · exact ih rest d low (by omega)
  by_contra composite
  have root := Nat.le_sqrt.mpr (by simpa only [←sq] using Nat.minFac_sq_le_self (by omega : 0<p) composite)
  have lower := (Nat.minFac_prime (by omega : p≠1)).two_le
  exact no all p.minFac lower (by omega) (Nat.minFac_dvd p)


end OMA.ProfileCheck

namespace OMA.BinaryDemand
open OMA.ProfileCheck (primeTest)
abbrev Requirements := List (ℕ × ℕ)

def goodRequirements (B : ℕ) (rs : Requirements) : Bool :=
  decide ((rs.map Prod.fst).Nodup) &&
  rs.all (fun z => primeTest z.1 && decide (0<z.2 ∧ z.1^z.2 ∣ B))

def lowerPower (x : ℕ) (z : ℕ×ℕ) := z.1^(max z.2 (Nat.clog z.1 x))
def weightD (x : ℕ) (rs : Requirements) := (rs.map (lowerPower x)).prod
def weightN (x : ℕ) (rs : Requirements) := (rs.map (fun z => lowerPower x z+1)).prod

def stopAt (A B r x : ℕ) (rs : Requirements) : Bool :=
  goodRequirements B rs &&
    decide (r<rs.length ∨ B*(x+(r-rs.length))*weightN x rs < A*x*weightD x rs)

end OMA.BinaryDemand

namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery OMA.BinarySearch

def legal (s : Finset ℕ) (rs : Requirements) :=
  (rs.map Prod.fst).Nodup ∧
  ∀ z ∈ rs, z.1.Prime ∧ 0<z.2 ∧ z.1^z.2 ∣ denominator s

private theorem lower_le {p e q x : ℕ} (pr : p.Prime) (ep : 0<e) (dv : p^e∣q)
    (qp : IsPrimePow q) (bound : x≤q) :
    (∃j, q=p^j) ∧ lowerPower x (p,e)≤q := by
  obtain ⟨t,j,tprime,jp,rfl⟩ := (isPrimePow_nat_iff _).mp qp
  have mult := (dvd_pow_self p ep.ne').trans dv
  have same : p=t := (Nat.prime_dvd_prime_iff_eq pr tprime).mp (pr.dvd_of_dvd_pow mult)
  subst t
  have ej : e≤j := (Nat.pow_le_pow_iff_right pr.one_lt).mp (Nat.le_of_dvd (Nat.pow_pos pr.pos) dv)
  exact ⟨⟨j,rfl⟩,Nat.pow_le_pow_right pr.pos (max_le ej (Nat.clog_le_of_le_pow bound))⟩

theorem demand_bound {s : Finset ℕ} {r x : ℕ} {rs : Requirements} (legalR : legal s rs)
    (form : ∀q∈s,IsPrimePow q) (distinct : ∀p∈s,∀q∈s,p≠q→p.Coprime q)
    (lower : ∀q∈s,x≤q) (card : s.card≤r) :
    rs.length≤r ∧ x*weightD x rs*numerator s ≤ (x+(r-rs.length))*weightN x rs*denominator s := by
  induction rs generalizing s r with
  | nil =>
    refine ⟨by simp,?_⟩
    have top := (telescope s x lower).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left card x))
    simpa [weightD,weightN] using top
  | cons v rest ih =>
    obtain ⟨p,e⟩ := v
    obtain ⟨list,legalEach⟩ := legalR
    obtain ⟨pr,ep,dv⟩ := legalEach (p,e) (by simp)
    have anyP : p ∣ denominator s := (dvd_pow_self p ep.ne').trans dv
    obtain ⟨q,member,pq⟩ := (pr.prime.dvd_finsetProd_iff id).mp anyP
    let tail := s.erase q
    have cleanQ : q.Coprime (denominator tail) := Nat.coprime_prod_right_iff.mpr
      (fun t ht => distinct q member t (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm)
    have clean := cleanQ.of_dvd_left pq
    have D : q*denominator tail=denominator s := mul_prod_erase s id member
    have N : (q+1)*numerator tail=numerator s := mul_prod_erase s (fun t=>t+1) member
    have block : p^e∣q := (clean.pow_left e).dvd_of_dvd_mul_right (D.symm ▸ dv)
    obtain ⟨⟨j,power⟩,size⟩ := lower_le pr ep block (form q member) (lower q member)
    have nodup : p ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp list
    have legalT : legal tail rest := by
      refine ⟨nodup.2,?_⟩
      intro z hz
      obtain ⟨zp,ze,zd⟩ := legalEach z (List.mem_cons_of_mem _ hz)
      have ne : z.1≠p := fun eq => nodup.1 (eq ▸ List.mem_map_of_mem hz)
      have cp : (z.1^z.2).Coprime q := power ▸ (((Nat.coprime_primes zp pr).mpr ne).pow_left _).pow_right _
      exact ⟨zp,ze,cp.dvd_of_dvd_mul_left (D.symm ▸ zd)⟩
    have eraseSize : tail.card+1=s.card := card_erase_add_one member
    obtain ⟨count,ineq⟩ := ih (r:=r-1) legalT (fun t h=>form t (mem_of_mem_erase h))
      (fun t ht u hu=>distinct t (mem_of_mem_erase ht) u (mem_of_mem_erase hu))
      (fun t h=>lower t (mem_of_mem_erase h)) (by omega)
    have ratio : lowerPower x (p,e)*(q+1)≤(lowerPower x (p,e)+1)*q := by nlinarith only [size]
    have mult := Nat.mul_le_mul ineq ratio
    have subEq : r-1-rest.length=r-(rest.length+1) := by omega
    rw [subEq] at mult
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    simpa only [weightD,weightN,List.map_cons,List.prod_cons,List.length_cons,←D,←N,
      Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using mult

theorem cutoff {s : Finset ℕ} {r x A B : ℕ} {rs : Requirements}
    (pass : stopAt A B r x rs=true) (cop : A.Coprime B) (fit : fits A B s)
    (form : ∀q∈s,IsPrimePow q) (distinct : ∀p∈s,∀q∈s,p≠q→p.Coprime q)
    (lower : ∀q∈s,x≤q) (card : s.card≤r) : False := by
  obtain ⟨checked,stop⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨unique,items⟩ := Bool.and_eq_true_iff.mp checked
  have dvd : B∣denominator s := cop.symm.dvd_of_dvd_mul_left (fit ▸ dvd_mul_right B (numerator s))
  have legalR : legal s rs := by
    refine ⟨of_decide_eq_true unique,?_⟩
    intro z hz
    obtain ⟨prime,extra⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp items z hz)
    obtain ⟨pos,div⟩ := of_decide_eq_true extra
    exact ⟨OMA.ProfileCheck.primeTest_sound prime,pos,div.trans dvd⟩
  obtain ⟨count,ineq⟩ := demand_bound legalR form distinct lower card
  rcases of_decide_eq_true stop with many | tooLow
  · omega
  · have positive : 0<denominator s := prod_pos (fun q hq => (form q hq).pos)
    have cross := Nat.mul_le_mul_left B ineq
    have id : B*(x*weightD x rs*numerator s)=A*x*weightD x rs*denominator s := by
      calc
        _ = x*weightD x rs*(B*numerator s) := by ring
        _ = _ := by rw [←show A*denominator s=B*numerator s from fit]; ring
    rw [id] at cross
    have contra := Nat.mul_lt_mul_of_pos_right tooLow positive
    exact (not_lt_of_ge cross) (by simpa only [Nat.mul_assoc] using contra)

end OMA.BinaryDemand

namespace OMA.BinaryDemand
open OMA.BinarySearch (charge recognised)

def bases : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
def blockScreen (q : ℕ) := bases.all fun p => decide (¬p∣q ∨ p^(Nat.log p q)=q)

abbrev Hint := Option (ℕ × Requirements)
def adjust (A B r high : ℕ) (hint : Hint) :=
  match hint with
  | none => high
  | some (t,rs) => if stopAt A B r (t+1) rs then min high t else high

def walk (hints : ℕ → Hint) (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, used, _, a,b => if a=b then recognised (scale*used) else true
  | fuel+1, last,used,r,a,b =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    if ¬ B.Coprime (2*used) then true else
    if A=B then recognised (scale*used) else
    if A<B then true else
    let first := max (last+1) (B/(A-B))
    let high := adjust A B r (B*r/(A-B)) (hints used)
    (List.range (high+1-first)).all fun i =>
      let q := first+i
      if q%2=1 ∧ charge q≤r ∧ q.Coprime used ∧ blockScreen q=true then
        walk hints scale fuel q (used*q) (r-charge q) (A*q) (B*(q+1))
      else true

def check (hints : ℕ → Hint) (m : ℕ) := walk hints (2^m) (m+1) 1 1 (m+1) (2^(m+1)) (2^m+1)

end OMA.BinaryDemand

namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery

theorem real_block {q : ℕ} (qp : IsPrimePow q) : blockScreen q=true := by
  obtain ⟨t,j,tprime,_,rfl⟩ := (isPrimePow_nat_iff _).mp qp
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  by_cases divides : p∣t^j
  · have all : bases.all OMA.ProfileCheck.primeTest=true := by decide +kernel
    have prime := OMA.ProfileCheck.primeTest_sound (List.all_eq_true.mp all p hp)
    have eq := (Nat.prime_dvd_prime_iff_eq prime tprime).mp (prime.dvd_of_dvd_pow divides)
    subst p
    exact Or.inr (by rw [Nat.log_pow tprime.one_lt])
  · exact Or.inl divides

theorem adjusted_bound {s : Finset ℕ} {A B p high r : ℕ} (hint : Hint) (top : p≤high)
    (cop : A.Coprime B) (fit : fits A B s) (form : ∀q∈s,IsPrimePow q)
    (distinct : ∀q∈s,∀t∈s,q≠t→q.Coprime t) (low : ∀q∈s,p≤q) (card : s.card≤r) :
    p≤adjust A B r high hint := by
  cases hint with
  | none => exact top
  | some value =>
    obtain ⟨t,req⟩ := value
    simp only [adjust]
    split
    · rename_i pass
      apply le_min top
      by_contra! bad
      exact cutoff pass cop fit form distinct (fun q h=>bad.trans_le (low q h)) card
    · exact top

end OMA.BinaryDemand

namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery OMA.BinarySearch

theorem walk_sound {hints : ℕ → Hint} {scale fuel last used r a b : ℕ} {s : Finset ℕ}
    (valid : Admissible s last used r) (form : ∀q∈s,IsPrimePow q) (count : s.card≤fuel) (ap : 0<a) (bp : 0<b)
    (fit : fits a b s) (pass : OMA.BinaryDemand.walk hints scale fuel last used r a b=true) :
    recognised (scale*used*denominator s)=true := by
  induction fuel generalizing last used r a b s with
  | zero =>
    have empty : s=∅ := card_eq_zero.mp (by omega)
    subst s
    have equal : a=b := by simpa [fits,denominator,numerator] using fit
    simpa [OMA.BinaryDemand.walk,equal,denominator] using pass
  | succ fuel ih =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    have f : fits A B s := (normalize ap s).mpr fit
    have cop : A.Coprime B := Nat.gcd_div_gcd_div_gcd_of_pos_left ap
    have clean := reduced_coprime valid cop f
    have gpos := Nat.gcd_pos_of_pos_left b ap
    have apos : 0<A := Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left a b)) gpos
    have bpos : 0<B := Nat.div_pos (Nat.le_of_dvd bp (Nat.gcd_dvd_right a b)) gpos
    have pos (q) (h : q∈s) : 0<q := by have := valid.lower q h; omega
    rw [OMA.BinaryDemand.walk] at pass
    simp only [show a / a.gcd b = A from rfl,show b / a.gcd b = B from rfl] at pass
    rw [if_neg (not_not_intro clean)] at pass
    by_cases eq : A=B
    · rw [if_pos eq] at pass
      have empty : s=∅ := by
        by_contra bad
        have strict := strict_product (nonempty_iff_ne_empty.mpr bad) pos
        have cancel : denominator s=numerator s := Nat.eq_of_mul_eq_mul_left bpos (by simpa [fits,eq] using f)
        omega
      simpa [empty,denominator] using pass
    · rw [if_neg eq] at pass
      have ba : B<A := by
        have weak : denominator s≤numerator s := Finset.prod_le_prod' (fun q _=>Nat.le_succ q)
        have dpos : 0<denominator s := prod_pos pos
        have ge : B≤A := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left B weak).trans f.symm.le) dpos
        omega
      rw [if_neg (by omega : ¬A<B)] at pass
      have ne : s.Nonempty := by
        by_contra no
        have empty := Finset.not_nonempty_iff_eq_empty.mp no
        apply eq
        simpa [fits,empty,denominator,numerator] using f
      let p := s.min' ne
      let tail := s.erase p
      have member : p∈s := min'_mem _ _
      have smallest (q) (h : q∈s) : p≤q := min'_le _ _ h
      obtain ⟨lo,hi⟩ := bounds ba bpos member smallest pos f (small_card valid)
      let first := max (last+1) (B/(A-B))
      have low : first≤p := max_le (valid.lower p member) lo
      have refined := adjusted_bound (hints used) hi cop f form valid.distinct smallest (small_card valid)
      have index : p-first ∈ List.range (adjust A B r (B*r/(A-B)) (hints used)+1-first) := List.mem_range.mpr (by omega)
      have chosen := List.all_eq_true.mp pass (p-first) index
      have exactP : max (last+1) (B/(A-B)) + (p-first) = p := by change first+(p-first)=p; omega
      have cost : charge p + (∑q∈tail, charge q) = ∑q∈s,charge q := add_sum_erase s charge member
      have enough : charge p≤r := by have := valid.budget; omega
      have remainder : p%2=1 := Nat.odd_iff.mp (valid.odd p member)
      simp only [exactP] at chosen
      rw [if_pos (And.intro remainder (And.intro enough (And.intro (valid.fresh p member) (real_block (form p member)))))] at chosen
      have tvalid : Admissible tail p (used*p) (r-charge p) := by
        constructor
        · intro q hq
          exact lt_of_le_of_ne (smallest q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        · exact fun q h => valid.odd q (mem_of_mem_erase h)
        · intro q h
          have old := mem_of_mem_erase h
          exact (valid.fresh q old).mul_right (valid.distinct q old p member (ne_of_mem_erase h))
        · exact fun q h t h' => valid.distinct q (mem_of_mem_erase h) t (mem_of_mem_erase h')
        · have := valid.budget; omega
      have size : tail.card+1=s.card := card_erase_add_one member
      have sub := ih tvalid (fun q h=>form q (mem_of_mem_erase h)) (by omega) (Nat.mul_pos apos (pos p member)) (Nat.mul_pos bpos (Nat.succ_pos p))
        ((remove_factor member).mp f) chosen
      have D : p*denominator tail=denominator s := mul_prod_erase s id member
      simpa only [←D,Nat.mul_assoc] using sub

end OMA.BinaryDemand

namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery OMA.BinarySearch

theorem actual {hints : ℕ → Hint} {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pass : OMA.BinaryDemand.check hints (n.factorization 2)=true) :
    recognised n=true := by
  let m := n.factorization 2
  let P := n.primeFactors.erase 2
  let v (p : ℕ) := p^(n.factorization p)
  let S := P.image v
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have facts (p) (mem : p∈P) : p.Prime ∧ p≠2 ∧ 0<n.factorization p := by
    obtain ⟨ne,pf⟩ := mem_erase.mp mem
    have prime := Nat.prime_of_mem_primeFactors pf
    exact ⟨prime,ne,prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)⟩
  have inj : Set.InjOn v ↑P := by
    intro p hp q hq eq
    obtain ⟨pr,_,e⟩ := facts p hp
    have dvd : p∣v p := dvd_pow_self p e.ne'
    rw [eq] at dvd
    exact (Nat.prime_dvd_prime_iff_eq pr (facts q hq).1).mp (pr.dvd_of_dvd_pow dvd)
  have prodV : denominator S=∏p∈P,v p := Finset.prod_image inj
  have prodN : numerator S=∏p∈P,(v p+1) := Finset.prod_image inj
  have product : 2^m * denominator S=n := by
    rw [prodV]
    exact (Finset.mul_prod_erase n.primeFactors v two).trans (Nat.prod_factorization_pow_eq_self h.2.ne')
  have sum : (2^m+1)*numerator S=2*n := by
    rw [prodN]
    have all := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
    simp only [Nat.add_comm 1] at all
    exact (Finset.mul_prod_erase n.primeFactors (fun p=>v p+1) two).trans all
  have odd (q) (mem : q∈S) : Odd q := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact ((facts p hp).1.odd_of_ne_two (facts p hp).2.1).pow
  have pow_dvd : 2^(∑q∈S,charge q)∣numerator S := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q mem=>charge_dvd (odd q mem))
  have budget : ∑q∈S,charge q ≤ m+1 := by
    have divides : 2^(∑q∈S,charge q) ∣ 2*n := sum ▸ dvd_mul_of_dvd_right pow_dvd _
    have limit := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp divides
    simpa [Nat.factorization_mul (by decide : (2:ℕ)≠0) h.2.ne',Nat.prime_two.factorization_self,m,Nat.add_comm] using limit
  have valid : Admissible S 1 1 (m+1) := by
    constructor
    · intro q mem
      obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
      obtain ⟨prime,_,e⟩ := facts p hp
      have low := Nat.pow_le_pow_right prime.pos (show 1≤n.factorization p from e)
      simpa [v] using prime.one_lt.trans_le (by simpa using low : p≤p^n.factorization p)
    · exact odd
    · simp
    · intro p hp q hq ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      have unequal : x≠y := fun eq=>ne (congrArg v eq)
      exact (((Nat.coprime_primes (facts x hx).1 (facts y hy).1).mpr unequal).pow_left _).pow_right _
    · exact budget
  have ratio : fits (2^(m+1)) (2^m+1) S := by
    unfold fits
    rw [sum,pow_succ,←product]
    ring
  have form (q) (mem : q∈S) : IsPrimePow q := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact (isPrimePow_nat_iff _).mpr ⟨p,n.factorization p,(facts p hp).1,(facts p hp).2.2,rfl⟩
  have done := OMA.BinaryDemand.walk_sound valid form (small_card valid) (Nat.pow_pos (by decide : 0<2)) (Nat.succ_pos (2^m)) ratio pass
  change recognised (2^m*1*denominator S)=true at done
  rw [Nat.mul_one,product] at done
  exact done

end OMA.BinaryDemand

namespace OMA.BinaryDemand.Level19
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
set_option Elab.async false
private def part0 (u : ℕ) : Hint := (if u<39 then (if u<13 then (if u<5 then (if u<3 then (if u=1 then some (19,[(3,1),(174763,1)]) else none) else (if u=3 then some (34,[(174763,1)]) else none)) else (if u<7 then (if u=5 then some (27,[(3,2),(174763,1)]) else none) else (if u<11 then (if u=7 then some (21,[(3,1),(174763,1)]) else none) else (if u=11 then some (20,[(3,2),(174763,1)]) else none)))) else (if u<19 then (if u<17 then (if u=13 then some (21,[(3,1),(7,1),(174763,1)]) else none) else (if u=17 then some (20,[(3,3),(174763,1)]) else none)) else (if u<21 then (if u=19 then some (19,[(3,1),(5,1),(174763,1)]) else none) else (if u<35 then (if u=21 then some (44,[(174763,1)]) else none) else (if u=35 then some (31,[(3,2),(174763,1)]) else none))))) else (if u<65 then (if u<55 then (if u<45 then (if u=39 then some (41,[(7,1),(174763,1)]) else none) else (if u=45 then some (34,[(174763,1)]) else none)) else (if u<57 then (if u=55 then some (29,[(3,3),(174763,1)]) else none) else (if u<63 then (if u=57 then some (33,[(5,1),(174763,1)]) else none) else (if u=63 then some (25,[(5,1),(174763,1)]) else none)))) else (if u<77 then (if u<75 then (if u=65 then some (30,[(3,2),(7,1),(174763,1)]) else none) else (if u=75 then some (34,[(13,1),(174763,1)]) else none)) else (if u<85 then (if u=77 then some (23,[(3,2),(174763,1)]) else none) else (if u<91 then (if u=85 then some (28,[(3,4),(174763,1)]) else none) else (if u=91 then some (24,[(3,1),(174763,1)]) else none))))))
private def part1 (u : ℕ) : Hint := (if u<273 then (if u<135 then (if u<115 then (if u<99 then (if u=95 then some (27,[(3,2),(174763,1)]) else none) else (if u=99 then some (25,[(5,1),(174763,1)]) else none)) else (if u<117 then (if u=115 then some (25,[(3,3),(174763,1)]) else none) else (if u<119 then (if u=117 then some (25,[(5,1),(7,1),(174763,1)]) else none) else (if u=119 then some (23,[(3,3),(174763,1)]) else none)))) else (if u<187 then (if u<143 then (if u=135 then some (27,[(7,1),(174763,1)]) else none) else (if u=143 then some (22,[(3,2),(7,1),(174763,1)]) else none)) else (if u<221 then (if u=187 then some (21,[(3,4),(174763,1)]) else none) else (if u<247 then (if u=221 then some (22,[(3,3),(7,1),(174763,1)]) else none) else (if u=247 then some (21,[(3,1),(5,1),(7,1),(174763,1)]) else none))))) else (if u<525 then (if u<385 then (if u<315 then (if u=273 then some (59,[(174763,1)]) else none) else (if u=315 then some (44,[(174763,1)]) else none)) else (if u<399 then (if u=385 then some (37,[(3,3),(174763,1)]) else none) else (if u<455 then (if u=399 then some (46,[(5,1),(174763,1)]) else none) else (if u=455 then some (38,[(3,2),(174763,1)]) else none)))) else (if u<595 then (if u<585 then (if u=525 then some (47,[(13,1),(174763,1)]) else none) else (if u=585 then some (41,[(7,1),(174763,1)]) else none)) else (if u<651 then (if u=595 then some (36,[(3,4),(174763,1)]) else none) else (if u<665 then (if u=651 then some (36,[(174763,1)]) else none) else (if u=665 then some (32,[(3,2),(174763,1)]) else none))))))
private def part2 (u : ℕ) : Hint := (if u<1001 then (if u<819 then (if u<741 then (if u<715 then (if u=693 then some (27,[(5,1),(174763,1)]) else none) else (if u=715 then some (34,[(3,3),(7,1),(174763,1)]) else none)) else (if u<777 then (if u=741 then some (41,[(5,1),(7,1),(174763,1)]) else none) else (if u<805 then (if u=777 then some (43,[(19,1),(174763,1)]) else none) else (if u=805 then some (28,[(3,3),(174763,1)]) else none)))) else (if u<935 then (if u<903 then (if u=819 then some (28,[(5,1),(174763,1)]) else none) else (if u=903 then some (43,[(11,1),(174763,1)]) else none)) else (if u<945 then (if u=935 then some (32,[(3,5),(174763,1)]) else none) else (if u<975 then (if u=945 then some (32,[(174763,1)]) else none) else (if u=975 then some (44,[(7,1),(174763,1)]) else none))))) else (if u<1209 then (if u<1045 then (if u<1015 then (if u=1001 then some (27,[(3,2),(174763,1)]) else none) else (if u=1015 then some (33,[(3,3),(174763,1)]) else none)) else (if u<1105 then (if u=1045 then some (29,[(3,3),(174763,1)]) else none) else (if u<1197 then (if u=1105 then some (33,[(3,4),(7,1),(174763,1)]) else none) else (if u=1197 then some (25,[(5,2),(174763,1)]) else none)))) else (if u<1265 then (if u<1235 then (if u=1209 then some (34,[(7,1),(174763,1)]) else none) else (if u=1235 then some (30,[(3,2),(7,1),(174763,1)]) else none)) else (if u<1287 then (if u=1265 then some (26,[(3,4),(174763,1)]) else none) else (if u<1309 then (if u=1287 then some (26,[(5,1),(7,1),(174763,1)]) else none) else (if u=1309 then some (24,[(3,4),(174763,1)]) else none))))))
private def part3 (u : ℕ) : Hint := (if u<1881 then (if u<1547 then (if u<1449 then (if u<1443 then (if u=1425 then some (35,[(13,1),(174763,1)]) else none) else (if u=1443 then some (39,[(7,1),(19,1),(174763,1)]) else none)) else (if u<1485 then (if u=1449 then some (24,[(5,1),(174763,1)]) else none) else (if u<1495 then (if u=1485 then some (29,[(7,1),(174763,1)]) else none) else (if u=1495 then some (27,[(3,3),(7,1),(174763,1)]) else none)))) else (if u<1595 then (if u<1575 then (if u=1547 then some (27,[(3,3),(174763,1)]) else none) else (if u=1575 then some (25,[(13,1),(174763,1)]) else none)) else (if u<1615 then (if u=1595 then some (30,[(3,4),(174763,1)]) else none) else (if u<1755 then (if u=1615 then some (29,[(3,4),(174763,1)]) else none) else (if u=1755 then some (30,[(7,2),(174763,1)]) else none))))) else (if u<2325 then (if u<1955 then (if u<1885 then (if u=1881 then some (25,[(5,2),(174763,1)]) else none) else (if u=1885 then some (31,[(3,3),(7,1),(174763,1)]) else none)) else (if u<2185 then (if u=1955 then some (25,[(3,5),(174763,1)]) else none) else (if u<2223 then (if u=2185 then some (25,[(3,3),(174763,1)]) else none) else (if u=2223 then some (25,[(5,2),(7,1),(174763,1)]) else none)))) else (if u<2475 then (if u<2431 then (if u=2325 then some (31,[(13,1),(174763,1)]) else none) else (if u=2431 then some (23,[(3,4),(7,1),(174763,1)]) else none)) else (if u<2565 then (if u=2475 then some (25,[(13,1),(174763,1)]) else none) else (if u<2691 then (if u=2565 then some (27,[(7,1),(174763,1)]) else none) else (if u=2691 then some (23,[(5,1),(7,1),(174763,1)]) else none))))))
private def part4 (u : ℕ) : Hint := (if u<7735 then (if u<5005 then (if u<3553 then (if u<2925 then (if u=2717 then some (23,[(3,2),(5,1),(7,1),(174763,1)]) else none) else (if u=2925 then some (26,[(7,1),(174763,1)]) else none)) else (if u<4095 then (if u=3553 then some (21,[(3,4),(5,1),(174763,1)]) else none) else (if u<4199 then (if u=4095 then some (59,[(174763,1)]) else none) else (if u=4199 then some (23,[(3,3),(5,1),(7,1),(174763,1)]) else none)))) else (if u<6545 then (if u<5187 then (if u=5005 then some (48,[(3,3),(174763,1)]) else none) else (if u=5187 then some (67,[(5,1),(174763,1)]) else none)) else (if u<6825 then (if u=6545 then some (42,[(3,5),(174763,1)]) else none) else (if u<7315 then (if u=6825 then some (69,[(174763,1)]) else none) else (if u=7315 then some (39,[(3,3),(174763,1)]) else none))))) else (if u<9765 then (if u<8645 then (if u<8463 then (if u=7735 then some (45,[(3,4),(174763,1)]) else none) else (if u=8463 then some (49,[(174763,1)]) else none)) else (if u<8855 then (if u=8645 then some (40,[(3,2),(174763,1)]) else none) else (if u<9009 then (if u=8855 then some (33,[(3,4),(174763,1)]) else none) else (if u=9009 then some (33,[(5,1),(174763,1)]) else none)))) else (if u<10101 then (if u<9975 then (if u=9765 then some (36,[(174763,1)]) else none) else (if u=9975 then some (52,[(13,1),(174763,1)]) else none)) else (if u<10395 then (if u=10101 then some (59,[(19,1),(174763,1)]) else none) else (if u<10465 then (if u=10395 then some (38,[(174763,1)]) else none) else (if u=10465 then some (35,[(3,3),(174763,1)]) else none))))))
private def part5 (u : ℕ) : Hint := (if u<13585 then (if u<12155 then (if u<11655 then (if u<11305 then (if u=11165 then some (39,[(3,4),(174763,1)]) else none) else (if u=11305 then some (37,[(3,4),(174763,1)]) else none)) else (if u<11739 then (if u=11655 then some (43,[(19,1),(174763,1)]) else none) else (if u<11935 then (if u=11739 then some (55,[(11,1),(174763,1)]) else none) else (if u=11935 then some (31,[(3,3),(174763,1)]) else none)))) else (if u<13167 then (if u<12369 then (if u=12155 then some (39,[(3,5),(7,1),(174763,1)]) else none) else (if u=12369 then some (35,[(5,1),(174763,1)]) else none)) else (if u<13195 then (if u=13167 then some (27,[(5,2),(174763,1)]) else none) else (if u<13545 then (if u=13195 then some (40,[(3,3),(174763,1)]) else none) else (if u=13545 then some (43,[(11,1),(174763,1)]) else none))))) else (if u<15295 then (if u<14105 then (if u<13685 then (if u=13585 then some (36,[(3,3),(7,1),(174763,1)]) else none) else (if u=13685 then some (31,[(3,5),(174763,1)]) else none)) else (if u<14245 then (if u=14105 then some (31,[(3,2),(174763,1)]) else none) else (if u<14763 then (if u=14245 then some (37,[(3,3),(19,1),(174763,1)]) else none) else (if u=14763 then some (48,[(5,1),(174763,1)]) else none)))) else (if u<16275 then (if u<15561 then (if u=15295 then some (28,[(3,3),(174763,1)]) else none) else (if u=15561 then some (29,[(5,2),(174763,1)]) else none)) else (if u<16445 then (if u=16275 then some (37,[(13,1),(174763,1)]) else none) else (if u<16835 then (if u=16445 then some (31,[(3,4),(7,1),(174763,1)]) else none) else (if u=16835 then some (37,[(3,2),(19,1),(174763,1)]) else none))))))
private def part6 (u : ℕ) : Hint := (if u<19019 then (if u<17955 then (if u<17255 then (if u<17157 then (if u=17017 then some (28,[(3,4),(174763,1)]) else none) else (if u=17157 then some (43,[(5,1),(11,1),(174763,1)]) else none)) else (if u<17325 then (if u=17255 then some (36,[(3,5),(174763,1)]) else none) else (if u<17765 then (if u=17325 then some (28,[(13,1),(174763,1)]) else none) else (if u=17765 then some (32,[(3,5),(174763,1)]) else none)))) else (if u<18445 then (if u<18135 then (if u=17955 then some (32,[(174763,1)]) else none) else (if u=18135 then some (34,[(7,1),(174763,1)]) else none)) else (if u<18525 then (if u=18445 then some (31,[(3,4),(174763,1)]) else none) else (if u<18837 then (if u=18525 then some (48,[(7,1),(174763,1)]) else none) else (if u=18837 then some (25,[(5,1),(174763,1)]) else none))))) else (if u<20995 then (if u<19425 then (if u<19305 then (if u=19019 then some (25,[(3,2),(5,1),(174763,1)]) else none) else (if u=19305 then some (35,[(7,2),(174763,1)]) else none)) else (if u<20475 then (if u=19425 then some (45,[(13,1),(19,1),(174763,1)]) else none) else (if u<20735 then (if u=20475 then some (32,[(174763,1)]) else none) else (if u=20735 then some (36,[(3,4),(7,1),(174763,1)]) else none)))) else (if u<21645 then (if u<21505 then (if u=20995 then some (34,[(3,4),(7,1),(174763,1)]) else none) else (if u=21505 then some (28,[(3,6),(174763,1)]) else none)) else (if u<21735 then (if u=21645 then some (39,[(7,1),(19,1),(174763,1)]) else none) else (if u<22165 then (if u=21735 then some (28,[(174763,1)]) else none) else (if u=22165 then some (31,[(3,3),(7,1),(174763,1)]) else none))))))
private def part7 (u : ℕ) : Hint := (if u<27417 then (if u<24871 then (if u<23023 then (if u<22971 then (if u=22575 then some (43,[(11,1),(13,1),(174763,1)]) else none) else (if u=22971 then some (32,[(5,1),(7,1),(174763,1)]) else none)) else (if u<24035 then (if u=23023 then some (23,[(3,3),(174763,1)]) else none) else (if u<24453 then (if u=24035 then some (26,[(3,4),(174763,1)]) else none) else (if u=24453 then some (26,[(5,2),(7,1),(174763,1)]) else none)))) else (if u<25415 then (if u<25025 then (if u=24871 then some (24,[(3,4),(5,1),(174763,1)]) else none) else (if u=25025 then some (27,[(3,2),(174763,1)]) else none)) else (if u<27115 then (if u=25415 then some (29,[(3,5),(7,1),(174763,1)]) else none) else (if u<27405 then (if u=27115 then some (33,[(3,6),(174763,1)]) else none) else (if u=27405 then some (33,[(174763,1)]) else none))))) else (if u<29925 then (if u<28215 then (if u<27531 then (if u=27417 then some (43,[(5,1),(7,1),(174763,1)]) else none) else (if u=27531 then some (23,[(5,2),(174763,1)]) else none)) else (if u<28405 then (if u=28215 then some (29,[(7,1),(174763,1)]) else none) else (if u<29393 then (if u=28405 then some (27,[(3,3),(7,1),(174763,1)]) else none) else (if u=29393 then some (25,[(3,3),(5,1),(174763,1)]) else none)))) else (if u<30225 then (if u<30107 then (if u=29925 then some (25,[(13,1),(174763,1)]) else none) else (if u=30107 then some (23,[(3,5),(174763,1)]) else none)) else (if u<32045 then (if u=30225 then some (36,[(7,1),(174763,1)]) else none) else (if u<32175 then (if u=32045 then some (34,[(3,5),(7,1),(174763,1)]) else none) else (if u=32175 then some (29,[(7,1),(174763,1)]) else none))))))
private def part8 (u : ℕ) : Hint := (if u<46189 then (if u<38675 then (if u<35581 then (if u<33411 then (if u=33345 then some (30,[(7,2),(174763,1)]) else none) else (if u=33411 then some (43,[(11,1),(19,1),(174763,1)]) else none)) else (if u<36075 then (if u=35581 then some (23,[(3,4),(174763,1)]) else none) else (if u<37145 then (if u=36075 then some (43,[(7,1),(19,1),(174763,1)]) else none) else (if u=37145 then some (25,[(3,5),(174763,1)]) else none)))) else (if u<41925 then (if u<40365 then (if u=38675 then some (27,[(3,3),(174763,1)]) else none) else (if u=40365 then some (27,[(7,2),(174763,1)]) else none)) else (if u<43225 then (if u=41925 then some (43,[(7,1),(11,1),(174763,1)]) else none) else (if u<44175 then (if u=43225 then some (25,[(3,1),(174763,1)]) else none) else (if u=44175 then some (31,[(13,1),(174763,1)]) else none))))) else (if u<55913 then (if u<50895 then (if u<47025 then (if u=46189 then some (23,[(3,4),(5,1),(7,1),(174763,1)]) else none) else (if u=47025 then some (25,[(13,1),(174763,1)]) else none)) else (if u<51129 then (if u=50895 then some (31,[(7,2),(174763,1)]) else none) else (if u<55575 then (if u=51129 then some (23,[(5,2),(7,1),(174763,1)]) else none) else (if u=55575 then some (26,[(7,1),(174763,1)]) else none)))) else (if u<95095 then (if u<85085 then (if u=55913 then some (23,[(3,5),(7,1),(174763,1)]) else none) else (if u=85085 then some (59,[(3,5),(174763,1)]) else none)) else (if u<115115 then (if u=95095 then some (54,[(3,3),(174763,1)]) else none) else (if u<124355 then (if u=115115 then some (45,[(3,4),(174763,1)]) else none) else (if u=124355 then some (46,[(3,5),(174763,1)]) else none))))))
private def part9 (u : ℕ) : Hint := (if u<176085 then (if u<151515 then (if u<145145 then (if u<129675 then (if u=126945 then some (49,[(174763,1)]) else none) else (if u=129675 then some (88,[(174763,1)]) else none)) else (if u<146965 then (if u=145145 then some (53,[(3,4),(174763,1)]) else none) else (if u<150535 then (if u=146965 then some (49,[(3,4),(174763,1)]) else none) else (if u=150535 then some (38,[(3,6),(174763,1)]) else none)))) else (if u<160797 then (if u<155155 then (if u=151515 then some (59,[(19,1),(174763,1)]) else none) else (if u=155155 then some (37,[(3,3),(174763,1)]) else none)) else (if u<168245 then (if u=160797 then some (53,[(5,1),(174763,1)]) else none) else (if u<171171 then (if u=168245 then some (34,[(3,4),(174763,1)]) else none) else (if u=171171 then some (34,[(5,2),(174763,1)]) else none))))) else (if u<197505 then (if u<185185 then (if u<177905 then (if u=176085 then some (55,[(11,1),(174763,1)]) else none) else (if u=177905 then some (40,[(3,5),(174763,1)]) else none)) else (if u<189805 then (if u=185185 then some (47,[(3,3),(19,1),(174763,1)]) else none) else (if u<191919 then (if u=189805 then some (45,[(3,6),(174763,1)]) else none) else (if u=191919 then some (76,[(5,1),(174763,1)]) else none)))) else (if u<202895 then (if u<198835 then (if u=197505 then some (40,[(174763,1)]) else none) else (if u=198835 then some (36,[(3,3),(174763,1)]) else none)) else (if u<211575 then (if u=202895 then some (32,[(3,5),(174763,1)]) else none) else (if u<215215 then (if u=211575 then some (59,[(174763,1)]) else none) else (if u=215215 then some (45,[(3,3),(174763,1)]) else none))))))
private def part10 (u : ℕ) : Hint := (if u<267995 then (if u<239785 then (if u<225225 then (if u<224315 then (if u=223041 then some (61,[(5,1),(11,1),(174763,1)]) else none) else (if u=224315 then some (47,[(3,5),(174763,1)]) else none)) else (if u<226765 then (if u=225225 then some (38,[(174763,1)]) else none) else (if u<230945 then (if u=226765 then some (31,[(3,3),(174763,1)]) else none) else (if u=230945 then some (41,[(3,5),(7,1),(174763,1)]) else none)))) else (if u<252525 then (if u<242165 then (if u=239785 then some (35,[(3,4),(174763,1)]) else none) else (if u=242165 then some (40,[(3,5),(19,1),(174763,1)]) else none)) else (if u<256795 then (if u=252525 then some (72,[(19,1),(174763,1)]) else none) else (if u<260015 then (if u=256795 then some (34,[(3,5),(174763,1)]) else none) else (if u=260015 then some (32,[(3,5),(174763,1)]) else none))))) else (if u<293475 then (if u<270655 then (if u<268345 then (if u=267995 then some (31,[(3,2),(174763,1)]) else none) else (if u=268345 then some (43,[(3,6),(174763,1)]) else none)) else (if u<279565 then (if u=270655 then some (40,[(3,3),(174763,1)]) else none) else (if u<286195 then (if u=279565 then some (35,[(3,6),(7,1),(174763,1)]) else none) else (if u=286195 then some (44,[(3,4),(19,1),(174763,1)]) else none)))) else (if u<309225 then (if u<303485 then (if u=293475 then some (66,[(11,1),(174763,1)]) else none) else (if u=303485 then some (37,[(3,4),(174763,1)]) else none)) else (if u<312455 then (if u=309225 then some (38,[(13,1),(174763,1)]) else none) else (if u<313131 then (if u=312455 then some (31,[(3,4),(7,1),(174763,1)]) else none) else (if u=313131 then some (47,[(19,1),(174763,1)]) else none))))))
private def part11 (u : ℕ) : Hint := (if u<357903 then (if u<332605 then (if u<322245 then (if u<319865 then (if u=316407 then some (62,[(5,1),(31,1),(174763,1)]) else none) else (if u=319865 then some (42,[(3,2),(174763,1)]) else none)) else (if u<323323 then (if u=322245 then some (31,[(174763,1)]) else none) else (if u<329175 then (if u=323323 then some (25,[(3,4),(5,1),(174763,1)]) else none) else (if u=329175 then some (28,[(13,1),(174763,1)]) else none)))) else (if u<347529 then (if u<346115 then (if u=332605 then some (43,[(3,4),(11,1),(174763,1)]) else none) else (if u=346115 then some (31,[(3,4),(174763,1)]) else none)) else (if u<350455 then (if u=347529 then some (67,[(5,1),(17,1),(174763,1)]) else none) else (if u<352495 then (if u=350455 then some (31,[(3,4),(174763,1)]) else none) else (if u=352495 then some (41,[(3,6),(7,1),(174763,1)]) else none))))) else (if u<384615 then (if u<366795 then (if u<363909 then (if u=357903 then some (25,[(5,2),(174763,1)]) else none) else (if u=363909 then some (43,[(11,1),(174763,1)]) else none)) else (if u<369075 then (if u=366795 then some (36,[(7,2),(174763,1)]) else none) else (if u<376805 then (if u=369075 then some (56,[(13,1),(174763,1)]) else none) else (if u=376805 then some (31,[(3,5),(7,1),(174763,1)]) else none)))) else (if u<391391 then (if u<389025 then (if u=384615 then some (37,[(19,1),(174763,1)]) else none) else (if u=389025 then some (32,[(174763,1)]) else none)) else (if u<396865 then (if u=391391 then some (23,[(3,5),(174763,1)]) else none) else (if u<408595 then (if u=396865 then some (32,[(3,6),(174763,1)]) else none) else (if u=408595 then some (28,[(3,6),(174763,1)]) else none))))))
private def part12 (u : ℕ) : Hint := (if u<449735 then (if u<421135 then (if u<413105 then (if u<412965 then (if u=409045 then some (31,[(3,3),(174763,1)]) else none) else (if u=412965 then some (28,[(174763,1)]) else none)) else (if u<416325 then (if u=413105 then some (37,[(3,4),(19,1),(174763,1)]) else none) else (if u<418285 then (if u=416325 then some (65,[(31,1),(174763,1)]) else none) else (if u=418285 then some (38,[(3,4),(174763,1)]) else none)))) else (if u<428925 then (if u<425425 then (if u=421135 then some (31,[(3,3),(7,1),(174763,1)]) else none) else (if u=425425 then some (29,[(3,4),(174763,1)]) else none)) else (if u<434343 then (if u=428925 then some (45,[(11,1),(13,1),(174763,1)]) else none) else (if u<437437 then (if u=434343 then some (54,[(11,1),(19,1),(174763,1)]) else none) else (if u=437437 then some (23,[(3,3),(5,1),(174763,1)]) else none))))) else (if u<476905 then (if u<457275 then (if u<451269 then (if u=449735 then some (37,[(3,5),(7,1),(19,1),(174763,1)]) else none) else (if u=451269 then some (30,[(5,3),(174763,1)]) else none)) else (if u<470925 then (if u=457275 then some (67,[(17,1),(174763,1)]) else none) else (if u<475475 then (if u=470925 then some (28,[(174763,1)]) else none) else (if u=475475 then some (27,[(3,2),(174763,1)]) else none)))) else (if u<488215 then (if u<482885 then (if u=476905 then some (31,[(3,5),(7,1),(174763,1)]) else none) else (if u=482885 then some (30,[(3,5),(7,1),(174763,1)]) else none)) else (if u<501165 then (if u=488215 then some (39,[(3,3),(19,1),(174763,1)]) else none) else (if u<534905 then (if u=501165 then some (43,[(11,1),(19,1),(174763,1)]) else none) else (if u=534905 then some (31,[(3,5),(174763,1)]) else none))))))
private def part13 (u : ℕ) : Hint := (if u<766935 then (if u<642785 then (if u<602175 then (if u<593775 then (if u=574275 then some (38,[(7,1),(174763,1)]) else none) else (if u=593775 then some (33,[(174763,1)]) else none)) else (if u<611325 then (if u=602175 then some (37,[(13,1),(19,1),(174763,1)]) else none) else (if u<634809 then (if u=611325 then some (29,[(7,1),(174763,1)]) else none) else (if u=634809 then some (43,[(5,1),(11,1),(174763,1)]) else none)))) else (if u<685425 then (if u<676039 then (if u=642785 then some (31,[(3,4),(7,1),(174763,1)]) else none) else (if u=676039 then some (23,[(3,4),(5,1),(174763,1)]) else none)) else (if u<734825 then (if u=685425 then some (49,[(7,1),(174763,1)]) else none) else (if u<737035 then (if u=734825 then some (27,[(3,3),(174763,1)]) else none) else (if u=737035 then some (30,[(3,6),(7,1),(174763,1)]) else none))))) else (if u<1551225 then (if u<835275 then (if u<796575 then (if u=766935 then some (27,[(7,2),(174763,1)]) else none) else (if u=796575 then some (43,[(7,1),(11,1),(174763,1)]) else none)) else (if u<993395 then (if u=835275 then some (43,[(11,1),(13,1),(19,1),(174763,1)]) else none) else (if u<1178931 then (if u=993395 then some (31,[(3,5),(7,1),(174763,1)]) else none) else (if u=1178931 then some (43,[(5,1),(7,1),(11,1),(174763,1)]) else none)))) else (if u<1956955 then (if u<1616615 then (if u=1551225 then some (43,[(7,1),(11,1),(19,1),(174763,1)]) else none) else (if u=1616615 then some (73,[(3,5),(174763,1)]) else none)) else (if u<2187185 then (if u=1956955 then some (57,[(3,6),(174763,1)]) else none) else (if u<2467465 then (if u=2187185 then some (51,[(3,4),(174763,1)]) else none) else (if u=2467465 then some (68,[(3,6),(174763,1)]) else none))))))
private def part14 (u : ℕ) : Hint := (if u<3998995 then (if u<3380195 then (if u<2947945 then (if u<2860165 then (if u=2637635 then some (45,[(3,5),(174763,1)]) else none) else (if u=2860165 then some (40,[(3,6),(174763,1)]) else none)) else (if u<3148145 then (if u=2947945 then some (38,[(3,3),(174763,1)]) else none) else (if u<3338335 then (if u=3148145 then some (59,[(3,5),(19,1),(174763,1)]) else none) else (if u=3338335 then some (48,[(3,5),(174763,1)]) else none)))) else (if u<3568565 then (if u<3518515 then (if u=3380195 then some (43,[(3,5),(174763,1)]) else none) else (if u=3518515 then some (59,[(3,3),(174763,1)]) else none)) else (if u<3658655 then (if u=3568565 then some (31,[(3,4),(174763,1)]) else none) else (if u<3855005 then (if u=3658655 then some (56,[(3,5),(174763,1)]) else none) else (if u=3855005 then some (31,[(3,5),(174763,1)]) else none))))) else (if u<4365515 then (if u<4089085 then (if u<4019925 then (if u=3998995 then some (47,[(3,6),(174763,1)]) else none) else (if u=4019925 then some (76,[(174763,1)]) else none)) else (if u<4259255 then (if u=4089085 then some (50,[(3,3),(174763,1)]) else none) else (if u<4279275 then (if u=4259255 then some (42,[(3,4),(19,1),(174763,1)]) else none) else (if u=4279275 then some (40,[(174763,1)]) else none)))) else (if u<4509505 then (if u<4499495 then (if u=4365515 then some (41,[(3,7),(174763,1)]) else none) else (if u=4499495 then some (40,[(3,4),(174763,1)]) else none)) else (if u<4555915 then (if u=4509505 then some (59,[(3,8),(174763,1)]) else none) else (if u<4601135 then (if u=4555915 then some (36,[(3,4),(174763,1)]) else none) else (if u=4601135 then some (49,[(3,5),(174763,1)]) else none))))))
private def part15 (u : ℕ) : Hint := (if u<5370365 then (if u<5040035 then (if u<4797975 then (if u<4696965 then (if u=4666585 then some (31,[(3,6),(174763,1)]) else none) else (if u=4696965 then some (47,[(19,1),(174763,1)]) else none)) else (if u<4949945 then (if u=4797975 then some (107,[(174763,1)]) else none) else (if u<5020015 then (if u=4949945 then some (43,[(3,4),(174763,1)]) else none) else (if u=5020015 then some (59,[(3,6),(174763,1)]) else none)))) else (if u<5159245 then (if u<5098555 then (if u=5040035 then some (53,[(3,6),(174763,1)]) else none) else (if u=5098555 then some (47,[(3,6),(174763,1)]) else none)) else (if u<5311735 then (if u=5159245 then some (43,[(3,6),(174763,1)]) else none) else (if u<5347265 then (if u=5311735 then some (36,[(3,6),(7,1),(174763,1)]) else none) else (if u=5347265 then some (43,[(3,5),(174763,1)]) else none))))) else (if u<5576025 then (if u<5458635 then (if u<5437705 then (if u=5370365 then some (53,[(3,4),(19,1),(174763,1)]) else none) else (if u=5437705 then some (53,[(3,4),(174763,1)]) else none)) else (if u<5515055 then (if u=5458635 then some (43,[(11,1),(174763,1)]) else none) else (if u<5569795 then (if u=5515055 then some (31,[(3,5),(174763,1)]) else none) else (if u=5569795 then some (37,[(3,6),(19,1),(174763,1)]) else none)))) else (if u<5883955 then (if u<5740735 then (if u=5576025 then some (88,[(11,1),(174763,1)]) else none) else (if u=5740735 then some (37,[(3,3),(19,1),(174763,1)]) else none)) else (if u<5949489 then (if u=5883955 then some (33,[(3,6),(174763,1)]) else none) else (if u<6122655 then (if u=5949489 then some (59,[(5,1),(174763,1)]) else none) else (if u=6122655 then some (31,[(174763,1)]) else none))))))
private def part16 (u : ℕ) : Hint := (if u<7436429 then (if u<6953765 then (if u<6515145 then (if u<6319495 then (if u=6241235 then some (50,[(3,4),(174763,1)]) else none) else (if u=6319495 then some (43,[(3,4),(11,1),(174763,1)]) else none)) else (if u<6582485 then (if u=6515145 then some (54,[(11,1),(19,1),(174763,1)]) else none) else (if u<6914271 then (if u=6582485 then some (37,[(3,5),(19,1),(174763,1)]) else none) else (if u=6914271 then some (43,[(5,1),(11,1),(174763,1)]) else none)))) else (if u<7022785 then (if u<6981975 then (if u=6953765 then some (36,[(3,5),(174763,1)]) else none) else (if u=6981975 then some (31,[(174763,1)]) else none)) else (if u<7159295 then (if u=7022785 then some (43,[(3,6),(19,1),(174763,1)]) else none) else (if u<7307685 then (if u=7159295 then some (31,[(3,5),(7,1),(174763,1)]) else none) else (if u=7307685 then some (41,[(174763,1)]) else none))))) else (if u<7962955 then (if u<7782005 then (if u<7692685 then (if u=7436429 then some (23,[(3,5),(5,1),(174763,1)]) else none) else (if u=7692685 then some (53,[(3,7),(174763,1)]) else none)) else (if u<7828275 then (if u=7782005 then some (47,[(3,7),(174763,1)]) else none) else (if u<7910175 then (if u=7828275 then some (58,[(19,1),(174763,1)]) else none) else (if u=7910175 then some (84,[(31,1),(174763,1)]) else none)))) else (if u<8107385 then (if u<8083075 then (if u=7962955 then some (43,[(3,3),(19,1),(174763,1)]) else none) else (if u=8083075 then some (29,[(3,4),(174763,1)]) else none)) else (if u<8161615 then (if u=8107385 then some (37,[(3,7),(7,1),(174763,1)]) else none) else (if u<8252517 then (if u=8161615 then some (43,[(3,6),(174763,1)]) else none) else (if u=8252517 then some (71,[(5,1),(11,1),(174763,1)]) else none))))))
private def part17 (u : ℕ) : Hint := (if u<9645545 then (if u<8947575 then (if u<8544965 then (if u<8333325 then (if u=8299655 then some (46,[(3,5),(19,1),(174763,1)]) else none) else (if u=8333325 then some (37,[(19,1),(174763,1)]) else none)) else (if u<8666515 then (if u=8544965 then some (42,[(3,5),(7,1),(174763,1)]) else none) else (if u<8688225 then (if u=8666515 then some (31,[(3,6),(7,1),(174763,1)]) else none) else (if u=8688225 then some (75,[(17,1),(174763,1)]) else none)))) else (if u<9408035 then (if u<9097725 then (if u=8947575 then some (28,[(174763,1)]) else none) else (if u=9097725 then some (49,[(11,1),(174763,1)]) else none)) else (if u<9466275 then (if u=9408035 then some (31,[(3,4),(174763,1)]) else none) else (if u<9468745 then (if u=9466275 then some (82,[(37,1),(174763,1)]) else none) else (if u=9468745 then some (41,[(3,6),(7,2),(174763,1)]) else none))))) else (if u<11538835 then (if u<10927345 then (if u<10858575 then (if u=9645545 then some (43,[(3,5),(11,1),(174763,1)]) else none) else (if u=10858575 then some (68,[(11,1),(19,1),(174763,1)]) else none)) else (if u<11228945 then (if u=10927345 then some (31,[(3,6),(7,1),(174763,1)]) else none) else (if u<11441325 then (if u=11228945 then some (37,[(3,4),(19,1),(174763,1)]) else none) else (if u=11441325 then some (40,[(13,1),(174763,1)]) else none)))) else (if u<12306385 then (if u<11707059 then (if u=11538835 then some (43,[(3,6),(174763,1)]) else none) else (if u=11707059 then some (70,[(5,1),(31,1),(174763,1)]) else none)) else (if u<12337325 then (if u=12306385 then some (43,[(3,4),(11,1),(19,1),(174763,1)]) else none) else (if u<12858573 then (if u=12337325 then some (29,[(3,5),(174763,1)]) else none) else (if u=12858573 then some (67,[(5,1),(17,1),(174763,1)]) else none))))))
private def part18 (u : ℕ) : Hint := (if u<29473275 then (if u<15404025 then (if u<13605501 then (if u<13464633 then (if u=13042315 then some (39,[(3,6),(7,1),(19,1),(174763,1)]) else none) else (if u=13464633 then some (43,[(11,1),(19,1),(174763,1)]) else none)) else (if u<14010087 then (if u=13605501 then some (61,[(5,1),(11,1),(31,1),(174763,1)]) else none) else (if u<14452295 then (if u=14010087 then some (77,[(5,1),(174763,1)]) else none) else (if u=14452295 then some (41,[(3,7),(7,2),(174763,1)]) else none)))) else (if u<16919175 then (if u<15870225 then (if u=15404025 then some (67,[(19,1),(31,1),(174763,1)]) else none) else (if u=15870225 then some (48,[(11,1),(13,1),(174763,1)]) else none)) else (if u<17901975 then (if u=16919175 then some (67,[(17,1),(19,1),(174763,1)]) else none) else (if u<21248175 then (if u=17901975 then some (61,[(11,1),(31,1),(174763,1)]) else none) else (if u=21248175 then some (39,[(7,1),(174763,1)]) else none))))) else (if u<60665605 then (if u<50115065 then (if u<37182145 then (if u=29473275 then some (45,[(7,1),(11,1),(174763,1)]) else none) else (if u=37182145 then some (75,[(3,6),(174763,1)]) else none)) else (if u<56751695 then (if u=50115065 then some (53,[(3,5),(174763,1)]) else none) else (if u<59814755 then (if u=56751695 then some (70,[(3,7),(174763,1)]) else none) else (if u=59814755 then some (87,[(3,5),(174763,1)]) else none)))) else (if u<69514445 then (if u<67802735 then (if u=60665605 then some (34,[(3,6),(174763,1)]) else none) else (if u=67802735 then some (31,[(3,4),(174763,1)]) else none)) else (if u<72407335 then (if u=69514445 then some (71,[(3,5),(174763,1)]) else none) else (if u<75980905 then (if u=72407335 then some (55,[(3,6),(19,1),(174763,1)]) else none) else (if u=75980905 then some (47,[(3,6),(174763,1)]) else none))))))
private def part19 (u : ℕ) : Hint := (if u<103488385 then (if u<91296205 then (if u<84149065 then (if u<80925845 then (if u=76491415 then some (51,[(3,6),(174763,1)]) else none) else (if u=80925845 then some (57,[(3,4),(174763,1)]) else none)) else (if u<85680595 then (if u=84149065 then some (51,[(3,6),(174763,1)]) else none) else (if u<88665115 then (if u=85680595 then some (75,[(3,8),(174763,1)]) else none) else (if u=88665115 then some (31,[(3,6),(174763,1)]) else none)))) else (if u<94048955 then (if u<91976885 then (if u=91296205 then some (70,[(3,6),(19,1),(174763,1)]) else none) else (if u=91976885 then some (47,[(3,7),(174763,1)]) else none)) else (if u<97592495 then (if u=94048955 then some (43,[(3,4),(174763,1)]) else none) else (if u<98613515 then (if u=97592495 then some (40,[(3,5),(19,1),(174763,1)]) else none) else (if u=98613515 then some (66,[(3,5),(31,1),(174763,1)]) else none))))) else (if u<108313205 then (if u<104786045 then (if u<103718615 then (if u=103488385 then some (31,[(3,5),(174763,1)]) else none) else (if u=103718615 then some (58,[(3,9),(174763,1)]) else none)) else (if u<105826105 then (if u=104786045 then some (31,[(3,5),(174763,1)]) else none) else (if u<106100995 then (if u=105826105 then some (42,[(3,6),(174763,1)]) else none) else (if u=106100995 then some (66,[(3,6),(174763,1)]) else none)))) else (if u<113418305 then (if u<109073965 then (if u=108313205 then some (67,[(3,5),(174763,1)]) else none) else (if u=109073965 then some (40,[(3,3),(174763,1)]) else none)) else (if u<115970855 then (if u=113418305 then some (43,[(3,5),(174763,1)]) else none) else (if u<118012895 then (if u=115970855 then some (47,[(3,7),(174763,1)]) else none) else (if u=118012895 then some (73,[(3,5),(37,1),(174763,1)]) else none))))))
private def part20 (u : ℕ) : Hint := (if u<150515365 then (if u<135370235 then (if u<130775645 then (if u<125067215 then (if u=123518395 then some (44,[(3,5),(19,1),(174763,1)]) else none) else (if u=125067215 then some (46,[(3,5),(174763,1)]) else none)) else (if u<132657525 then (if u=130775645 then some (71,[(3,9),(174763,1)]) else none) else (if u<135330965 then (if u=132657525 then some (31,[(174763,1)]) else none) else (if u=135330965 then some (31,[(3,7),(174763,1)]) else none)))) else (if u<145348385 then (if u<143548405 then (if u=135370235 then some (55,[(3,5),(19,1),(174763,1)]) else none) else (if u=143548405 then some (43,[(3,5),(174763,1)]) else none)) else (if u<147962815 then (if u=145348385 then some (43,[(3,5),(11,1),(174763,1)]) else none) else (if u<148737225 then (if u=147962815 then some (47,[(3,6),(19,1),(174763,1)]) else none) else (if u=148737225 then some (99,[(174763,1)]) else none))))) else (if u<164663785 then (if u<158333175 then (if u<151296145 then (if u=150515365 then some (62,[(3,6),(31,1),(174763,1)]) else none) else (if u=151296145 then some (55,[(3,3),(174763,1)]) else none)) else (if u<159936595 then (if u=158333175 then some (41,[(174763,1)]) else none) else (if u<161524055 then (if u=159936595 then some (31,[(3,6),(174763,1)]) else none) else (if u=161524055 then some (37,[(3,7),(19,1),(174763,1)]) else none)))) else (if u<165370205 then (if u<165320155 then (if u=164663785 then some (31,[(3,6),(7,1),(174763,1)]) else none) else (if u=165320155 then some (67,[(3,6),(174763,1)]) else none)) else (if u<166481315 then (if u=165370205 then some (47,[(3,4),(174763,1)]) else none) else (if u<166851685 then (if u=166481315 then some (37,[(3,4),(19,1),(174763,1)]) else none) else (if u=166851685 then some (59,[(3,8),(19,1),(174763,1)]) else none))))))
private def part21 (u : ℕ) : Hint := (if u<206312925 then (if u<188646535 then (if u<178986115 then (if u<172856775 then (if u=171956785 then some (47,[(3,6),(174763,1)]) else none) else (if u=172856775 then some (66,[(11,1),(174763,1)]) else none)) else (if u<185740555 then (if u=178986115 then some (42,[(3,8),(174763,1)]) else none) else (if u<186481295 then (if u=185740555 then some (59,[(3,6),(19,1),(174763,1)]) else none) else (if u=186481295 then some (55,[(3,6),(174763,1)]) else none)))) else (if u<193908715 then (if u<190892065 then (if u=188646535 then some (50,[(3,6),(174763,1)]) else none) else (if u=190892065 then some (40,[(3,6),(19,1),(174763,1)]) else none)) else (if u<197848805 then (if u=193908715 then some (56,[(3,8),(174763,1)]) else none) else (if u<201969495 then (if u=197848805 then some (43,[(3,5),(174763,1)]) else none) else (if u=201969495 then some (43,[(11,1),(19,1),(174763,1)]) else none))))) else (if u<234409175 then (if u<221847535 then (if u<219237865 then (if u=206312925 then some (118,[(11,1),(174763,1)]) else none) else (if u=219237865 then some (43,[(3,6),(174763,1)]) else none)) else (if u<230925695 then (if u=221847535 then some (43,[(3,6),(11,1),(174763,1)]) else none) else (if u<233821315 then (if u=230925695 then some (48,[(3,4),(19,1),(174763,1)]) else none) else (if u=233821315 then some (45,[(3,4),(11,1),(174763,1)]) else none)))) else (if u<251328935 then (if u<245215425 then (if u=234409175 then some (29,[(3,5),(174763,1)]) else none) else (if u=245215425 then some (81,[(174763,1)]) else none)) else (if u<252407155 then (if u=251328935 then some (31,[(3,7),(7,1),(174763,1)]) else none) else (if u<255828027 then (if u=252407155 then some (47,[(3,5),(19,1),(174763,1)]) else none) else (if u=255828027 then some (43,[(5,1),(11,1),(174763,1)]) else none))))))
private def part22 (u : ℕ) : Hint := (if u<334626215 then (if u<292676475 then (if u<284629345 then (if u<269334975 then (if u=266060795 then some (59,[(3,9),(174763,1)]) else none) else (if u=269334975 then some (67,[(17,1),(174763,1)]) else none)) else (if u<287934185 then (if u=284629345 then some (53,[(3,7),(19,1),(174763,1)]) else none) else (if u<288198365 then (if u=287934185 then some (44,[(3,7),(19,1),(174763,1)]) else none) else (if u=288198365 then some (53,[(3,7),(174763,1)]) else none)))) else (if u<299973245 then (if u<293454525 then (if u=292676475 then some (107,[(31,1),(174763,1)]) else none) else (if u=293454525 then some (73,[(37,1),(174763,1)]) else none)) else (if u<301979755 then (if u=299973245 then some (37,[(3,7),(7,1),(19,1),(174763,1)]) else none) else (if u<321464325 then (if u=301979755 then some (43,[(3,6),(19,1),(174763,1)]) else none) else (if u=321464325 then some (93,[(17,1),(174763,1)]) else none))))) else (if u<356885165 then (if u<340137525 then (if u<336615825 then (if u=334626215 then some (43,[(3,7),(174763,1)]) else none) else (if u=336615825 then some (43,[(11,1),(19,1),(174763,1)]) else none)) else (if u<350252175 then (if u=340137525 then some (82,[(11,1),(31,1),(174763,1)]) else none) else (if u<350343565 then (if u=350252175 then some (115,[(174763,1)]) else none) else (if u=350343565 then some (43,[(3,6),(7,2),(174763,1)]) else none)))) else (if u<379040025 then (if u<373593675 then (if u=356885165 then some (43,[(3,5),(11,1),(19,1),(174763,1)]) else none) else (if u=373593675 then some (67,[(11,1),(17,1),(174763,1)]) else none)) else (if u<407049825 then (if u=379040025 then some (79,[(174763,1)]) else none) else (if u<503403537 then (if u=407049825 then some (78,[(11,1),(37,1),(174763,1)]) else none) else (if u=503403537 then some (61,[(5,1),(11,1),(31,1),(174763,1)]) else none))))))
private def part23 (u : ℕ) : Hint := (if u<1598832235 then (if u<727524525 then (if u<577442775 then (if u<552918639 then (if u=529981725 then some (67,[(17,1),(31,1),(174763,1)]) else none) else (if u=552918639 then some (67,[(5,1),(11,1),(17,1),(174763,1)]) else none)) else (if u<634240425 then (if u=577442775 then some (76,[(31,1),(37,1),(174763,1)]) else none) else (if u<662373075 then (if u=634240425 then some (73,[(17,1),(37,1),(174763,1)]) else none) else (if u=662373075 then some (61,[(11,1),(19,1),(31,1),(174763,1)]) else none)))) else (if u<1032069675 then (if u<784372953 then (if u=727524525 then some (67,[(11,1),(17,1),(19,1),(174763,1)]) else none) else (if u=784372953 then some (67,[(5,1),(17,1),(31,1),(174763,1)]) else none)) else (if u<1152646495 then (if u=1032069675 then some (67,[(17,1),(19,1),(31,1),(174763,1)]) else none) else (if u<1375739365 then (if u=1152646495 then some (31,[(3,6),(174763,1)]) else none) else (if u=1375739365 then some (105,[(3,6),(174763,1)]) else none))))) else (if u<2099812715 then (if u<1759302545 then (if u<1747560815 then (if u=1598832235 then some (72,[(3,6),(174763,1)]) else none) else (if u=1747560815 then some (47,[(3,7),(174763,1)]) else none)) else (if u<1854257405 then (if u=1759302545 then some (38,[(3,7),(174763,1)]) else none) else (if u<1970653685 then (if u=1854257405 then some (64,[(3,5),(174763,1)]) else none) else (if u=1970653685 then some (84,[(3,9),(174763,1)]) else none)))) else (if u<2268110845 then (if u<2154947795 then (if u=2099812715 then some (73,[(3,7),(19,1),(174763,1)]) else none) else (if u=2154947795 then some (43,[(3,5),(174763,1)]) else none)) else (if u<2440322885 then (if u=2268110845 then some (63,[(3,6),(31,1),(174763,1)]) else none) else (if u<2491203715 then (if u=2440322885 then some (65,[(3,7),(174763,1)]) else none) else (if u=2491203715 then some (67,[(3,6),(174763,1)]) else none))))))
private def part24 (u : ℕ) : Hint := (if u<3267178915 then (if u<2811293485 then (if u<2656098445 then (if u<2639932295 then (if u=2572034465 then some (90,[(3,5),(174763,1)]) else none) else (if u=2639932295 then some (71,[(3,8),(174763,1)]) else none)) else (if u<2667329665 then (if u=2656098445 then some (53,[(3,8),(174763,1)]) else none) else (if u<2714296585 then (if u=2667329665 then some (47,[(3,8),(174763,1)]) else none) else (if u=2714296585 then some (73,[(3,6),(37,1),(174763,1)]) else none)))) else (if u<3007839835 then (if u<2830182355 then (if u=2811293485 then some (49,[(3,6),(174763,1)]) else none) else (if u=2830182355 then some (46,[(3,6),(19,1),(174763,1)]) else none)) else (if u<3113515405 then (if u=3007839835 then some (75,[(3,10),(174763,1)]) else none) else (if u<3170182015 then (if u=3113515405 then some (46,[(3,6),(19,1),(174763,1)]) else none) else (if u=3170182015 then some (93,[(3,8),(174763,1)]) else none))))) else (if u<3648700055 then (if u<3403144745 then (if u<3289130845 then (if u=3267178915 then some (47,[(3,6),(174763,1)]) else none) else (if u=3289130845 then some (43,[(3,6),(174763,1)]) else none)) else (if u<3461853395 then (if u=3403144745 then some (47,[(3,7),(19,1),(174763,1)]) else none) else (if u<3479811335 then (if u=3461853395 then some (61,[(3,7),(31,1),(174763,1)]) else none) else (if u=3479811335 then some (48,[(3,4),(174763,1)]) else none)))) else (if u<3802363565 then (if u<3684265585 then (if u=3648700055 then some (81,[(3,5),(31,1),(174763,1)]) else none) else (if u=3684265585 then some (73,[(3,8),(174763,1)]) else none)) else (if u<3837588755 then (if u=3802363565 then some (67,[(3,7),(174763,1)]) else none) else (if u<3925736815 then (if u=3837588755 then some (56,[(3,9),(19,1),(174763,1)]) else none) else (if u=3925736815 then some (67,[(3,6),(19,1),(174763,1)]) else none))))))
private def part25 (u : ℕ) : Hint := (if u<5226516295 then (if u<4338870305 then (if u<4246847605 then (if u<4240381145 then (if u=4007588585 then some (78,[(3,5),(174763,1)]) else none) else (if u=4240381145 then some (61,[(3,5),(31,1),(174763,1)]) else none)) else (if u<4289069785 then (if u=4246847605 then some (71,[(3,7),(174763,1)]) else none) else (if u<4290921635 then (if u=4289069785 then some (53,[(3,7),(174763,1)]) else none) else (if u=4290921635 then some (47,[(3,7),(19,1),(174763,1)]) else none)))) else (if u<4657467815 then (if u<4366477115 then (if u=4338870305 then some (43,[(3,7),(174763,1)]) else none) else (if u=4366477115 then some (91,[(3,5),(174763,1)]) else none)) else (if u<4838698865 then (if u=4657467815 then some (67,[(3,5),(174763,1)]) else none) else (if u<4986746765 then (if u=4838698865 then some (75,[(3,9),(19,1),(174763,1)]) else none) else (if u=4986746765 then some (47,[(3,7),(174763,1)]) else none))))) else (if u<5740599865 then (if u<5377890245 then (if u<5311290985 then (if u=5226516295 then some (67,[(3,8),(31,1),(174763,1)]) else none) else (if u=5311290985 then some (43,[(3,5),(19,1),(174763,1)]) else none)) else (if u<5569068505 then (if u=5377890245 then some (43,[(3,5),(11,1),(174763,1)]) else none) else (if u<5623352735 then (if u=5569068505 then some (62,[(3,6),(19,1),(31,1),(174763,1)]) else none) else (if u=5623352735 then some (69,[(3,9),(174763,1)]) else none)))) else (if u<6116845735 then (if u<6083322245 then (if u=5740599865 then some (67,[(3,8),(174763,1)]) else none) else (if u=6083322245 then some (71,[(3,10),(174763,1)]) else none)) else (if u<6254683435 then (if u=6116845735 then some (67,[(3,6),(19,1),(174763,1)]) else none) else (if u<6362401045 then (if u=6254683435 then some (73,[(3,8),(37,1),(174763,1)]) else none) else (if u=6362401045 then some (47,[(3,6),(19,1),(174763,1)]) else none))))))
private def part26 (u : ℕ) : Hint := (if u<9965394075 then (if u<8111801005 then (if u<7174622455 then (if u<6472160695 then (if u=6395700675 then some (112,[(11,1),(174763,1)]) else none) else (if u=6472160695 then some (61,[(3,6),(31,1),(174763,1)]) else none)) else (if u<7977314345 then (if u=7174622455 then some (54,[(3,8),(19,1),(174763,1)]) else none) else (if u<8018695685 then (if u=7977314345 then some (64,[(3,9),(31,1),(174763,1)]) else none) else (if u=8018695685 then some (53,[(3,6),(174763,1)]) else none)))) else (if u<9072970725 then (if u<8761968215 then (if u=8111801005 then some (44,[(3,6),(174763,1)]) else none) else (if u=8761968215 then some (67,[(3,9),(174763,1)]) else none)) else (if u<9285070795 then (if u=9072970725 then some (120,[(174763,1)]) else none) else (if u<9844249415 then (if u=9285070795 then some (71,[(3,11),(174763,1)]) else none) else (if u=9844249415 then some (59,[(3,9),(19,1),(174763,1)]) else none))))) else (if u<13822965975 then (if u<10857817425 then (if u<10544263275 then (if u=9965394075 then some (67,[(17,1),(174763,1)]) else none) else (if u=10544263275 then some (70,[(11,1),(174763,1)]) else none)) else (if u<12381169955 then (if u=10857817425 then some (111,[(174763,1)]) else none) else (if u<12585088425 then (if u=12381169955 then some (43,[(3,7),(19,1),(174763,1)]) else none) else (if u=12585088425 then some (121,[(11,1),(31,1),(174763,1)]) else none)))) else (if u<15064773295 then (if u<15060843525 then (if u=13822965975 then some (94,[(11,1),(17,1),(174763,1)]) else none) else (if u=15060843525 then some (121,[(11,1),(174763,1)]) else none)) else (if u<16298721075 then (if u=15064773295 then some (43,[(3,6),(7,2),(174763,1)]) else none) else (if u<16429433475 then (if u=16298721075 then some (79,[(11,1),(174763,1)]) else none) else (if u=16429433475 then some (67,[(17,1),(174763,1)]) else none))))))
private def part27 (u : ℕ) : Hint := (if u<59156792695 then (if u<23121441525 then (if u<21365382675 then (if u<19609323825 then (if u=17900726025 then some (73,[(37,1),(174763,1)]) else none) else (if u=19609323825 then some (86,[(17,1),(31,1),(174763,1)]) else none)) else (if u<22488108825 then (if u=21365382675 then some (117,[(31,1),(174763,1)]) else none) else (if u<22789214175 then (if u=22488108825 then some (121,[(11,2),(174763,1)]) else none) else (if u=22789214175 then some (67,[(11,1),(17,1),(31,1),(174763,1)]) else none)))) else (if u<24830039325 then (if u<23466895725 then (if u=23121441525 then some (79,[(31,1),(174763,1)]) else none) else (if u=23466895725 then some (100,[(17,1),(174763,1)]) else none)) else (if u<27669921825 then (if u=24830039325 then some (73,[(11,1),(31,1),(37,1),(174763,1)]) else none) else (if u<38177487075 then (if u=27669921825 then some (79,[(174763,1)]) else none) else (if u=38177487075 then some (117,[(11,1),(174763,1)]) else none))))) else (if u<83920101265 then (if u<65094194165 then (if u<64659750155 then (if u=59156792695 then some (140,[(3,6),(174763,1)]) else none) else (if u=64659750155 then some (55,[(3,7),(174763,1)]) else none)) else (if u<72914186345 then (if u=65094194165 then some (39,[(3,7),(19,1),(174763,1)]) else none) else (if u<79733068415 then (if u=72914186345 then some (150,[(3,9),(174763,1)]) else none) else (if u=79733068415 then some (44,[(3,5),(174763,1)]) else none)))) else (if u<90291946745 then (if u<84738108455 then (if u=83920101265 then some (99,[(3,6),(31,1),(174763,1)]) else none) else (if u=84738108455 then some (84,[(3,9),(174763,1)]) else none)) else (if u<92174537455 then (if u=90291946745 then some (66,[(3,7),(19,1),(174763,1)]) else none) else (if u<97528766335 then (if u=92174537455 then some (88,[(3,6),(174763,1)]) else none) else (if u=97528766335 then some (61,[(3,6),(31,1),(174763,1)]) else none))))))
private def part28 (u : ℕ) : Hint := (if u<121697841265 then (if u<111290073895 then (if u<98691197605 then (if u<98275642465 then (if u=97677494915 then some (71,[(3,8),(174763,1)]) else none) else (if u=98275642465 then some (64,[(3,8),(174763,1)]) else none)) else (if u<100428973645 then (if u=98691197605 then some (47,[(3,8),(19,1),(174763,1)]) else none) else (if u<107121759745 then (if u=100428973645 then some (126,[(3,6),(174763,1)]) else none) else (if u=107121759745 then some (67,[(3,6),(174763,1)]) else none)))) else (if u<114695175595 then (if u<113109701705 then (if u=111290073895 then some (85,[(3,10),(19,1),(174763,1)]) else none) else (if u=113109701705 then some (68,[(3,5),(174763,1)]) else none)) else (if u<120209874785 then (if u=114695175595 then some (47,[(3,8),(174763,1)]) else none) else (if u<120885619855 then (if u=120209874785 then some (67,[(3,9),(31,1),(174763,1)]) else none) else (if u=120885619855 then some (47,[(3,6),(174763,1)]) else none))))) else (if u<138949675865 then (if u<129337112905 then (if u<128088575615 then (if u=121697841265 then some (43,[(3,6),(19,1),(174763,1)]) else none) else (if u=128088575615 then some (61,[(3,7),(19,1),(31,1),(174763,1)]) else none)) else (if u<132033796895 then (if u=129337112905 then some (71,[(3,10),(174763,1)]) else none) else (if u<136317826645 then (if u=132033796895 then some (67,[(3,9),(174763,1)]) else none) else (if u=136317826645 then some (100,[(3,8),(174763,1)]) else none)))) else (if u<140687451905 then (if u<139916411635 then (if u=138949675865 then some (104,[(3,7),(174763,1)]) else none) else (if u=139916411635 then some (71,[(3,11),(174763,1)]) else none)) else (if u<143857719005 then (if u=140687451905 then some (67,[(3,7),(19,1),(174763,1)]) else none) else (if u<148859695985 then (if u=143857719005 then some (73,[(3,9),(37,1),(174763,1)]) else none) else (if u=148859695985 then some (61,[(3,7),(31,1),(174763,1)]) else none))))))
private def part29 (u : ℕ) : Hint := (if u<201525268945 then (if u<183478229935 then (if u<156894102365 then (if u<153286328195 then (if u=149086702765 then some (71,[(3,9),(19,1),(174763,1)]) else none) else (if u=153286328195 then some (75,[(3,7),(19,1),(174763,1)]) else none)) else (if u<172326309155 then (if u=156894102365 then some (80,[(3,5),(31,1),(174763,1)]) else none) else (if u<182614447015 then (if u=172326309155 then some (75,[(3,5),(174763,1)]) else none) else (if u=182614447015 then some (71,[(3,7),(174763,1)]) else none)))) else (if u<186571423115 then (if u<184509630305 then (if u=183478229935 then some (62,[(3,10),(31,1),(174763,1)]) else none) else (if u=184509630305 then some (47,[(3,7),(19,1),(174763,1)]) else none)) else (if u<187758515945 then (if u=186571423115 then some (43,[(3,7),(174763,1)]) else none) else (if u<193381102915 then (if u=187758515945 then some (97,[(3,5),(174763,1)]) else none) else (if u=193381102915 then some (87,[(3,8),(31,1),(174763,1)]) else none))))) else (if u<224740200685 then (if u<212402195005 then (if u<208064051195 then (if u=201525268945 then some (67,[(3,10),(174763,1)]) else none) else (if u=208064051195 then some (72,[(3,9),(19,1),(174763,1)]) else none)) else (if u<213556628285 then (if u=212402195005 then some (82,[(3,8),(174763,1)]) else none) else (if u<219572307955 then (if u=213556628285 then some (71,[(3,12),(174763,1)]) else none) else (if u=219572307955 then some (73,[(3,10),(37,1),(174763,1)]) else none)))) else (if u<231423287095 then (if u<225082923065 then (if u=224740200685 then some (61,[(3,8),(31,1),(174763,1)]) else none) else (if u=225082923065 then some (71,[(3,10),(174763,1)]) else none)) else (if u<239469945715 then (if u=231423287095 then some (100,[(3,8),(174763,1)]) else none) else (if u<244462903685 then (if u=239469945715 then some (61,[(3,6),(19,1),(31,1),(174763,1)]) else none) else (if u=244462903685 then some (67,[(3,5),(31,1),(174763,1)]) else none))))))
private def part30 (u : ℕ) : Hint := (if u<343024516835 then (if u<268951387705 then (if u<261582856535 then (if u<259057703905 then (if u=246845794195 then some (67,[(3,8),(174763,1)]) else none) else (if u=259057703905 then some (71,[(3,7),(31,1),(174763,1)]) else none)) else (if u<263024366605 then (if u=261582856535 then some (71,[(3,10),(174763,1)]) else none) else (if u<266355104015 then (if u=263024366605 then some (67,[(3,6),(19,1),(174763,1)]) else none) else (if u=266355104015 then some (84,[(3,5),(31,1),(174763,1)]) else none)))) else (if u<292553966705 then (if u<284538789535 then (if u=268951387705 then some (73,[(3,8),(37,1),(174763,1)]) else none) else (if u=284538789535 then some (71,[(3,7),(174763,1)]) else none)) else (if u<295160630765 then (if u=292553966705 then some (80,[(3,5),(174763,1)]) else none) else (if u<324192823955 then (if u=295160630765 then some (65,[(3,9),(19,1),(31,1),(174763,1)]) else none) else (if u=324192823955 then some (67,[(3,9),(19,1),(174763,1)]) else none))))) else (if u<390137741175 then (if u<350176591765 then (if u<343547619415 then (if u=343024516835 then some (61,[(3,9),(31,1),(174763,1)]) else none) else (if u=343547619415 then some (71,[(3,11),(19,1),(174763,1)]) else none)) else (if u<353225017145 then (if u=350176591765 then some (67,[(3,8),(31,1),(174763,1)]) else none) else (if u<376764633245 then (if u=353225017145 then some (76,[(3,9),(19,1),(174763,1)]) else none) else (if u=376764633245 then some (67,[(3,9),(174763,1)]) else none)))) else (if u<466886149275 then (if u<428511945225 then (if u=390137741175 then some (121,[(11,1),(174763,1)]) else none) else (if u=428511945225 then some (88,[(11,1),(17,1),(174763,1)]) else none)) else (if u<607889038575 then (if u=466886149275 then some (121,[(11,1),(174763,1)]) else none) else (if u<662326862925 then (if u=607889038575 then some (69,[(17,1),(174763,1)]) else none) else (if u=662326862925 then some (156,[(174763,1)]) else none))))))
private def part31 (u : ℕ) : Hint := (if u<1431480639225 then (if u<994221985575 then (if u<843200924475 then (if u<706465639425 then (if u=697131373575 then some (116,[(11,2),(174763,1)]) else none) else (if u=706465639425 then some (67,[(11,1),(17,1),(174763,1)]) else none)) else (if u<918711455025 then (if u=843200924475 then some (71,[(11,1),(17,1),(31,1),(174763,1)]) else none) else (if u<988953809025 then (if u=918711455025 then some (121,[(11,1),(31,1),(174763,1)]) else none) else (if u=988953809025 then some (121,[(11,1),(174763,1)]) else none)))) else (if u<1183502099325 then (if u<1009076516175 then (if u=994221985575 then some (79,[(11,1),(31,1),(174763,1)]) else none) else (if u=1009076516175 then some (113,[(11,1),(17,1),(174763,1)]) else none)) else (if u<1189806638475 then (if u=1183502099325 then some (110,[(11,1),(174763,1)]) else none) else (if u<1371774638325 then (if u=1189806638475 then some (79,[(11,1),(174763,1)]) else none) else (if u=1371774638325 then some (121,[(11,2),(31,1),(174763,1)]) else none))))) else (if u<2328826711575 then (if u<1641631944225 then (if u<1522795699425 then (if u=1431480639225 then some (93,[(17,1),(31,1),(174763,1)]) else none) else (if u=1522795699425 then some (122,[(31,1),(174763,1)]) else none)) else (if u<1687865231325 then (if u=1641631944225 then some (121,[(11,2),(174763,1)]) else none) else (if u<1822362066525 then (if u=1687865231325 then some (79,[(31,1),(174763,1)]) else none) else (if u=1822362066525 then some (121,[(61,1),(174763,1)]) else none)))) else (if u<3963505110565 then (if u<2721061167825 then (if u=2328826711575 then some (121,[(11,1),(31,1),(174763,1)]) else none) else (if u=2721061167825 then some (121,[(61,1),(174763,1)]) else none)) else (if u<4200132281345 then (if u=3963505110565 then some (1450,[(3,6),(174763,1)]) else none) else (if u<4243721497015 then (if u=4200132281345 then some (657,[(3,8),(174763,1)]) else none) else (if u=4243721497015 then some (82,[(3,8),(19,1),(174763,1)]) else none))))))
private def part32 (u : ℕ) : Hint := (if u<5958327189815 then (if u<5176907230495 then (if u<4785473177485 then (if u<4447765367045 then (if u=4318445866735 then some (729,[(3,6),(174763,1)]) else none) else (if u=4447765367045 then some (408,[(3,9),(31,1),(174763,1)]) else none)) else (if u<4885250485115 then (if u=4785473177485 then some (87,[(3,10),(19,1),(174763,1)]) else none) else (if u<5169024615755 then (if u=4885250485115 then some (202,[(3,9),(174763,1)]) else none) else (if u=5169024615755 then some (137,[(3,9),(31,1),(174763,1)]) else none)))) else (if u<5507808751445 then (if u<5322735603185 then (if u=5176907230495 then some (170,[(3,11),(174763,1)]) else none) else (if u=5322735603185 then some (324,[(3,9),(174763,1)]) else none)) else (if u<5622646784755 then (if u=5507808751445 then some (61,[(3,7),(19,1),(31,1),(174763,1)]) else none) else (if u<5677453266485 then (if u=5622646784755 then some (133,[(3,6),(31,1),(174763,1)]) else none) else (if u=5677453266485 then some (113,[(3,9),(174763,1)]) else none))))) else (if u<6126167392345 then (if u<5994814190365 then (if u<5974836062195 then (if u=5958327189815 then some (119,[(3,8),(31,1),(174763,1)]) else none) else (if u=5974836062195 then some (192,[(3,7),(174763,1)]) else none)) else (if u<6016405700305 then (if u=5994814190365 then some (69,[(3,8),(174763,1)]) else none) else (if u<6093149647585 then (if u=6016405700305 then some (103,[(3,11),(174763,1)]) else none) else (if u=6093149647585 then some (169,[(3,6),(174763,1)]) else none)))) else (if u<6329776818365 then (if u<6185881917215 then (if u=6126167392345 then some (160,[(3,6),(31,1),(174763,1)]) else none) else (if u=6185881917215 then some (99,[(3,9),(37,1),(174763,1)]) else none)) else (if u<6544392159305 then (if u=6329776818365 then some (159,[(3,9),(174763,1)]) else none) else (if u<6728741234215 then (if u=6544392159305 then some (101,[(3,8),(174763,1)]) else none) else (if u=6728741234215 then some (114,[(3,6),(174763,1)]) else none))))))
private def part33 (u : ℕ) : Hint := (if u<8124175394335 then (if u<7801817938915 then (if u<7456434950965 then (if u<7364332820845 then (if u=6788694507595 then some (61,[(3,10),(19,1),(31,1),(174763,1)]) else none) else (if u=7364332820845 then some (200,[(3,10),(174763,1)]) else none)) else (if u<7510161193535 then (if u=7456434950965 then some (67,[(3,10),(19,1),(174763,1)]) else none) else (if u<7578350014235 then (if u=7510161193535 then some (103,[(3,9),(174763,1)]) else none) else (if u=7578350014235 then some (67,[(3,5),(174763,1)]) else none)))) else (if u<7901595246545 then (if u<7889563887205 then (if u=7801817938915 then some (107,[(3,12),(174763,1)]) else none) else (if u=7889563887205 then some (61,[(3,10),(31,1),(174763,1)]) else none)) else (if u<8054061610595 then (if u=7901595246545 then some (71,[(3,12),(19,1),(174763,1)]) else none) else (if u<8104480599215 then (if u=8054061610595 then some (67,[(3,9),(31,1),(174763,1)]) else none) else (if u=8104480599215 then some (137,[(3,7),(174763,1)]) else none))))) else (if u<9551758411195 then (if u<8665586564635 then (if u<8315387425345 then (if u=8124175394335 then some (95,[(3,10),(19,1),(174763,1)]) else none) else (if u=8315387425345 then some (90,[(3,8),(31,1),(174763,1)]) else none)) else (if u<9133294385215 then (if u=8665586564635 then some (67,[(3,10),(174763,1)]) else none) else (if u<9182935016255 then (if u=9133294385215 then some (80,[(3,8),(174763,1)]) else none) else (if u=9182935016255 then some (71,[(3,12),(174763,1)]) else none)))) else (if u<9951201345085 then (if u<9678565691795 then (if u=9551758411195 then some (131,[(3,10),(174763,1)]) else none) else (if u=9678565691795 then some (71,[(3,10),(174763,1)]) else none)) else (if u<9989243529265 then (if u=9951201345085 then some (115,[(3,8),(174763,1)]) else none) else (if u<10143326338145 then (if u=9989243529265 then some (158,[(3,10),(174763,1)]) else none) else (if u=10143326338145 then some (136,[(3,7),(174763,1)]) else none))))))
private def part34 (u : ℕ) : Hint := (if u<14116820512795 then (if u<12579820568315 then (if u<10745900180015 then (if u<10511904858455 then (if u=10344184285435 then some (103,[(3,6),(174763,1)]) else none) else (if u=10511904858455 then some (67,[(3,5),(31,1),(174763,1)]) else none)) else (if u<11139481267915 then (if u=10745900180015 then some (107,[(3,9),(174763,1)]) else none) else (if u<11453269472645 then (if u=11139481267915 then some (71,[(3,7),(31,1),(174763,1)]) else none) else (if u=11453269472645 then some (85,[(3,5),(31,1),(174763,1)]) else none)))) else (if u<12956533895305 then (if u<12691907122895 then (if u=12579820568315 then some (77,[(3,5),(174763,1)]) else none) else (if u=12691907122895 then some (61,[(3,9),(19,1),(31,1),(174763,1)]) else none)) else (if u<13730058306965 then (if u=12956533895305 then some (67,[(3,8),(31,1),(174763,1)]) else none) else (if u<13940291430065 then (if u=13730058306965 then some (71,[(3,10),(31,1),(174763,1)]) else none) else (if u=13940291430065 then some (67,[(3,9),(19,1),(174763,1)]) else none))))) else (if u<42525013788075 then (if u<14772547634845 then (if u<14311816614095 then (if u=14116820512795 then some (94,[(3,8),(31,1),(174763,1)]) else none) else (if u=14311816614095 then some (103,[(3,7),(174763,1)]) else none)) else (if u<15080555845355 then (if u=14772547634845 then some (71,[(3,11),(19,1),(174763,1)]) else none) else (if u<15505360235365 then (if u=15080555845355 then some (71,[(3,10),(174763,1)]) else none) else (if u=15505360235365 then some (87,[(3,8),(174763,1)]) else none)))) else (if u<50890590270975 then (if u<47206666682175 then (if u=42525013788075 then some (1957,[(11,2),(174763,1)]) else none) else (if u=47206666682175 then some (710,[(174763,1)]) else none)) else (if u<56493224062275 then (if u=50890590270975 then some (314,[(11,2),(174763,1)]) else none) else (if u<72193628058825 then (if u=56493224062275 then some (244,[(61,1),(174763,1)]) else none) else (if u=72193628058825 then some (121,[(11,1),(174763,1)]) else none))))))
private def part35 (u : ℕ) : Hint := (if u<339768595601435 then (if u<113086970498775 then (if u<100139548597725 then (if u<80141550413925 then (if u=72578204946975 then some (79,[(11,1),(31,1),(174763,1)]) else none) else (if u=80141550413925 then some (184,[(174763,1)]) else none)) else (if u<109989340263075 then (if u=100139548597725 then some (121,[(11,2),(31,1),(174763,1)]) else none) else (if u<111164086058025 then (if u=109989340263075 then some (118,[(11,2),(17,1),(174763,1)]) else none) else (if u=111164086058025 then some (160,[(31,1),(174763,1)]) else none)))) else (if u<165984731237325 then (if u<119663410892025 then (if u=113086970498775 then some (79,[(17,1),(31,1),(174763,1)]) else none) else (if u=119663410892025 then some (130,[(174763,1)]) else none)) else (if u<198637465251225 then (if u=165984731237325 then some (129,[(31,1),(174763,1)]) else none) else (if u<281788032100575 then (if u=198637465251225 then some (121,[(61,1),(174763,1)]) else none) else (if u=281788032100575 then some (121,[(31,1),(174763,1)]) else none))))) else (if u<648463901350265 then (if u<557130957498115 then (if u<349339541956405 then (if u=339768595601435 then some (4601,[(3,12),(19,1),(174763,1)]) else none) else (if u=349339541956405 then some (1671,[(3,10),(19,1),(174763,1)]) else none)) else (if u<590392507199495 then (if u=557130957498115 then some (119,[(3,8),(31,1),(174763,1)]) else none) else (if u<607023282050185 then (if u=590392507199495 then some (108,[(3,10),(31,1),(174763,1)]) else none) else (if u=607023282050185 then some (119,[(3,8),(31,1),(174763,1)]) else none)))) else (if u<719975312061005 then (if u<666730490120695 then (if u=648463901350265 then some (93,[(3,10),(174763,1)]) else none) else (if u=666730490120695 then some (92,[(3,8),(174763,1)]) else none)) else (if u<758526280547035 then (if u=719975312061005 then some (1296,[(3,9),(174763,1)]) else none) else (if u<787983611830415 then (if u=758526280547035 then some (3482,[(3,10),(174763,1)]) else none) else (if u=787983611830415 then some (1545,[(3,13),(174763,1)]) else none))))))
private def part36 (u : ℕ) : Hint := (if u<1044762612828935 then (if u<964727599530695 then (if u<867605903319155 then (if u<839284932751265 then (if u=802527928397195 then some (976,[(3,7),(31,1),(174763,1)]) else none) else (if u=839284932751265 then some (961,[(3,7),(31,1),(174763,1)]) else none)) else (if u<920833259351005 then (if u=867605903319155 then some (12594,[(3,9),(41,1),(174763,1)]) else none) else (if u<961808280598165 then (if u=920833259351005 then some (2313,[(3,10),(29,1),(174763,1)]) else none) else (if u=961808280598165 then some (437,[(3,6),(31,1),(79,1),(174763,1)]) else none)))) else (if u<1008913596455765 then (if u<1005071335853585 then (if u=964727599530695 then some (425,[(3,11),(174763,1)]) else none) else (if u=1005071335853585 then some (125,[(3,9),(174763,1)]) else none)) else (if u<1024973738543755 then (if u=1008913596455765 then some (374,[(3,11),(174763,1)]) else none) else (if u<1027287971414705 then (if u=1024973738543755 then some (103,[(3,8),(174763,1)]) else none) else (if u=1027287971414705 then some (971,[(3,9),(97,1),(174763,1)]) else none))))) else (if u<1156200252872665 then (if u<1064778543924095 then (if u<1048578913827445 then (if u=1044762612828935 then some (184,[(3,7),(174763,1)]) else none) else (if u=1048578913827445 then some (891,[(3,11),(174763,1)]) else none)) else (if u<1085335918181515 then (if u=1064778543924095 then some (107,[(3,11),(174763,1)]) else none) else (if u<1123097212272035 then (if u=1085335918181515 then some (172,[(3,10),(174763,1)]) else none) else (if u=1123097212272035 then some (679,[(3,9),(174763,1)]) else none)))) else (if u<1240197395542105 then (if u<1200386249797735 then (if u=1156200252872665 then some (276,[(3,10),(79,1),(174763,1)]) else none) else (if u=1200386249797735 then some (259,[(3,10),(41,1),(174763,1)]) else none)) else (if u<1258717598873735 then (if u=1240197395542105 then some (525,[(3,11),(174763,1)]) else none) else (if u<1274029578006185 then (if u=1258717598873735 then some (74566,[(3,9),(31,1),(71,1),(174763,1)]) else none) else (if u=1274029578006185 then some (237,[(3,11),(29,1),(174763,1)]) else none))))))
private def part37 (u : ℕ) : Hint := (if u<1495688704494985 then (if u<1409941621353265 then (if u<1383255029150995 then (if u<1367943050018545 then (if u=1328775750296995 then some (133,[(3,8),(174763,1)]) else none) else (if u=1367943050018545 then some (431,[(3,10),(43,1),(174763,1)]) else none)) else (if u<1392150559885085 then (if u=1383255029150995 then some (3024,[(3,10),(31,1),(174763,1)]) else none) else (if u<1399879463637655 then (if u=1392150559885085 then some (2847,[(3,9),(31,1),(157,1),(174763,1)]) else none) else (if u=1399879463637655 then some (415,[(3,10),(174763,1)]) else none)))) else (if u<1450773565706465 then (if u<1421316234423085 then (if u=1409941621353265 then some (2555,[(3,10),(31,1),(174763,1)]) else none) else (if u=1421316234423085 then some (207,[(3,10),(97,1),(174763,1)]) else none)) else (if u<1472210336491895 then (if u=1450773565706465 then some (204,[(3,12),(174763,1)]) else none) else (if u<1474397762082245 then (if u=1472210336491895 then some (1906,[(3,9),(31,1),(83,1),(174763,1)]) else none) else (if u=1474397762082245 then some (384,[(3,9),(139,1),(174763,1)]) else none))))) else (if u<1655370772590535 then (if u<1543374582364615 then (if u<1506334175701355 then (if u=1495688704494985 then some (376,[(3,10),(47,1),(174763,1)]) else none) else (if u=1506334175701355 then some (373,[(3,9),(71,1),(174763,1)]) else none)) else (if u<1568311234094605 then (if u=1543374582364615 then some (1506,[(3,10),(29,1),(31,1),(174763,1)]) else none) else (if u<1570061174566885 then (if u=1568311234094605 then some (160,[(3,10),(79,1),(174763,1)]) else none) else (if u=1570061174566885 then some (1403,[(3,10),(31,1),(59,1),(174763,1)]) else none)))) else (if u<1666016243796905 then (if u<1659016481907785 then (if u=1655370772590535 then some (333,[(3,10),(174763,1)]) else none) else (if u=1659016481907785 then some (1156,[(3,9),(31,1),(174763,1)]) else none)) else (if u<1687307186209645 then (if u=1666016243796905 then some (331,[(3,9),(157,1),(174763,1)]) else none) else (if u<1765762850716865 then (if u=1687307186209645 then some (330,[(3,10),(174763,1)]) else none) else (if u=1765762850716865 then some (974,[(3,9),(31,1),(199,1),(174763,1)]) else none))))))
private def part38 (u : ℕ) : Hint := (if u<2906314068312655 then (if u<2647207316308555 then (if u<2362189889104045 then (if u<2336279213903635 then (if u=1783553912185045 then some (950,[(3,10),(31,1),(67,1),(174763,1)]) else none) else (if u=2336279213903635 then some (19411,[(3,6),(271,1),(174763,1)]) else none)) else (if u<2405374347771395 then (if u=2362189889104045 then some (13935,[(3,6),(137,1),(174763,1)]) else none) else (if u<2431285022971805 then (if u=2405374347771395 then some (9566,[(3,8),(31,1),(174763,1)]) else none) else (if u=2431285022971805 then some (8088,[(3,7),(47,1),(174763,1)]) else none)))) else (if u<2768123800577135 then (if u<2664481099775495 then (if u=2647207316308555 then some (3726,[(3,6),(307,1),(174763,1)]) else none) else (if u=2664481099775495 then some (3585,[(3,7),(103,1),(174763,1)]) else none)) else (if u<2819945150977955 then (if u=2768123800577135 then some (2944,[(3,7),(107,1),(174763,1)]) else none) else (if u<2854492717911835 then (if u=2819945150977955 then some (2715,[(3,7),(109,1),(174763,1)]) else none) else (if u=2854492717911835 then some (2585,[(3,6),(331,1),(174763,1)]) else none))))) else (if u<12116885380324725 then (if u<2984046093913885 then (if u<2923587851779595 then (if u=2906314068312655 then some (2417,[(3,6),(337,1),(174763,1)]) else none) else (if u=2923587851779595 then some (2366,[(3,7),(113,1),(174763,1)]) else none)) else (if u<3027230552581235 then (if u=2984046093913885 then some (2210,[(3,6),(173,1),(174763,1)]) else none) else (if u<8735428995117825 then (if u=3027230552581235 then some (2113,[(3,9),(174763,1)]) else none) else (if u=8735428995117825 then some (602,[(174763,1)]) else none)))) else (if u<13063072717469775 then (if u<12582223414986225 then (if u=12116885380324725 then some (212,[(31,1),(174763,1)]) else none) else (if u=12582223414986225 then some (223,[(79,1),(174763,1)]) else none)) else (if u<17452761511109925 then (if u=13063072717469775 then some (212,[(41,1),(174763,1)]) else none) else (if u<33469526677662075 then (if u=17452761511109925 then some (157,[(31,1),(79,1),(174763,1)]) else none) else (if u=33469526677662075 then some (344670,[(71,1),(174763,1)]) else none))))))
private def part39 (u : ℕ) : Hint := (if u<719267187367834105 then (if u<648623237868520915 then (if u<107542632936333595 then (if u<103522347592919255 then (if u=64951491179369795 then some (4929,[(3,11),(31,1),(174763,1)]) else none) else (if u=103522347592919255 then some (158,[(3,9),(174763,1)]) else none)) else (if u<635338694092707605 then (if u=107542632936333595 then some (149,[(3,12),(174763,1)]) else none) else (if u<638695833823712665 then (if u=635338694092707605 then some (29118,[(3,7),(31,1),(379,1),(174763,1)]) else none) else (if u=638695833823712665 then some (24226,[(3,8),(31,1),(127,1),(174763,1)]) else none)))) else (if u<660517242075245555 then (if u<648767253016727845 then (if u=648623237868520915 then some (365254,[(3,11),(131,1),(174763,1)]) else none) else (if u=648767253016727845 then some (16219,[(3,9),(31,1),(43,1),(174763,1)]) else none)) else (if u<689052929788788565 then (if u=660517242075245555 then some (11814,[(3,7),(31,1),(197,1),(174763,1)]) else none) else (if u<705838628443813865 then (if u=689052929788788565 then some (7287,[(3,8),(31,1),(174763,1)]) else none) else (if u=705838628443813865 then some (6018,[(3,7),(31,1),(421,1),(174763,1)]) else none))))) else (if u<794802831315447955 then (if u<741088595619366995 then (if u<736052886022859405 then (if u=719267187367834105 then some (5309,[(3,8),(31,1),(174763,1)]) else none) else (if u=736052886022859405 then some (4652,[(3,7),(31,1),(439,1),(174763,1)]) else none)) else (if u<761231434005397355 then (if u=741088595619366995 then some (4490,[(3,7),(31,1),(174763,1)]) else none) else (if u<789767121718940365 then (if u=761231434005397355 then some (3958,[(3,7),(31,1),(227,1),(174763,1)]) else none) else (if u=789767121718940365 then some (3419,[(3,8),(31,1),(157,1),(174763,1)]) else none)))) else (if u<925895180909633935 then (if u<799838540911955545 then (if u=794802831315447955 then some (3342,[(3,8),(31,1),(79,1),(174763,1)]) else none) else (if u=799838540911955545 then some (3269,[(3,9),(31,1),(53,1),(174763,1)]) else none)) else (if u<1902351004710981825 then (if u=925895180909633935 then some (2193631,[(3,11),(174763,1)]) else none) else (if u<1975052316992930175 then (if u=1902351004710981825 then some (243,[(31,1),(79,1),(174763,1)]) else none) else (if u=1975052316992930175 then some (230,[(31,1),(41,1),(174763,1)]) else none))))))
private def part40 (u : ℕ) : Hint := (if u<2556662815248516975 then (if u=2338558878402671925 then some (193,[(31,1),(97,1),(174763,1)]) else none) else (if u=2556662815248516975 then some (211,[(31,1),(53,1),(174763,1)]) else none))
def hints (u : ℕ) : Hint := (if u<123518395 then (if u<223041 then (if u<11165 then (if u<693 then (if u<95 then part0 u else part1 u) else (if u<1425 then part2 u else (if u<2717 then part3 u else part4 u))) else (if u<22575 then (if u<17017 then part5 u else part6 u) else (if u<33345 then part7 u else (if u<126945 then part8 u else part9 u)))) else (if u<4666585 then (if u<409045 then (if u<316407 then part10 u else part11 u) else (if u<574275 then part12 u else (if u<2637635 then part13 u else part14 u))) else (if u<8299655 then (if u<6241235 then part15 u else part16 u) else (if u<13042315 then part17 u else (if u<76491415 then part18 u else part19 u))))) else (if u<246845794195 then (if u<4007588585 then (if u<266060795 then (if u<171956785 then part20 u else part21 u) else (if u<529981725 then part22 u else (if u<2572034465 then part23 u else part24 u))) else (if u<17900726025 then (if u<6395700675 then part25 u else part26 u) else (if u<97677494915 then part27 u else (if u<149086702765 then part28 u else part29 u)))) else (if u<72578204946975 then (if u<4318445866735 then (if u<697131373575 then part30 u else part31 u) else (if u<6788694507595 then part32 u else (if u<10344184285435 then part33 u else part34 u))) else (if u<1783553912185045 then (if u<802527928397195 then part35 u else (if u<1328775750296995 then part36 u else part37 u)) else (if u<64951491179369795 then part38 u else (if u<2338558878402671925 then part39 u else part40 u))))))
theorem checked : check hints 19=true := by decide +kernel
end OMA.BinaryDemand.Level19

namespace OMA.BinaryDemand
theorem no_nineteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : n.factorization 2 ≠ 19 := by
  intro e
  have pass : check Level19.hints (n.factorization 2)=true := e ▸ Level19.checked
  have known := of_decide_eq_true (actual h pass)
  rcases known with rfl | rfl | rfl | rfl | rfl <;> revert e <;> decide +kernel
end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.no_nineteen
