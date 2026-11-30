import Mathlib

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1



/-! Standalone proof excluding binary exponents fifteen and seventeen in Erdős #1052.

The low-exponent classification through eleven is independently rechecked en route. -/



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

private theorem reduced_coprime {s : Finset ℕ} {last used r A B : ℕ} (v : Admissible s last used r)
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

private theorem charge_dvd {q : ℕ} (odd : Odd q) : 2^(charge q)∣q+1 := by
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

namespace OMA.BinarySearch
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem first_eleven : (List.range 11).all (fun i => check (i+1))=true := by decide +kernel
theorem exponent_thirteen : check 13=true := by decide +kernel
theorem exponent_fifteen : check 15=true := by decide +kernel
theorem exponent_seventeen : check 17=true := by decide +kernel

end OMA.BinarySearch

namespace OMA.BinarySearch

theorem classify_small {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (tested : n.factorization 2≤11 ∨ n.factorization 2=13 ∨ n.factorization 2=15 ∨ n.factorization 2=17) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  let m := n.factorization 2
  have mpos : 0 < m := Nat.prime_two.factorization_pos_of_dvd h.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  have pass : check m=true := by
    rcases tested with small | t | f | s
    · have within : m-1∈List.range 11 := List.mem_range.mpr (by change m≤11 at small; omega)
      have offset : m-1+1=m := by omega
      simpa only [offset] using (List.all_eq_true.mp first_eleven (m-1) within)
    · exact (show m=13 from t) ▸ exponent_thirteen
    · exact (show m=15 from f) ▸ exponent_fifteen
    · exact (show m=17 from s) ▸ exponent_seventeen
  have known := of_decide_eq_true (actual h pass)
  rcases known with a | b | c | d | rfl
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl c))
  · exact Or.inr (Or.inr (Or.inr d))
  · have fifth : Nat.factorization 146361946186458562560000 2=18 := by decide +kernel
    omega

theorem no_fifteen_or_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2≠15 ∧ n.factorization 2≠17 := by
  have no (claim : n.factorization 2=15 ∨ n.factorization 2=17) : False := by
    have tested : n.factorization 2≤11 ∨ n.factorization 2=13 ∨ n.factorization 2=15 ∨ n.factorization 2=17 :=
      Or.inr (Or.inr claim)
    rcases classify_small h tested with rfl | rfl | rfl | rfl <;> revert claim <;> decide +kernel
  exact ⟨fun h15=>no (Or.inl h15),fun h17=>no (Or.inr h17)⟩

end OMA.BinarySearch

#print axioms OMA.BinarySearch.classify_small

#print axioms OMA.BinarySearch.no_fifteen_or_seventeen
