import NightBinaryExec
import NightDecodeStep

/-! Bounds on the smallest remaining factor in a product of distinct (q+1)/q. -/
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
#print axioms OMA.BinarySearch.telescope
#print axioms OMA.BinarySearch.bounds
