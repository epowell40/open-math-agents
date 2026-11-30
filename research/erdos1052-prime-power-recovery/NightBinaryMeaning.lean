import NightBinaryBounds

/-! Every admissible set of odd blocks is covered by the integer search. -/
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
#print axioms OMA.BinarySearch.walk_sound
