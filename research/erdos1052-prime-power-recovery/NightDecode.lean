import NightDecodeStep

/-! A terminating decoder for finite products of (p+1)/p over distinct odd primes. -/
namespace OMA.SquarefreeRecovery
open Finset

def decode (limit a b : ℕ) : Option (Finset ℕ) :=
  if a=b then some ∅ else
    let p := largest (b / a.gcd b)
    if h : p < limit ∧ 2 < p ∧ p.Prime then
      (decode p (a*p) (b*(p+1))).map (insert p)
    else none
termination_by limit
decreasing_by exact h.1

theorem decode_sound (limit a b : ℕ) (s : Finset ℕ) (found : decode limit a b = some s) :
    oddPrimes s ∧ (∀q∈s, q<limit) ∧ fits a b s := by
  induction limit using Nat.strong_induction_on generalizing a b s with
  | h limit ih =>
    rw [decode] at found
    split at found
    · rename_i eq
      cases found
      simp [oddPrimes,fits,numerator,denominator,eq]
    · let p := largest (b / a.gcd b)
      change (if _ : p<limit ∧ 2<p ∧ p.Prime then
        (decode p (a*p) (b*(p+1))).map (insert p) else none) = some s at found
      split at found
      · rename_i accepted
        cases next : decode p (a*p) (b*(p+1)) with
        | none => simp [next] at found
        | some tail =>
          simp only [next, Option.map_some, Option.some.injEq] at found
          subst s
          obtain ⟨odd, bound, shape⟩ := ih p accepted.1 _ _ tail next
          have absent : p ∉ tail := fun mem => (Nat.lt_irrefl p) (bound p mem)
          refine ⟨?_,?_,?_⟩
          · intro q hq
            obtain rfl | mem := mem_insert.mp hq
            · exact ⟨accepted.2.2,accepted.2.1⟩
            · exact odd q mem
          · intro q hq
            obtain rfl | mem := mem_insert.mp hq
            · exact accepted.1
            · exact (bound q mem).trans accepted.1
          · apply (remove_factor (a:=a) (b:=b) (s:=insert p tail) (mem_insert_self _ _)).mpr
            simpa [Finset.erase_insert absent] using shape
      · contradiction

theorem decode_complete (limit a b : ℕ) (s : Finset ℕ) (ha : 0<a) (hb : 0<b)
    (odd : oddPrimes s) (bound : ∀q∈s, q<limit) (shape : fits a b s) :
    decode limit a b = some s := by
  induction limit using Nat.strong_induction_on generalizing a b s with
  | h limit ih =>
    rw [decode]
    by_cases eq : a=b
    · have empty := (end_condition ha hb odd shape).mp eq
      simp [eq,empty]
    · rw [if_neg eq]
      have ne := nonempty_iff_ne_empty.mpr (fun empty => eq ((end_condition ha hb odd shape).mpr empty))
      let p := largest (b / a.gcd b)
      have ident : p = s.max' ne := forced ha hb odd shape ne
      have member : p∈s := ident ▸ max'_mem s ne
      have accepted : p<limit ∧ 2<p ∧ p.Prime := ⟨bound p member,(odd p member).2,(odd p member).1⟩
      change (if _ : p<limit ∧ 2<p ∧ p.Prime then
        (decode p (a*p) (b*(p+1))).map (insert p) else none) = some s
      rw [dif_pos accepted]
      have desc (q) (mem : q ∈ s.erase p) : q<p := by
        have le : q≤p := ident ▸ le_max' _ _ (mem_of_mem_erase mem)
        exact lt_of_le_of_ne le (ne_of_mem_erase mem)
      have rest := ih p accepted.1 (a*p) (b*(p+1)) (s.erase p) (Nat.mul_pos ha (odd p member).1.pos)
        (Nat.mul_pos hb (Nat.succ_pos p)) (fun q h => odd q (mem_of_mem_erase h)) desc
        ((remove_factor member).mp shape)
      simp [rest,insert_erase member]

def recover (a b : ℕ) := decode (b+1) a b

theorem recover_iff (a b : ℕ) (s : Finset ℕ) (ha : 0<a) (hb : 0<b) :
    recover a b = some s ↔ oddPrimes s ∧ fits a b s := by
  constructor
  · intro found
    obtain ⟨odd,_,shape⟩ := decode_sound _ _ _ _ found
    exact ⟨odd,shape⟩
  · rintro ⟨odd,shape⟩
    apply decode_complete _ _ _ _ ha hb odd _ shape
    intro q mem
    have ne : s.Nonempty := ⟨q,mem⟩
    obtain ⟨dvd,_⟩ := largest_factor ne odd (Nat.gcd_div_gcd_div_gcd_of_pos_left ha)
      ((normalize ha s).mpr shape)
    have gcdpos := Nat.gcd_pos_of_pos_left b ha
    have dpos := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) gcdpos
    exact Nat.lt_succ_of_le ((le_max' _ q mem).trans ((Nat.le_of_dvd dpos dvd).trans (Nat.div_le_self _ _)))

end OMA.SquarefreeRecovery
#print axioms OMA.SquarefreeRecovery.recover_iff
