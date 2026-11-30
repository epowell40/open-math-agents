import NightLargestFermat
import NightBinaryResult

/-! A new solution with a simple largest component requires a large Fermat
prime and has over six hundred thousand decimal digits. -/

namespace OMA.LargestComponent

theorem new_simple_needs_large_fermat {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (new : n∉knownFive) (simple : ¬repeatedTop n) :
    (∃t, 20≤t ∧ n.factorization 2=2^t ∧ (2^(2^t)+1).Prime) ∧
      10^600000<n := by
  let a := n.factorization 2
  have high : 11<a := by
    by_contra! small
    obtain eq|eq|eq|eq := OMA.BinarySearch.classify_small h (Or.inl small) <;>
      exact new (by subst n; decide +kernel)
  obtain ⟨prime,_⟩ := simple_top h (by change 2≤a; omega) simple
  obtain ⟨t,eq⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : a≠0) prime
  have low : 4≤t := by
    by_contra! bad
    have upper := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤3)
    omega
  have not16 : a≠16 := by
    intro small
    obtain ⟨m,_,hm,_,_,exp,_⟩ := comes_from_repeated h (by change 3≤a; omega) simple
    apply (OMA.BinarySearch.no_fifteen_or_seventeen hm).1
    change m.factorization 2=a-1 at exp
    omega
  have lb := Nat.pow_le_pow_right (by decide : 0<2) low
  apply large_simple_top h _ simple
  change 16<a
  omega

theorem repeated_below_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (new : n∉knownFive) (below : n≤10^600000) : repeatedTop n := by
  by_contra no
  exact (Nat.not_lt_of_ge below) (new_simple_needs_large_fermat h new no).2

end OMA.LargestComponent
#print axioms OMA.LargestComponent.new_simple_needs_large_fermat
#print axioms OMA.LargestComponent.repeated_below_bound
