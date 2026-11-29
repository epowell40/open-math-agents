import DayBound19
import DayBound47
import DayBoundNeither
import ExtendedSeven1500

namespace OMA.SevenExponentsDay

theorem two_remaining {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (s : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (e : n.factorization 3 = 7) :
    1500 < padicValNat 2 n ∨ padicValNat 2 n = 1259 ∨ padicValNat 2 n = 1433 := by
  have ne : padicValNat 2 n ≠ 1412 := by
    intro eq
    have cls : padicValNat 2 n % 8 = 4 := by rw [eq]
    have bound : padicValNat 2 n ≤ 63 := by
      by_cases a : 19 ∣ n
      · exact OMA.Bound19Search.explicit_bound n h s e cls a
      by_cases b : 47 ∣ n
      · exact OMA.Bound47Search.explicit_bound n h s e cls a b
      · exact OMA.BoundNeitherSearch.explicit_bound n h s e cls a b
    omega
  rcases OMA.SevenExponents1500.through1500 h s e with high | small
  · exact Or.inl high
  · simp only [OMA.SevenExponents1500.remaining, List.mem_cons, List.not_mem_nil, or_false] at small
    omega

end OMA.SevenExponentsDay
#print axioms OMA.SevenExponentsDay.two_remaining
