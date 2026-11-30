import NightPrimePairComponent
import NightPrimePairContraction

/-! Known neighbors and two necessary conditions for the smallest new example. -/
namespace OMA.PrimePairSteps

theorem six_neighbors : edge 6 60 ∧ edge 6 90 := by
  have six : Erdos1052.IsUnitaryPerfect 6 := by unfold Erdos1052.IsUnitaryPerfect; decide +kernel
  have two : stepRule 6 2 5 := by unfold stepRule; decide +kernel
  have three : stepRule 6 3 5 := by unfold stepRule; decide +kernel
  have five : Nat.Prime 5 := by decide
  exact ⟨⟨six,(pair_iff six Nat.prime_two five).mpr (Or.inl two),2,5,Nat.prime_two,five,rfl⟩,
    ⟨six,(pair_iff six Nat.prime_three five).mpr (Or.inl three),3,5,Nat.prime_three,five,rfl⟩⟩

theorem known_closed {m n : ℕ} (km : Known m) (walk : Connected m n) : Known n := by
  induction walk with
  | start => exact km
  | step _ e ih =>
    rcases e with ⟨h,h',r,q,hr,hq,prod⟩|⟨h,h',r,q,hr,hq,prod⟩
    · obtain ⟨_,b|b⟩ := known_neighbors h h' hr hq prod (Or.inl ih)
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inl (known_neighbors h h' hr hq prod (Or.inr ih)).1

theorem smallest_with_two_threes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (u : ¬Known n)
    (minim : ∀ m<n, Erdos1052.IsUnitaryPerfect m → Known m) (e : n.factorization 3=2) :
    2≤n.factorization 5 :=
  smallest_forces_repeat h u minim Nat.prime_three (by decide) (by decide) (by decide)
    (by omega) (by rw [e]; decide)

theorem smallest_with_four_threes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (u : ¬Known n)
    (minim : ∀ m<n, Erdos1052.IsUnitaryPerfect m → Known m) (e : n.factorization 3=4) :
    2≤n.factorization 41 :=
  smallest_forces_repeat h u minim Nat.prime_three (by decide) (by decide) (by decide)
    (by omega) (by rw [e]; decide)

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.six_neighbors
#print axioms OMA.PrimePairSteps.known_closed
#print axioms OMA.PrimePairSteps.smallest_with_four_threes
