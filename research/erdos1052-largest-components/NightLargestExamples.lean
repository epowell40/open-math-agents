import NightLargestComponent
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! The only exceptions to one-step reduction are 6 and its extension 60.
This development uses only the official project's small-exponent classification. -/
namespace OMA.LargestComponent

def knownFive : Finset ℕ := {6,60,90,87360,146361946186458562560000}

theorem covers_all {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n=6 ∨ n=60 ∨ repeatedTop n ∨
      ∃ m<n, Erdos1052.IsUnitaryPerfect m ∧ repeatedTop m ∧ n=extend m := by
  by_cases top : repeatedTop n
  · exact Or.inr (Or.inr (Or.inl top))
  by_cases high : 3 ≤ n.factorization 2
  · obtain ⟨m,less,hm,base,eq,_,_⟩ := comes_from_repeated h high top
    exact Or.inr (Or.inr (Or.inr ⟨m,less,hm,base,eq⟩))
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent h (by omega) with h6|h60|h90
    · exact Or.inl h6
    · exact Or.inr (Or.inl h60)
    · subst n
      exact False.elim (top ⟨3,by decide +kernel,by decide +kernel,by decide +kernel⟩)

private theorem known_odd {n : ℕ} (known : n∈knownFive) (odd : Odd (n.factorization 2)) :
    n.factorization 2=1 := by
  have cases : n.factorization 2=1 ∨ n.factorization 2=2 ∨ n.factorization 2=6 ∨ n.factorization 2=18 := by
    simp only [knownFive,Finset.mem_insert,Finset.mem_singleton] at known
    rcases known with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨t,eq⟩ := odd
  omega

theorem new_or_smaller {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉knownFive) :
    repeatedTop n ∨ ∃m<n, Erdos1052.IsUnitaryPerfect m ∧ m∉knownFive ∧ repeatedTop m ∧ n=extend m := by
  by_cases top : repeatedTop n
  · exact Or.inl top
  have high : 3 ≤ n.factorization 2 := by
    by_contra! small
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent h (by omega) with eq|eq|eq <;>
      exact new (by subst n; decide +kernel)
  obtain ⟨m,less,hm,base,back,exp,odd⟩ := comes_from_repeated h high top
  exact Or.inr ⟨m,less,hm,fun hk => by have := known_odd hk odd; omega,base,back⟩

theorem smallest_new {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉knownFive)
    (least : ∀m<n, Erdos1052.IsUnitaryPerfect m → m∈knownFive) : repeatedTop n := by
  rcases new_or_smaller h new with top|⟨m,less,hm,newM,_⟩
  · exact top
  · exact False.elim (newM (least m less hm))

end OMA.LargestComponent
#print axioms OMA.LargestComponent.covers_all
#print axioms OMA.LargestComponent.new_or_smaller
#print axioms OMA.LargestComponent.smallest_new
