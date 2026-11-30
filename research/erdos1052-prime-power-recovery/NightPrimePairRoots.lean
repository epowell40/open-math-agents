import NightPrimePairExamples

/-! Reduce finiteness to numbers that cannot be divided by a pair of primes. -/
namespace OMA.PrimePairSteps

def noPredecessor (n : ℕ) : Prop := ∀ m, ¬edge m n

private theorem lt_of_edge {m n : ℕ} (e : edge m n) : m<n := by
  obtain ⟨h,_,r,q,hr,hq,rfl⟩ := e
  have size := Nat.mul_le_mul hr.two_le hq.two_le
  calc
    m = 1*m := by simp
    _ < r*q*m := Nat.mul_lt_mul_of_pos_right (by omega) h.2

theorem has_root (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n) :
    ∃ m≤n, Erdos1052.IsUnitaryPerfect m ∧ noPredecessor m ∧ Connected m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases root : noPredecessor n
    · exact ⟨n,le_rfl,perfect,root,Connected.start⟩
    · simp only [noPredecessor,not_forall,not_not] at root
      obtain ⟨a,step⟩ := root
      have lt := lt_of_edge step
      obtain ⟨m,le,ok,base,walk⟩ := ih a lt step.1
      exact ⟨m,le.trans lt.le,ok,base,walk.step (Or.inl step)⟩

theorem finite_iff :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ noPredecessor n}.Finite := by
  constructor
  · exact fun all => all.subset fun _ h => h.1
  · intro roots
    have components := roots.biUnion fun m _ => (at_most_four m).1
    apply components.subset
    intro n perfect
    obtain ⟨m,_,ok,base,walk⟩ := has_root n perfect
    exact Set.mem_biUnion (x:=m) ⟨ok,base⟩ walk

theorem every_new_has_new_root {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (fresh : ¬Known n) :
    ∃ m≤n, Erdos1052.IsUnitaryPerfect m ∧ ¬Known m ∧ noPredecessor m ∧ Connected m n := by
  obtain ⟨m,le,ok,base,walk⟩ := has_root n perfect
  exact ⟨m,le,ok,fun km=>fresh (known_closed km walk),base,walk⟩

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.finite_iff
#print axioms OMA.PrimePairSteps.every_new_has_new_root
