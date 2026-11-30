import NightDemandNodes

namespace OMA.BinaryDemand
open OMA.BinarySearch (charge)

def rowPass (s : State) (fac : ℕ → ℕ) (kids : Keys) (q : ℕ) : Bool :=
  if q%2=1 ∧ charge q≤s.budget ∧ q.Coprime s.used ∧ blockScreen q=true ∧ mixed q (fac q)=false
  then kids.has q else true

def OnInterval (f : ℕ → Bool) (low stop : ℕ) :=
  ∀ q, low ≤ q → q < stop → f q=true

theorem interval_leaf (f : ℕ → Bool) (low stop : ℕ)
    (h : (List.range (stop-low)).all (fun i => f (low+i))=true) : OnInterval f low stop := by
  intro q lo hi
  have t := List.all_eq_true.mp h (q-low) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using t

theorem interval_join {f : ℕ → Bool} {low mid stop : ℕ}
    (l : OnInterval f low mid) (r : OnInterval f mid stop) : OnInterval f low stop := by
  intro q lo hi
  by_cases front : q<mid
  · exact l q lo front
  · exact r q (by omega) hi

private theorem option_bounds {A B r low raw q : ℕ} {hint : Hint}
    (mem : q ∈ options A B r low raw hint) :
    low ≤ q ∧ q ≤ adjust A B r raw hint := by
  let high := adjust A B r raw hint
  have plain (h : q ∈ (List.range (high+1-low)).map (low+·)) : low≤q ∧ q≤high := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  cases hint with
  | none => exact plain mem
  | some pair =>
    obtain ⟨t,rs⟩ := pair
    simp only [options] at mem
    split at mem
    · simp only [powChoices,List.mem_flatMap] at mem
      obtain ⟨_,_,bound⟩ := mem
      exact of_decide_eq_true (List.mem_filter.mp bound).2
    · exact plain mem

theorem checked_interval {scale : ℕ} {s : State} {hint : Hint} {fac : ℕ → ℕ} {kids : Keys}
    {low stop : ℕ} (ab : s.den<s.num)
    (start : low=max (s.last+1) (s.den/(s.num-s.den)))
    (finish : stop=adjust s.num s.den s.budget (s.den*s.budget/(s.num-s.den)) hint + 1)
    (all : OnInterval (rowPass s fac kids) low stop) : checkedStep scale s hint fac kids=true := by
  simp only [checkedStep]
  split
  · rfl
  · rw [if_neg (by omega),if_neg (by omega)]
    apply List.all_eq_true.mpr
    intro q mem
    obtain ⟨lo,hi⟩ := option_bounds mem
    exact all q (start ▸ lo) (by omega)

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.checked_interval
