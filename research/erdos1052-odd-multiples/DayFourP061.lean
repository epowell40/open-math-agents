import DayFourP060

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state61 : State := ⟨3,[5, 7],1,87118848,60325895⟩
private def stopAt (s : State) := decide (s ∈ [state60])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked60 a P C ha Q fit
theorem checked61 : impossible state61 := walk_sound dayPick stopAt saved 33 state61 (by decide +kernel)
private theorem exhausted : impossible initial := by
  intro a P C ha Q fit
  exact @checked61 a P C ha Q fit
theorem sharp_upper {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^4*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^43+1)*2188*(∏p∈P,(p+1))<2^43*4374*∏p∈P,p :=
  finish (@exhausted) pr base ledger strict
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.sharp_upper
