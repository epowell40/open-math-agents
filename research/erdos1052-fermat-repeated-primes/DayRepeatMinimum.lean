import DayFermatRepeatTable

/-! A common lower bound for a sole repeated odd prime on the selected layers. -/
namespace OMA.FermatPaths

theorem repeat_lower {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (index : t∈({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t)
    (only : Only n z) : 27962027≤z := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at index
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hz := Level21.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level22.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level23.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level25.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level26.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level27.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level28.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level29.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level30.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level31.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level32.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level36.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level37.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level38.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level39.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level40.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level42.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level43.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega
  · have hz := Level48.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hz <;> omega

theorem two_of_small_repeat {n p t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (index : t∈({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t)
    (prime : p.Prime) (odd_prime : 2<p) (small : p<27962027) (repeats : p^2∣n) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  have eq := only p prime odd_prime repeats
  have big := repeat_lower h index level only
  omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.repeat_lower
#print axioms OMA.FermatPaths.two_of_small_repeat
