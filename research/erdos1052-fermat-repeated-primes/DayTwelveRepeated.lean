import DaySparseSingleton

/-! An arbitrary unitary perfect number at one of these nineteen levels
either has two distinct repeated odd primes or its sole such prime occurs
in the seven explicit level-prime pairs below. -/
namespace OMA.FermatPaths

def possibilities : Finset (ℕ × ℕ) := {(21,4485296422913),(22,64658705994591851009055774868504577),(23,167772161),(26,76861124116481),(28,1766730974551267606529),(29,2405286912458753),(40,326895348124320718380574179329)}

theorem seven_possibilities {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (index : t∈listed)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : (t,z)∈possibilities := by
  have sparse := selected_sparse h index level only
  simp only [listed,Finset.mem_insert,Finset.mem_singleton] at index
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hz := Level21.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    decide
  · have hz := Level22.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    decide
  · have hz := Level23.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · norm_num at sparse
    · decide
  · have hz := Level25.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level26.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · norm_num at sparse
    · decide
  · have hz := Level27.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level28.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    decide
  · have hz := Level29.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    decide
  · have hz := Level30.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level31.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · norm_num at sparse
    · norm_num at sparse
  · have hz := Level32.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · norm_num at sparse
    · norm_num at sparse
  · have hz := Level36.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level37.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    norm_num at sparse
  · have hz := Level38.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level39.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level40.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    decide
  · have hz := Level42.restriction h level only
    exact False.elim (Finset.notMem_empty _ hz)
  · have hz := Level43.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    subst z
    norm_num at sparse
  · have hz := Level48.restriction h level only
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · norm_num at sparse
    · norm_num at sparse

theorem twelve_two_repeated {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (index : t∈({25,27,30,31,32,36,37,38,39,42,43,48} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  have listed_t : t∈listed := (by decide : ({25,27,30,31,32,36,37,38,39,42,43,48} : Finset ℕ)⊆listed) index
  have pair := seven_possibilities h listed_t level only
  simp only [possibilities,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at pair
  simp only [Finset.mem_insert,Finset.mem_singleton] at index
  omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.seven_possibilities
#print axioms OMA.FermatPaths.twelve_two_repeated
