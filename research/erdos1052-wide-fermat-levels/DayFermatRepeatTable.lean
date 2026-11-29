import DayPathsLevel21
import DayPathsLevel22
import DayPathsLevel23
import DayPathsLevel25
import DayPathsLevel26
import DayPathsLevel27
import DayPathsLevel28
import DayPathsLevel29
import DayPathsLevel30
import DayPathsLevel31
import DayPathsLevel32
import DayPathsLevel36
import DayPathsLevel37
import DayPathsLevel38
import DayPathsLevel39
import DayPathsLevel40
import DayPathsLevel42
import DayPathsLevel43
import DayPathsLevel48

/-! Repeated odd prime factors forced by nineteen Fermat layers. -/
namespace OMA.FermatPaths
theorem selected_even_repeat {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (index : t∈({21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : Even (n.factorization z) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at index
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Level21.even_repeat h level only
  · exact Level22.even_repeat h level only
  · exact Level23.even_repeat h level only
  · exact Level25.even_repeat h level only
  · exact Level26.even_repeat h level only
  · exact Level27.even_repeat h level only
  · exact Level28.even_repeat h level only
  · exact Level29.even_repeat h level only
  · exact Level30.even_repeat h level only
  · exact Level31.even_repeat h level only
  · exact Level32.even_repeat h level only
  · exact Level36.even_repeat h level only
  · exact Level37.even_repeat h level only
  · exact Level38.even_repeat h level only
  · exact Level39.even_repeat h level only
  · exact Level40.even_repeat h level only
  · exact Level42.even_repeat h level only
  · exact Level43.even_repeat h level only
  · exact Level48.even_repeat h level only
theorem selected_two_repeats {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (index : t∈({25,27,30,36,38,39,42} : Finset ℕ)) (level : padicValNat 2 n%(2*2^t)=2^t) : ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at index
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Level25.two_repeats h level
  · exact Level27.two_repeats h level
  · exact Level30.two_repeats h level
  · exact Level36.two_repeats h level
  · exact Level38.two_repeats h level
  · exact Level39.two_repeats h level
  · exact Level42.two_repeats h level
end OMA.FermatPaths
#print axioms OMA.FermatPaths.selected_even_repeat
#print axioms OMA.FermatPaths.selected_two_repeats
