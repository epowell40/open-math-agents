import DayMultiplier21
import DayMultiplier22
import DayMultiplier23
import DayMultiplier26
import DayMultiplier28
import DayMultiplier29
import DayMultiplier40
import DayPower21
import DayPower22
import DayPower23
import DayPower26
import DayPower28
import DayPower29
import DayPower40

/-! Shared consequences of the seven remaining singleton cases. -/
namespace OMA.FermatPaths

theorem nineteen_double_if_three {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (idx : t∈listed) (level : padicValNat 2 n%(2*2^t)=2^t) (three : 3∣padicValNat 2 n) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  have C := selected_case h idx level only
  have choices := seven_possibilities h idx level only
  simp only [possibilities,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at choices
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Multiplier21.omit3 C level three
  · exact Multiplier22.omit3 C level three
  · exact Multiplier23.omit3 C level three
  · exact Multiplier26.omit3 C level three
  · exact Multiplier28.omit3 C level three
  · exact Multiplier29.omit3 C level three
  · exact Multiplier40.omit3 C level three

theorem nineteen_single_multiplicity {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (idx : t∈listed) (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) :
    16∣n.factorization z := by
  have choices := seven_possibilities h idx level only
  simp only [possibilities,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at choices
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : 16∣1024).trans (Power21.multiplicity h level only)
  · exact (by decide : 16∣1024).trans (Power22.multiplicity h level only)
  · exact (by decide : 16∣128).trans (Power23.multiplicity h level only)
  · exact (by decide : 16∣32).trans (Power26.multiplicity h level only)
  · exact (by decide : 16∣256).trans (Power28.multiplicity h level only)
  · exact (by decide : 16∣1024).trans (Power29.multiplicity h level only)
  · exact (by decide : 16∣16).trans (Power40.multiplicity h level only)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.nineteen_double_if_three
#print axioms OMA.FermatPaths.nineteen_single_multiplicity
