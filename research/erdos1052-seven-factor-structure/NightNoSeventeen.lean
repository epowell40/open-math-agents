import NightSevenStart
import Night17Piece004

/-! Exclude prime 17 from the remaining exponent-seven family. -/
namespace OMA.NightSeven
open Finset OMA.ReservedSeven.Search
private def withCompanion (p : ℕ) : Finset ℕ := insert 17 (insert p OMA.SupportForcing.nine)
private def state37 : State := ⟨3,[11,13,17,31,37],1,6407040679280640,3195992500485785⟩

theorem no_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (seven : n.factorization 3=7) : ¬17∣n := by
  intro divides
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  obtain ⟨P,exactSet,pr,base,E⟩ := actual h onlyThree seven
  obtain ⟨C,total⟩ := conditions pr base high E
  obtain ⟨nine,_,comp⟩ := OMA.SupportForcing.actual_support h onlyThree seven
  have nineP : OMA.SupportForcing.nine ⊆ P := by
    intro p hp
    have props : ∀r∈OMA.SupportForcing.nine,r.Prime ∧ 3<r := by decide +kernel
    exact (exactSet p (props p hp).1 (props p hp).2).mpr (Nat.dvd_of_mem_primeFactors (nine hp))
  have h17 := (exactSet 17 (by decide) (by decide)).mpr divides
  rcases comp with h37|h43
  · have sub : withCompanion 37 ⊆ P := insert_subset h17 (insert_subset ((exactSet 37 (by decide) (by decide)).mpr h37) nineP)
    have fit : Fits C (withCompanion 37) state37 :=
      fixed_fit C total state37 sub (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact impossible_above C.rules (by decide) fit (by decide)
  · have sub : withCompanion 43 ⊆ P := insert_subset h17 (insert_subset ((exactSet 43 (by decide) (by decide)).mpr h43) nineP)
    let s := OMA.ReservedKernel.Night17Piece004.start
    have fit : Fits C (withCompanion 43) s :=
      fixed_fit C total s sub (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact sound_certificate OMA.ReservedKernel.Night17Piece004.complete C (by decide) _ fit (by decide)

end OMA.NightSeven
#print axioms OMA.NightSeven.no_seventeen
