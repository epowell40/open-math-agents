import DayLow17Bound
import DayClosed257
import DayH3Reduction

/-! The 17 and 257 bounds cover the first child of the project reduction. -/
namespace OMA.H3Seven.Profile
open Finset

theorem first_child :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro P facts closed strict
  obtain ⟨pr,base,no19,ledger⟩ := facts
  obtain ⟨s,small,mem,closed⟩ := closed
  simp only [Finset.mem_insert,Finset.mem_singleton] at small
  rcases small with rfl|rfl
  · apply OMA.Low17.bound pr _ no19 closed ledger strict
    intro p hp
    simp only [OMA.Low17.Search.core,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
  · exact OMA.Low257.closed257 pr base no19 mem closed ledger strict

end OMA.H3Seven.Profile
#print axioms OMA.H3Seven.Profile.first_child
