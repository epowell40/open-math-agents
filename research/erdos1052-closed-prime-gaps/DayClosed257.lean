import DayLow257Bound

/-! The 257 part of the closed-prime child in the 13-present,
19-absent family. The original branch assumptions force 43 as well. -/
namespace OMA.Low257
open Finset Search

theorem closed257 {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (base : ({5,7,11,13,23,137,547} : Finset ℕ)⊆P) (no19 : 19∉P)
    (mem : 257∈P) (closed : ∀p∈P,¬257∣p+1)
    (ledger : ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p)) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p) := by
  obtain ⟨b,L⟩ := ledger
  have rules := (ledger_facts pr L).1
  have h43 := rules.step 43 (by norm_num) (by decide) 257 mem (by decide)
  apply bound pr _ no19 closed ⟨b,L⟩ strict
  intro p hp
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)

end OMA.Low257
#print axioms OMA.Low257.closed257
