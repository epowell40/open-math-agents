import DayForce61
import DayForce47
import DaySmallProfile

/-! Two further local exclusions for the six-factor product question of @nocluetoday. -/
namespace OMA.SixUnitLocal
open scoped BigOperators
theorem neither17nor61 {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (base : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (close : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1))
    (n17 : 17∉P) (n61 : 61∉P) : 37∈P ∧ (43∈P ∨ 47∈P) := by
  obtain ⟨y11,y13,alt⟩ := OMA.SixUnitProfile.small_prime_alternatives pr base ledger strict close
  obtain ⟨y19,y31,pair⟩ := alt.resolve_left n17
  have y37 : 37∈P := by
    by_contra n37
    have y43 := pair.resolve_left n37
    have points : OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y43_N17_N37_N61.Search.core⊆P := by
      intro p hp
      simp only [OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y43_N17_N37_N61.Search.core,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact (not_lt_of_ge close) (OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y43_N17_N37_N61.Search.finish (fun C ha Q fit => OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y43_N17_N37_N61.Search.excluded C ha Q fit) pr points n17 n37 n61 ledger strict)
  refine ⟨y37,?_⟩
  by_cases y43 : 43∈P
  · exact Or.inl y43
  · right
    have n43 : 43∉P := y43
    by_contra n47
    have points : OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.core⊆P := by
      intro p hp
      simp only [OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.core,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact (not_lt_of_ge close) (OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.finish (fun C ha Q fit => OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.excluded C ha Q fit) pr points n17 n43 n47 n61 ledger strict)
end OMA.SixUnitLocal
#print axioms OMA.SixUnitLocal.neither17nor61
