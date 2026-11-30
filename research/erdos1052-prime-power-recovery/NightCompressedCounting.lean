import NightScaledShape
import NightProfileDensity

/-! Map unknown examples to square-times-cube inputs after removing 4096. -/
namespace OMA.PerfectRecovery
open Finset

def knownFive : Finset ℕ := {6,60,90,87360,146361946186458562560000}

private theorem known_mem {n : ℕ} : n∈knownFive ↔ oneOfFive n := by
  simp only [knownFive,oneOfFive,oneOfFour,mem_insert,mem_singleton]
  tauto

private theorem shape_mem {a b L : ℕ} (ap : 0<a) (bp : 0<b) (bound : a^2*b^3 ≤ L) :
    a^2*b^3 ∈ inputProducts L := by
  have b3 : b≤b^3 := by simpa using Nat.pow_le_pow_right bp (show 1≤3 by decide)
  have bK := b3.trans ((Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos ap)).trans bound)
  have al : a≤(L/b^3).sqrt := Nat.le_sqrt.mpr (by rw [←sq]; exact (Nat.le_div_iff_mul_le (Nat.pow_pos bp)).mpr bound)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  exact mem_biUnion.mpr ⟨y,mem_range.mpr (by omega),mem_image.mpr ⟨x,mem_range.mpr al,rfl⟩⟩

theorem compressed_card_bound (K : ℕ) :
    (solutionsThrough K).card ≤ 5+∑j∈range (K/4096),profileRow (K/4096) j := by
  let S := solutionsThrough K \ knownFive
  let f := fun n => powerfulPart n / 4096
  have member {n : ℕ} (mem : n∈S) := mem_solutionsThrough.mp (mem_sdiff.mp mem).1
  have form {n : ℕ} (mem : n∈S) := compressed_shape (member mem).1 (fun h => (mem_sdiff.mp mem).2 (known_mem.mpr h))
  have canon {n : ℕ} (mem : n∈S) : powerfulPart n=4096*f n := by
    obtain ⟨a,b,_,_,eq⟩ := form mem
    simp [f,eq]
  have inj : Set.InjOn f ↑S := by
    intro n hn m hm same
    exact powerfulPart_injective (member hn).1 (member hm).1 ((canon hn).trans ((congrArg (4096*·) same).trans (canon hm).symm))
  have sub : S.image f ⊆ inputProducts (K/4096) := by
    intro k hk
    obtain ⟨n,mem,rfl⟩ := mem_image.mp hk
    obtain ⟨a,b,ap,bp,eq⟩ := form mem
    have le := (member mem).2
    rw [eq] at le
    have bnd := (Nat.le_div_iff_mul_le (by decide : 0<4096)).mpr (by simpa [Nat.mul_comm] using le : a^2*b^3*4096≤K)
    simpa [f,eq] using shape_mem ap bp bnd
  have cnt : S.card ≤ ∑j∈range (K/4096),profileRow (K/4096) j := calc
    _ = (S.image f).card := (card_image_of_injOn inj).symm
    _ ≤ (inputProducts (K/4096)).card := card_le_card sub
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _))
  have cover : solutionsThrough K ⊆ knownFive ∪ S := by
    intro n hp
    by_cases yes : n∈knownFive
    · exact mem_union_left _ yes
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,yes⟩)
  have small := (card_le_card cover).trans (card_union_le knownFive S)
  have count : knownFive.card=5 := by decide
  omega

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.compressed_card_bound
