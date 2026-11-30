import NightPowerfulRange

namespace OMA.PerfectRecovery
open Finset

/-- All the solutions with a bounded repeated-prime product, with no bound on the solution itself. -/
def solutionsThrough (K : ℕ) : Finset ℕ :=
  ((range (K+1)).image (fun k => (fromPowerfulPart k).getD 0)).erase 0

theorem mem_solutionsThrough {K n : ℕ} :
    n ∈ solutionsThrough K ↔ Erdos1052.IsUnitaryPerfect n ∧ powerfulPart n ≤ K := by
  constructor
  · intro mem
    obtain ⟨ne,h⟩ := mem_erase.mp mem
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have bound := mem_range.mp hk
    cases result : fromPowerfulPart k with
    | none => simp [result] at ne
    | some value =>
      obtain ⟨perfect,eq⟩ := fromPowerfulPart_iff.mp result
      simp only [result,Option.getD_some]
      exact ⟨perfect,by omega⟩
  · rintro ⟨perfect,cap⟩
    have present := fromPowerfulPart_iff.mpr (And.intro perfect (rfl : powerfulPart n = powerfulPart n))
    exact mem_erase.mpr ⟨perfect.2.ne',mem_image.mpr ⟨powerfulPart n,mem_range.mpr (by omega),
      by simp [present]⟩⟩

theorem finite_iff_repeated_products_bounded :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ K : ℕ, ∀n, Erdos1052.IsUnitaryPerfect n → powerfulPart n≤K := by
  constructor
  · intro small
    let products := small.toFinset.image powerfulPart
    refine ⟨products.sup id,fun n hn => ?_⟩
    exact Finset.le_sup (f:=id) (mem_image.mpr ⟨n,small.mem_toFinset.mpr hn,rfl⟩)
  · rintro ⟨K,cap⟩
    exact (solutionsThrough K).finite_toSet.subset (fun n h => mem_solutionsThrough.mpr ⟨h,cap n h⟩)

def profileRow (K j : ℕ) := (K / (j+1)^3).sqrt
def inputProducts (K : ℕ) :=
  (range K).biUnion (fun j => (range (profileRow K j)).image (fun i => (i+1)^2*(j+1)^3))

private theorem part_mem {n K : ℕ} (cap : powerfulPart n≤K) : powerfulPart n ∈ inputProducts K := by
  obtain ⟨a,b,ap,bp,shape⟩ := square_times_cube n
  rw [shape] at cap ⊢
  have b3 : b≤b^3 := by simpa using Nat.pow_le_pow_right bp (show 1≤3 by decide)
  have bK : b≤K := b3.trans ((Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos ap)).trans cap)
  have al : a≤(K/b^3).sqrt := Nat.le_sqrt.mpr (by rw [←sq]; exact (Nat.le_div_iff_mul_le (Nat.pow_pos bp)).mpr cap)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  exact mem_biUnion.mpr ⟨y,mem_range.mpr (by omega),mem_image.mpr ⟨x,mem_range.mpr al,rfl⟩⟩

theorem profile_count_sum (K : ℕ) :
    (solutionsThrough K).card ≤ ∑ j ∈ range K, profileRow K j := by
  let S := solutionsThrough K
  have inj : Set.InjOn powerfulPart ↑S := fun _ hp _ hq same =>
    powerfulPart_injective (mem_solutionsThrough.mp hp).1 (mem_solutionsThrough.mp hq).1 same
  calc
    _ = (S.image powerfulPart).card := (card_image_of_injOn inj).symm
    _ ≤ (inputProducts K).card := card_le_card (by
      intro k mem
      obtain ⟨n,hn,rfl⟩ := mem_image.mp mem
      exact part_mem (mem_solutionsThrough.mp hn).2)
    _ ≤ _ := (card_biUnion_le).trans (sum_le_sum (fun j _ => (card_image_le).trans_eq (card_range _)))

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.finite_iff_repeated_products_bounded
#print axioms OMA.PerfectRecovery.profile_count_sum
