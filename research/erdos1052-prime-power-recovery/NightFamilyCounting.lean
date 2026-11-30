import NightFamilyGeometry
import NightFamilyCoverage

/-! Bound the number of possible examples through any repeated-part limit
using the actual seven-family cover. -/
namespace OMA.PerfectRecovery.FamilyCount
open Finset

private def scales : Finset ℕ :=
  {1048576,6553600,32768000,3114532864,339484082176,281483566710784,18447588511524651008}

private theorem member {n K s : ℕ} (sp : 0<s) (shape : scaledBy (powerfulPart n) s)
    (cap : powerfulPart n≤K) : powerfulPart n∈inputs K s := by
  obtain ⟨a,b,ap,bp,eq⟩ := shape
  rw [eq] at cap ⊢
  have bd : a^2*b^3≤K/s := (Nat.le_div_iff_mul_le sp).mpr (by simpa only [Nat.mul_comm s] using cap)
  exact mem_image.mpr ⟨a^2*b^3,shape_mem ap bp bd,rfl⟩

private theorem finite_cover (K : ℕ) :
    (solutionsThrough K).card≤5+∑s∈scales,(inputs K s).card := by
  let S := solutionsThrough K \ knownFive
  have mem_known {n : ℕ} : n∈knownFive ↔ oneOfFive n := by
    simp only [knownFive,oneOfFive,oneOfFour,mem_insert,mem_singleton]
    tauto
  have info {n : ℕ} (hn : n∈S) := mem_solutionsThrough.mp (mem_sdiff.mp hn).1
  have inj : Set.InjOn powerfulPart ↑S := fun _ hn _ hm eq => powerfulPart_injective (info hn).1 (info hm).1 eq
  have sub : S.image powerfulPart ⊆ scales.biUnion (inputs K) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have incl {s : ℕ} (has : s∈scales) (pos : 0<s) (lane : scaledBy (powerfulPart n) s) :=
      mem_biUnion.mpr ⟨s,has,member pos lane (info hn).2⟩
    have shape := all_families (info hn).1 (fun known => (mem_sdiff.mp hn).2 (mem_known.mpr known))
    rcases shape with lane|lane|lane|lane|lane|lane|lane <;> exact incl (by decide) (by decide) lane
  have bound : S.card ≤ ∑s∈scales,(inputs K s).card :=
    ((card_image_of_injOn inj).symm.le.trans (card_le_card sub)).trans card_biUnion_le
  have cover : solutionsThrough K ⊆ knownFive ∪ S := by
    intro n hn
    by_cases known : n∈knownFive
    · exact mem_union_left _ known
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,known⟩)
  have sum := (card_le_card cover).trans (card_union_le knownFive S)
  have small : knownFive.card=5 := by decide
  omega

private theorem expand_sum (f : ℕ→ℝ) : ∑s∈scales,f s =
    f 1048576 + (f 6553600 + (f 32768000 + (f 3114532864 +
    (f 339484082176 + (f 281483566710784 + f 18447588511524651008))))) := by
  simp [scales]

theorem repeated_part_bound (K : ℕ) :
    ((solutionsThrough K).card : ℝ) ≤ 5 + Real.sqrt K/210 := by
  have sum : ((solutionsThrough K).card : ℝ) ≤ 5 + ∑s∈scales,((inputs K s).card : ℝ) := by
    exact_mod_cast finite_cover K
  rw [expand_sum] at sum
  have b1 := lane_card K 1048576 1024 (by decide) (by decide)
  have b2 := lane_card K 6553600 2560 (by decide) (by decide)
  have b3 := lane_card K 32768000 5600 (by decide) (by decide)
  have b4 := lane_card K 3114532864 55000 (by decide) (by decide)
  have b5 := lane_card K 339484082176 580000 (by decide) (by decide)
  have b6 := lane_card K 281483566710784 16000000 (by decide) (by decide)
  have b7 := lane_card K 18447588511524651008 4000000000 (by decide) (by decide)
  push_cast at b1 b2 b3 b4 b5 b6 b7
  linarith [Real.sqrt_nonneg (K:ℝ)]

theorem whole_number_bound {X : ℕ} {S : Finset ℕ}
    (members : ∀n∈S,Erdos1052.IsUnitaryPerfect n ∧ n≤X) : (S.card : ℝ) ≤ 5+Real.sqrt X/210 := by
  have sub : S⊆solutionsThrough X := fun n h => mem_solutionsThrough.mpr
    ⟨(members n h).1,(powerfulPart_le (members n h).1.2).trans (members n h).2⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (repeated_part_bound X)
end OMA.PerfectRecovery.FamilyCount
#print axioms OMA.PerfectRecovery.FamilyCount.repeated_part_bound
#print axioms OMA.PerfectRecovery.FamilyCount.whole_number_bound
