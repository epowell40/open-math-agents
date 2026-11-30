import NightRankSeries

/-! Convergence over the subtype of all unitary perfect numbers. -/
namespace OMA.PerfectRecovery.Sparse
open Finset

private theorem kernel_pos (n : ℕ) : 0<powerfulPart n :=
  prod_pos fun _ hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

private theorem bucket_sum (F : Finset ℕ) (valid : ∀ n∈F, Erdos1052.IsUnitaryPerfect n) :
    ∑n∈F,weight n ≤ ∑' t,shellSum t := by
  classical
  let b (n : ℕ) := Nat.log 4 (powerfulPart n)
  have maps : ∀ n∈F,b n∈F.image b := fun n hn => mem_image_of_mem _ hn
  have sub (t : ℕ) : F.filter (fun n => b n=t) ⊆ shell t := by
    intro n hn
    obtain ⟨hf,ht⟩ := mem_filter.mp hn
    rw [←ht]
    exact mem_filter.mpr ⟨mem_solutionsThrough.mpr ⟨valid n hf,(Nat.lt_pow_succ_log_self (by decide : 1<4) _).le⟩,
      Nat.pow_log_le_self 4 (kernel_pos n).ne'⟩
  have wp : ∀ n, 0≤weight n := fun n => by unfold weight; positivity
  calc
    _ = ∑t∈F.image b, ∑n∈F with b n=t, weight n := (sum_fiberwise_of_maps_to maps weight).symm
    _ ≤ ∑t∈F.image b,shellSum t := sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (sub t) (fun n _ _ => wp n)
    _ ≤ ∑' t,shellSum t := summable_shells.sum_le_tsum _ (fun t _ => sum_nonneg (fun n _ => wp n))

theorem summable_repeated_weight : Summable (fun n : {m : ℕ // Erdos1052.IsUnitaryPerfect m} =>
    1/Real.sqrt (powerfulPart n.val)) := by
  classical
  change Summable fun n : {m : ℕ // Erdos1052.IsUnitaryPerfect m} => weight n.val
  apply summable_of_sum_le (c:=∑' t,shellSum t) (fun n => by unfold weight; positivity)
  intro F
  have valid (n) (hn:n∈F.image Subtype.val) : Erdos1052.IsUnitaryPerfect n := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp hn
    exact m.property
  have h := bucket_sum _ valid
  rwa [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)] at h

theorem summable_whole_weight : Summable (fun n : {m : ℕ // Erdos1052.IsUnitaryPerfect m} =>
    1/Real.sqrt n.val) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ summable_repeated_weight
  intro n
  have pos : 0<Real.sqrt (powerfulPart n.val) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (kernel_pos _))
  exact one_div_le_one_div_of_le pos (Real.sqrt_le_sqrt (Nat.cast_le.mpr (powerfulPart_le n.property.2)))

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.summable_repeated_weight
#print axioms OMA.PerfectRecovery.Sparse.summable_whole_weight
