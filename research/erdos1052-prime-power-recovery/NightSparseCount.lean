import NightSparseScale

/-! Subbarao–Warren finiteness at bounded prime-factor count and repeated-part
recovery give a square-root counting estimate with an arbitrarily small leading coefficient. -/
namespace OMA.PerfectRecovery.Sparse
open Finset Filter
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors card_primeFactors_le)
open OMA.PerfectRecovery.FamilyCount (inputs lane_card shape_mem)

private theorem small_finite (j : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 < 2*j+2}.Finite := by
  apply ((Set.finite_Iic (2*j+4)).biUnion fun k _ => finite_card_primeFactors k).subset
  intro n hn
  obtain ⟨h,low⟩ := hn
  have bound := card_primeFactors_le h
  rw [←Nat.factorization_def n Nat.prime_two] at bound
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,by simp only [Set.mem_Iic]; omega,h,rfl⟩

/-- The finite exceptional term depends on the chosen binary threshold alone. -/
theorem arbitrary_coefficient (j : ℕ) : ∃ C : ℕ, ∀ K : ℕ,
    ((solutionsThrough K).card : ℝ) ≤ C + 3*Real.sqrt K/(2^j : ℕ) := by
  classical
  let low := (small_finite j).toFinset
  refine ⟨low.card, fun K => ?_⟩
  let high := solutionsThrough K \ low
  have info {n} (hn : n∈high) := mem_solutionsThrough.mp (mem_sdiff.mp hn).1
  have inj : Set.InjOn powerfulPart ↑high := fun _ hm _ hn eq => powerfulPart_injective (info hm).1 (info hn).1 eq
  have sub : high.image powerfulPart ⊆ inputs K ((2^j)^2) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have low_not : n∉low := (mem_sdiff.mp hn).2
    have large : 2*j+2≤n.factorization 2 := by
      by_contra! bad
      exact low_not ((small_finite j).mem_toFinset.mpr ⟨(info hn).1,bad⟩)
    obtain ⟨a,b,ap,bp,eq⟩ := scaled (info hn).1 large
    have cap := (info hn).2
    rw [eq] at cap ⊢
    have pos : 0 < (2^j)^2 := by positivity
    have bound : a^2*b^3≤K/((2^j)^2) := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm ((2^j)^2)] using cap)
    exact mem_image.mpr ⟨a^2*b^3,shape_mem ap bp bound,rfl⟩
  have tail : high.card ≤ (inputs K ((2^j)^2)).card := ((card_image_of_injOn inj).symm.le).trans (card_le_card sub)
  have cover : solutionsThrough K ⊆ low ∪ high := by
    intro n hn
    by_cases hl : n∈low
    · exact mem_union_left _ hl
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hl⟩)
  have split := (card_le_card cover).trans (card_union_le low high)
  have bound : ((solutionsThrough K).card:ℝ) ≤ (low.card:ℝ)+(inputs K ((2^j)^2)).card := by
    exact_mod_cast (show (solutionsThrough K).card ≤ low.card+(inputs K ((2^j)^2)).card by omega)
  exact bound.trans (add_le_add_right (lane_card K ((2^j)^2) (2^j) (by positivity) le_rfl) _)

theorem repeated_product_small (ε : ℝ) (hp : 0<ε) : ∃ B : ℕ, ∀ K≥B,
    ((solutionsThrough K).card:ℝ) ≤ ε*Real.sqrt K := by
  obtain ⟨j,hj⟩ := exists_nat_gt (6/ε)
  have pow : (6:ℝ)/ε < ((2^j : ℕ):ℝ) := hj.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le)
  have cnt := (div_lt_iff₀ hp).mp pow
  obtain ⟨C,all⟩ := arbitrary_coefficient j
  obtain ⟨B,hB⟩ := exists_nat_gt ((2*(C:ℝ)/ε)^2)
  refine ⟨B,fun K hK => ?_⟩
  have large : 2*(C:ℝ)/ε ≤ Real.sqrt K := Real.le_sqrt_of_sq_le (hB.le.trans (by exact_mod_cast hK))
  have cc := (div_le_iff₀ hp).mp large
  have coeff : (3:ℝ)/((2^j : ℕ):ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have tail := mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg K)
  calc
    _ ≤ (C:ℝ)+3*Real.sqrt K/(2^j : ℕ) := all K
    _ = (C:ℝ)+(3/((2^j : ℕ):ℝ))*Real.sqrt K := by ring
    _ ≤ ε*Real.sqrt K := by linarith

/-- Count by the size of the repeated part, even when the whole number is larger. -/
theorem repeated_product_limit : Tendsto (fun K : ℕ => ((solutionsThrough K).card:ℝ)/Real.sqrt K) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := repeated_product_small (ε/2) (by positivity)
  refine ⟨max B 1,fun K hK => ?_⟩
  have kpos : 0<K := by omega
  have sq : 0<Real.sqrt (K:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast kpos)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ sq).mpr (hB K (by omega))).trans_lt (by linarith)

/-- The same asymptotic bound holds when ordering examples by the whole number. -/
theorem whole_number_limit : Tendsto (fun K : ℕ => (((range (K+1)).filter Erdos1052.IsUnitaryPerfect).card:ℝ)/Real.sqrt K) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := repeated_product_small (ε/2) (by positivity)
  refine ⟨max B 1,fun K hK => ?_⟩
  have kpos : 0<K := by omega
  have sq : 0<Real.sqrt (K:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast kpos)
  have sub : ((range (K+1)).filter Erdos1052.IsUnitaryPerfect) ⊆ solutionsThrough K := by
    intro n hn
    obtain ⟨mem,perf⟩ := mem_filter.mp hn
    exact mem_solutionsThrough.mpr ⟨perf,(powerfulPart_le perf.2).trans (by have := mem_range.mp mem; omega)⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt ((div_le_iff₀ sq).mpr ((Nat.cast_le.mpr (card_le_card sub)).trans (hB K (by omega))))
  linarith

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.arbitrary_coefficient
#print axioms OMA.PerfectRecovery.Sparse.repeated_product_limit
#print axioms OMA.PerfectRecovery.Sparse.whole_number_limit
