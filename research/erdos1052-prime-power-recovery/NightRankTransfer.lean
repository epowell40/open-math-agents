import NightEffectiveCount

/-! Transfer a count at bounded prime rank to the repeated-part distribution. -/
namespace OMA.PerfectRecovery.Sparse
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le)
open OMA.PerfectRecovery.FamilyCount (inputs lane_card shape_mem)

/-- The rank-count bound is uniform in the repeated-part cutoff. -/
def RankBound (r B : ℕ) : Prop := ∀ K, ((solutionsThrough K).filter
  fun n => n.primeFactors.card ≤ r).card ≤ B

theorem split_by_rank {j B : ℕ} (rankBound : RankBound (2*j+3) B) (K : ℕ) :
    ((solutionsThrough K).card : ℝ) ≤ (B:ℝ)+3*Real.sqrt K/(2^j:ℕ) := by
  classical
  let low := (solutionsThrough K).filter fun n => n.primeFactors.card≤2*j+3
  let high := solutionsThrough K \ low
  have info {n} (hn : n∈high) := mem_solutionsThrough.mp (mem_sdiff.mp hn).1
  have inj : Set.InjOn powerfulPart ↑high := fun _ hm _ hn eq => powerfulPart_injective (info hm).1 (info hn).1 eq
  have sub : high.image powerfulPart ⊆ inputs K ((2^j)^2) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have low_not : n∉low := (mem_sdiff.mp hn).2
    have large : 2*j+2≤n.factorization 2 := by
      by_contra! bad
      have bound := card_primeFactors_le (info hn).1
      rw [← Nat.factorization_def n Nat.prime_two] at bound
      exact low_not (Finset.mem_filter.mpr ⟨(mem_sdiff.mp hn).1,by omega⟩)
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
  have cnt : (low.card:ℝ)≤(B:ℝ) := by exact_mod_cast rankBound K
  exact bound.trans (add_le_add cnt (lane_card K ((2^j)^2) (2^j) (by positivity) le_rfl))

/-- Tang and Yang's 2016 Theorem 2 supplies the count assumption, which is
    deliberately explicit: the published theorem is not an axiom here. -/
theorem square_scale {j K : ℕ}
    (rankBound : RankBound (2*j+3) (2^((2*j+4)^2)))
    (large : 2^(2*((2*j+4)^2+j)) ≤ K) :
    ((solutionsThrough K).card:ℝ)*(2^j:ℕ) ≤ 4*Real.sqrt K := by
  have cut : ((2^j)*(2^((2*j+4)^2)))^2 ≤ K := by
    rwa [←pow_add,←pow_mul,show (j+(2*j+4)^2)*2=2*((2*j+4)^2+j) by ring]
  have realCut : (((2^j:ℕ):ℝ)*(2^((2*j+4)^2):ℕ))^2 ≤ (K:ℝ) := by exact_mod_cast cut
  have gap := Real.le_sqrt_of_sq_le realCut
  have split := split_by_rank rankBound K
  have pos : 0<((2^j:ℕ):ℝ) := by positivity
  have total := mul_le_mul_of_nonneg_right split pos.le
  rw [add_mul,div_mul_cancel₀ _ pos.ne'] at total
  linarith [mul_comm ((2^j:ℕ):ℝ) ((2^((2*j+4)^2):ℕ):ℝ)]

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.split_by_rank
#print axioms OMA.PerfectRecovery.Sparse.square_scale
