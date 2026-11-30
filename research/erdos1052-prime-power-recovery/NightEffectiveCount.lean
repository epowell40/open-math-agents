import NightEffectiveSize

/-! Explicit cutoff and a logarithmic improvement on the square-root count. -/
namespace OMA.PerfectRecovery.Sparse
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le)
open OMA.PerfectRecovery.FamilyCount (inputs lane_card shape_mem)

def exceptionBound (j : ℕ) := (2*(2*j+3))^(2^(2*j+3))

theorem effective_split (j K : ℕ) : ((solutionsThrough K).card : ℝ) ≤ (exceptionBound j:ℝ)+3*Real.sqrt K/(2^j:ℕ) := by
  classical
  let low := Icc 1 (exceptionBound j)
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
      have size := size_from_factor_count (info hn).1 (by omega : 0<2*j+3) (by omega : n.primeFactors.card≤2*j+3)
      exact low_not (Finset.mem_Icc.mpr ⟨(info hn).1.2,size⟩)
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
  have cnt : (low.card:ℝ)=(exceptionBound j:ℝ) := by simp [low,Nat.card_Icc]
  rw [cnt] at bound
  exact bound.trans (add_le_add_right (lane_card K ((2^j)^2) (2^j) (by positivity) le_rfl) _)


theorem after_cutoff {j K : ℕ} (large : ((2^j)*exceptionBound j)^2 ≤ K) :
    ((solutionsThrough K).card:ℝ) * ((2^j : ℕ):ℝ) ≤ 4*Real.sqrt K := by
  have realCut : (((2^j : ℕ):ℝ)*(exceptionBound j:ℝ))^2 ≤ (K:ℝ) := by exact_mod_cast large
  have gap := Real.le_sqrt_of_sq_le realCut
  have split := effective_split j K
  have pos : 0<((2^j : ℕ):ℝ) := by positivity
  have total := mul_le_mul_of_nonneg_right split pos.le
  rw [add_mul,div_mul_cancel₀ _ pos.ne'] at total
  linarith [mul_comm ((2^j : ℕ):ℝ) (exceptionBound j:ℝ)]

/-- A simple power-of-two envelope for the explicit cutoff. -/
theorem cutoff_le (j : ℕ) : ((2^j)*exceptionBound j)^2 ≤ 2^(2^(3*j+8)) := by
  have lin : 2*(2*j+3) ≤ 2^(j+3) := by
    induction j with
    | zero => decide
    | succ j ih => rw [show j+1+3=j+3+1 by omega,pow_succ]; omega
  have coeff : j+3 ≤ 2^(j+2) := (Nat.lt_two_pow_self (n:=j+2))
  have je : j ≤ 2^(3*j+5) := (Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ep : (j+3)*2^(2*j+3) ≤ 2^(3*j+5) := by
    calc
      _ ≤ 2^(j+2)*2^(2*j+3) := Nat.mul_le_mul_right _ coeff
      _ = _ := by rw [←pow_add]; congr 1; omega
  have e := Nat.pow_le_pow_left lin (2^(2*j+3))
  rw [←pow_mul] at e
  have eb : exceptionBound j ≤ 2^(2^(3*j+5)) := e.trans (Nat.pow_le_pow_right (by decide) ep)
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^j) eb) 2
  apply h.trans
  rw [←pow_add,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (2^(3*j+5))*8 := by omega
    _ = 2^(3*j+8) := by rw [show 3*j+8=(3*j+5)+3 by omega,pow_add (a:=2) (3*j+5) 3]; rfl

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.effective_split
#print axioms OMA.PerfectRecovery.Sparse.after_cutoff
#print axioms OMA.PerfectRecovery.Sparse.cutoff_le
