import NightRankBranch

/-! A bounded choice tree for numbers of small prime rank. -/
namespace OMA.PerfectRecovery.Rank
open Finset

def choices (k H A : ℕ) := (range (2*k+1) ∪ A.primeFactors) ×ˢ range (H+1)

def tree (k H : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, B => {B}
  | d+1, A, B => insert B (if A.primeFactors.card ≤ H then
      (choices k H A).biUnion fun (p,e) => tree k H d (A*(p^e+1)) (B*p^e) else ∅)

theorem tree_card (k H d A B : ℕ) : (tree k H d A B).card ≤ (1+(2*k+1+H)*(H+1))^d := by
  induction d generalizing A B with
  | zero => simp [tree]
  | succ d ih =>
    unfold tree
    split_ifs with h
    · have cs : (choices k H A).card ≤ (2*k+1+H)*(H+1) := by
        unfold choices
        rw [card_product,card_range]
        apply Nat.mul_le_mul_right
        have h' := card_union_le (range (2*k+1)) A.primeFactors
        simp only [card_range] at h'
        omega
      let W := 1+(2*k+1+H)*(H+1)
      have inner : ((choices k H A).biUnion (fun pe : ℕ × ℕ => tree k H d (A*(pe.1^pe.2+1)) (B*pe.1^pe.2))).card ≤ (choices k H A).card*W^d := by
        apply card_biUnion_le.trans
        simpa using (sum_le_sum (s:=choices k H A) (g:=fun _ => W^d) (fun pe _ => ih (A*(pe.1^pe.2+1)) (B*pe.1^pe.2)))
      have hpow : 1≤W^d := Nat.one_le_pow _ _ (by dsimp [W]; omega)
      have hi := card_insert_le B ((choices k H A).biUnion (fun pe : ℕ × ℕ => tree k H d (A*(pe.1^pe.2+1)) (B*pe.1^pe.2)))
      have mul := Nat.mul_le_mul_right (W^d) cs
      change _ ≤ W^(d+1)
      rw [pow_succ]
      change _ ≤ W^d*(1+(2*k+1+H)*(H+1))
      nlinarith only [inner,hi,mul,hpow]
    · change ({B} : Finset ℕ).card ≤ _
      rw [card_singleton]
      exact Nat.one_le_pow _ _ (by positivity)

theorem small_rank {A H : ℕ} (ap : 0<A) (cap : A≤2^H) : A.primeFactors.card ≤ H := by
  have product : ∏p∈A.primeFactors,p ∣ A := Nat.prod_primeFactors_dvd _
  have lower : 2^A.primeFactors.card ≤ ∏p∈A.primeFactors,p := by
    simpa using (Finset.prod_le_prod' (s:=A.primeFactors) (f:=fun _ => 2) (g:=id)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (lower.trans ((Nat.le_of_dvd ap product).trans cap))

end OMA.PerfectRecovery.Rank
#print axioms OMA.PerfectRecovery.Rank.tree_card
#print axioms OMA.PerfectRecovery.Rank.small_rank
