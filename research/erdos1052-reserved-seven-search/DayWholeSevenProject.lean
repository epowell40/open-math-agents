import DayWholeSevenConditional

/-! Apply the same arithmetic test directly to @nocluetoday's second
prime-set inequality in PR 50413. The calculation premise is explicit. -/
namespace OMA.ReservedSeven
open Search

private theorem gap_mono {a b i j : ℕ} (ab : a<b) (ij : i≤j)
    (before : (2^i+1)*a<2^i*b) : (2^j+1)*a<2^j*b := by
  have rewriteGap (v : ℕ) : (2^v+1)*a<2^v*b ↔ a<2^v*(b-a) := by
    have eq : 2^v*b=2^v*a+2^v*(b-a) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [eq,Nat.add_mul,Nat.one_mul]
    omega
  exact (rewriteGap j).mpr (((rewriteGap i).mp before).trans_le
    (Nat.mul_le_mul_right (b-a) (Nat.pow_le_pow_right (by decide) ij)))

theorem project_second_of_check (factor : ℕ → ℕ) (pick : State → Option Offer)
    (fuel : ℕ) (accepted : smartWalk factor pick (fun _ => false) fuel initial=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  have cert : Certified initial := certified_walk factor pick (fun _ => false)
    (fun _ h => by simp at h) fuel initial accepted
  intro P pr fixed ledger seeded strict
  obtain ⟨q,hq,_,mod3,mod2,_⟩ := seeded
  have eligible : ∃q∈P,isSeed q=true := ⟨q,hq,by simpa only [isSeed,decide_eq_true_eq] using And.intro mod2 mod3⟩
  have bound := finish (sound_certificate cert) pr fixed ledger eligible strict
  have before : (2^69+1)*(2188*(∏p∈P,(p+1)))<2^69*(4374*∏p∈P,p) := by
    simpa only [Nat.mul_assoc] using bound
  simpa only [Nat.mul_assoc] using gap_mono strict (by decide : 69≤256) before

end OMA.ReservedSeven
#print axioms OMA.ReservedSeven.project_second_of_check
