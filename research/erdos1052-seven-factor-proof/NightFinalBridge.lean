import NightTreeMeaning
import NightSevenStart

/-! Apply a fully verified root certificate to the project's seven-factor
gap and to the original case of a unitary perfect number. -/
namespace OMA.NightTree
open OMA.ReservedSeven.Search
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

theorem project_result (checked : Closed initial) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro P pr fixed ledger seeded strict
  obtain ⟨q,hq,_,mod3,mod2,_⟩ := seeded
  have eligible : ∃q∈P,isSeed q=true := ⟨q,hq,by simpa only [isSeed,decide_eq_true_eq] using And.intro mod2 mod3⟩
  have bound := finish (sound checked) pr fixed ledger eligible strict
  have before : (2^69+1)*(2188*(∏p∈P,(p+1)))<2^69*(4374*∏p∈P,p) := by
    simpa only [Nat.mul_assoc] using bound
  simpa only [Nat.mul_assoc] using gap_mono strict (by decide : 69≤256) before

theorem no_seven (checked : Closed initial) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : n.factorization 3≠7 := by
  intro seven
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  obtain ⟨P,_,pr,base,E⟩ := OMA.NightSeven.actual h onlyThree seven
  obtain ⟨C,_⟩ := OMA.NightSeven.conditions pr base high E
  exact sound checked C (by decide) core (start C) (by decide)

end OMA.NightTree
#print axioms OMA.NightTree.project_result
#print axioms OMA.NightTree.no_seven
