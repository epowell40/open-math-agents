import DayReservedCore
import DayActualPrimeSet

/-! An accepted run of the single pure arithmetic check excludes every
high binary exponent in the seven-factor family. This argument does not
use the numerical trial ranges for Fermat numbers. -/
namespace OMA.ReservedSeven
open Search

theorem excludes_high_of_certificate (cert : Certified initial) {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (seven : n.factorization 3=7) (high : 1048576∣padicValNat 2 n) : False := by
  let m := padicValNat 2 n
  have big : 255 < m := OMA.SmallSevenExponents.unitary_exponent perfect onlyThree seven
  obtain ⟨P,_,pr,base,E⟩ := OMA.SupportForcing.actual_set perfect onlyThree seven
  have h547 : 547∈P := base (by decide)
  have seed : ∃q∈P,isSeed q=true := OMA.H3Seven.Profile.seed_high pr high E
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ 2 m]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := finish (sound_certificate cert) pr base
    ⟨m+1,OMA.H3Seven.Profile.ledger h547 E⟩ seed below
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full
    (B:=2^69) (Nat.pow_le_pow_right (by decide) (by omega : 69 ≤ m)) (by positivity) full
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

theorem excludes_even_if_check_true (factor : ℕ → ℕ) (pick : State → Option Offer)
    (fuel : ℕ) (accepted : smartWalk factor pick (fun _ => false) fuel initial=true)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (seven : n.factorization 3=7) (even : Even (padicValNat 2 n)) : False := by
  have cert : Certified initial := certified_walk factor pick (fun _ => false)
    (fun _ h => by simp at h) fuel initial accepted
  exact excludes_high_of_certificate cert perfect onlyThree seven
    (OMA.EvenMillion.even_divisibility perfect onlyThree seven even)

end OMA.ReservedSeven
#print axioms OMA.ReservedSeven.excludes_high_of_certificate
#print axioms OMA.ReservedSeven.excludes_even_if_check_true
