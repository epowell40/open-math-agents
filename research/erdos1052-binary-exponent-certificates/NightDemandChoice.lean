import NightDemandWalk
import NightDemandBounds

namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery

theorem real_block {q : ℕ} (qp : IsPrimePow q) : blockScreen q=true := by
  obtain ⟨t,j,tprime,_,rfl⟩ := (isPrimePow_nat_iff _).mp qp
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  by_cases divides : p∣t^j
  · have all : bases.all OMA.ProfileCheck.primeTest=true := by decide +kernel
    have prime := OMA.ProfileCheck.primeTest_sound (List.all_eq_true.mp all p hp)
    have eq := (Nat.prime_dvd_prime_iff_eq prime tprime).mp (prime.dvd_of_dvd_pow divides)
    subst p
    exact Or.inr (by rw [Nat.log_pow tprime.one_lt])
  · exact Or.inl divides

theorem adjusted_bound {s : Finset ℕ} {A B p high r : ℕ} (hint : Hint) (top : p≤high)
    (cop : A.Coprime B) (fit : fits A B s) (form : ∀q∈s,IsPrimePow q)
    (distinct : ∀q∈s,∀t∈s,q≠t→q.Coprime t) (low : ∀q∈s,p≤q) (card : s.card≤r) :
    p≤adjust A B r high hint := by
  cases hint with
  | none => exact top
  | some value =>
    obtain ⟨t,req⟩ := value
    simp only [adjust]
    split
    · rename_i pass
      apply le_min top
      by_contra! bad
      exact cutoff pass cop fit form distinct (fun q h=>bad.trans_le (low q h)) card
    · exact top

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.adjusted_bound
