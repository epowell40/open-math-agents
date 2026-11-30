import NightDemandChoice
import NightRequiredPowers

/-! When every remaining slot is spoken for, the next factor is a power of a required prime. -/
namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery

theorem full_next {s : Finset ℕ} {rs : Requirements} {n r : ℕ} (legalR : legal s rs)
    (form : ∀q∈s,IsPrimePow q) (distinct : ∀q∈s,∀t∈s,q≠t→q.Coprime t)
    (count : s.card≤r) (full : r≤rs.length) (member : n∈s) :
    ∃ z∈rs, ∃j, n=z.1^j := by
  by_contra! none
  let tail := s.erase n
  have D : n*denominator tail=denominator s := mul_prod_erase s id member
  have legalT : legal tail rs := by
    refine ⟨legalR.1,?_⟩
    intro z hz
    obtain ⟨pr,ep,dv⟩ := legalR.2 z hz
    have no : ¬z.1∣n := by
      obtain ⟨p,j,pp,_,eq⟩ := (isPrimePow_nat_iff _).mp (form n member)
      intro yes
      have eqp := (Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow (eq ▸ yes))
      exact none z hz j (by rw [eqp,eq])
    exact ⟨pr,ep,((pr.coprime_iff_not_dvd.mpr no).pow_left _).dvd_of_dvd_mul_left (D.symm ▸ dv)⟩
  have min := (demand_bound (x:=0) legalT (fun q h => form q (mem_of_mem_erase h))
    (fun q h t f => distinct q (mem_of_mem_erase h) t (mem_of_mem_erase f))
    (fun _ _ => Nat.zero_le _) (Nat.le_refl tail.card)).1
  have sz : tail.card+1=s.card := card_erase_add_one member
  omega

theorem option_mem {s : Finset ℕ} {A B r lo raw q : ℕ} (hint : Hint) (cop : A.Coprime B)
    (fit : fits A B s) (form : ∀t∈s,IsPrimePow t) (distinct : ∀t∈s,∀p∈s,t≠p→t.Coprime p)
    (count : s.card≤r) (member : q∈s) (small : lo≤q) (maxi : q≤adjust A B r raw hint) :
    q∈options A B r lo raw hint := by
  let high := adjust A B r raw hint
  have usual : q∈(List.range (high+1-lo)).map (lo+·) := List.mem_map.mpr
    ⟨q-lo,List.mem_range.mpr (by change q≤high at maxi; omega),by omega⟩
  cases hint with
  | none => exact usual
  | some h =>
    obtain ⟨cut,rs⟩ := h
    simp only [options]
    split
    · rename_i checked
      obtain ⟨valid,cap⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨uniq,vs⟩ := Bool.and_eq_true_iff.mp valid
      have bdiv : B∣denominator s := cop.symm.dvd_of_dvd_mul_left (fit ▸ dvd_mul_right B (numerator s))
      have legalR : legal s rs := by
        refine ⟨of_decide_eq_true uniq,?_⟩
        intro z hz
        obtain ⟨prime,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp vs z hz)
        obtain ⟨ep,dv⟩ := of_decide_eq_true d
        exact ⟨OMA.ProfileCheck.primeTest_sound prime,ep,dv.trans bdiv⟩
      obtain ⟨z,hz,j,power⟩ := full_next legalR form distinct count (of_decide_eq_true cap) member
      apply List.mem_flatMap.mpr
      refine ⟨z,hz,List.mem_filter.mpr ⟨?_,decide_eq_true ⟨small,maxi⟩⟩⟩
      have prime := (legalR.2 z hz).1
      have pos : 0<high := (form q member).pos.trans_le maxi
      have index : j≤Nat.log z.1 high := Nat.le_log_of_pow_le prime.one_lt (power ▸ maxi)
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le index),power.symm⟩
    · exact usual

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.option_mem
