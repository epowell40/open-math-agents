import DayLocatedFiveSizes

/-! Exact arithmetic progressions for the five Fermat-factor trials. A
completed range is a stated numerical hypothesis, independent of who ran it. -/
namespace OMA.FiveTrials
open Finset OMA.SeedBudgets OMA.FermatBudgetScreen

def five : Finset ℕ := {20,24,33,34,35}
def offset (t : ℕ) := if t%2=0 then 1 else 2
def candidate (t i : ℕ) := 2^(t+2)*(3*i+offset t)+1
def positions (t bits : ℕ) := (((2^bits-1)/2^(t+2))-offset t)/3+1
def Covered (t bits : ℕ) := ∀i<positions t bits, (candidate t i).Prime →
  tower (candidate t i) t+1≠candidate t i

theorem represented {t q bits : ℕ} (idx : t∈five) (prime : q.Prime)
    (res : q%3=2) (cap : q≤2^bits) (hit : q∣Nat.fermatNumber t) :
    ∃i<positions t bits,candidate t i=q := by
  have tl : 2≤t := by simp only [five,mem_insert,mem_singleton] at idx; omega
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime hit
  have props : (2^(t+2)%3=1 ∧ offset t=1) ∨ (2^(t+2)%3=2 ∧ offset t=2) :=
    (show ∀v∈five, (2^(v+2)%3=1 ∧ offset v=1) ∨ (2^(v+2)%3=2 ∧ offset v=2) by decide) t idx
  have qmod := res
  rw [form,Nat.add_mod,Nat.mul_mod k] at qmod
  have km : k%3=offset t := by
    rcases props with ⟨base,off⟩|⟨base,off⟩ <;> rw [base] at qmod <;> rw [off] <;> omega
  have decomp : 3*(k/3)+offset t=k := by have := Nat.mod_add_div k 3; omega
  have le : k≤(2^bits-1)/2^(t+2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  refine ⟨k/3,?_,?_⟩
  · unfold positions
    omega
  · unfold candidate
    rw [decomp,Nat.mul_comm,←form]

theorem excludes_factor {t q bits : ℕ} (idx : t∈five) (checked : Covered t bits)
    (prime : q.Prime) (res : q%3=2) (cap : q≤2^bits) : ¬q∣Nat.fermatNumber t := by
  intro hit
  obtain ⟨i,inside,eq⟩ := represented idx prime res cap hit
  have bad := checked i inside (eq ▸ prime)
  rw [eq] at bad
  have top : tower q t<q := by rw [tower_eq]; exact Nat.mod_lt _ prime.pos
  have d : q∣tower q t+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [tower_eq,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hit
  have lower := Nat.le_of_dvd (by omega : 0<tower q t+1) d
  exact bad (by omega)

theorem remaining_two (six : Bound (3^6) (2^69)) {n b20 b24 : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (high : 1048576∣padicValNat 2 n)
    (c20 : Covered 20 b20) (c24 : Covered 24 b24)
    (c33 : Covered 33 69) (c34 : Covered 34 69) (c35 : Covered 35 69) :
    ∃t∈({20,24} : Finset ℕ),padicValNat 2 n%(2*2^t)=2^t ∧
      ∃q : ℕ,q.Prime ∧ q%3=2 ∧ 2^(if t=20 then b20 else b24)<q ∧ q≤2^69 ∧ q∣Nat.fermatNumber t := by
  obtain ⟨t,idx,level,q,pr,res,cap,hit⟩ := located_small_factor six h onlyThree seven high
  have inside : t∈five := idx
  simp only [mem_insert,mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl
  · have gt : 2^b20<q := lt_of_not_ge (fun small => excludes_factor inside c20 pr res small hit)
    exact ⟨20,by decide,level,q,pr,res,by simpa using gt,cap,hit⟩
  · have gt : 2^b24<q := lt_of_not_ge (fun small => excludes_factor inside c24 pr res small hit)
    exact ⟨24,by decide,level,q,pr,res,by simpa using gt,cap,hit⟩
  · exact False.elim (excludes_factor inside c33 pr res cap hit)
  · exact False.elim (excludes_factor inside c34 pr res cap hit)
  · exact False.elim (excludes_factor inside c35 pr res cap hit)

end OMA.FiveTrials
#print axioms OMA.FiveTrials.represented
#print axioms OMA.FiveTrials.excludes_factor
#print axioms OMA.FiveTrials.remaining_two
