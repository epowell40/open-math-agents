import DayWideFermatTable
import DaySparseFermatIdentity

/-! A Fermat number at a positive level has a prime divisor congruent to two
modulo three. Even when the catalogue does not identify this prime, its
successor spends one factor of three in the unitary divisor equation. -/
namespace OMA.FermatPaths.UnknownPrime
open Finset
open scoped BigOperators

theorem fermat_witness {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (tl : 2≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃q∈n.primeFactors,q.Prime ∧ q%3=2 ∧ 2^(t+2)<q ∧ q∣Nat.fermatNumber t := by
  have even : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have mod3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,prime,div,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime div
  have kp : 0<k := by
    by_contra! no
    have eq : k=0 := by omega
    rw [eq,zero_mul,zero_add] at form
    exact prime.ne_one form
  have large := Nat.le_mul_of_pos_left (2^(t+2)) kp
  have floor := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2)
  exact ⟨q,fermat_member h level prime (by omega) div,prime,res,by omega,div⟩

theorem misses {t r : ℕ} (computed : (OMA.FermatBudgetScreen.tower r t+1)%r≠0) :
    ¬r∣Nat.fermatNumber t := by
  intro divisor
  apply computed
  rw [OMA.FermatBudgetScreen.tower_eq,Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd divisor

theorem excludes_small {n z r t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (tl : 2≤t) (level : padicValNat 2 n%(2*2^t)=2^t)
    (cap : z≤2^(t+2)) (nz : 3≠z) (rm : r∈n.primeFactors) (large : 2<r)
    (rz : r≠z) (res : r%3=2) (outside : ¬r∣Nat.fermatNumber t) : False := by
  obtain ⟨q,qm,prime,qr,big,hit⟩ := fermat_witness h tl level
  have gt : 2<q := by have := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2); omega
  have qz : q≠z := by omega
  have ne : r≠q := fun eq => outside (eq ▸ hit)
  have dr : 3∣component n r := by rw [simple_at h only rm large rz]; omega
  have dq : 3∣component n q := by rw [simple_at h only qm gt qz]; omega
  exact nz (only 3 Nat.prime_three (by decide) (collision h rm qm ne Nat.prime_three (by decide) dr dq))

theorem charged {n c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 3)
    (P : Finset ℕ) (members : ∀p∈P,p∈n.primeFactors ∧ 3<p)
    (budget : 3^c∣∏p∈P,(p+1)) : c≤n.factorization 3 := by
  have eq : (∏p∈P,(p+1))=∏p∈P,component n p := by
    apply prod_congr rfl
    intro p pm
    obtain ⟨mem,gt⟩ := members p pm
    exact (simple_at h only mem (by omega) (by omega)).symm
  have sub : P⊆n.primeFactors := fun p pm => (members p pm).1
  have d := budget.trans (eq ▸ Finset.prod_dvd_prod_of_subset _ _ (component n) sub)
  rw [show (∏p∈n.primeFactors,component n p)=2*n from
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at d
  exact (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp
    (((by decide : Nat.Coprime 3 2).pow_left c).dvd_of_dvd_mul_left d)

theorem charged_extra {n c t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 3)
    (tl : 2≤t) (level : padicValNat 2 n%(2*2^t)=2^t)
    (P : Finset ℕ) (members : ∀p∈P,p∈n.primeFactors ∧ 3<p)
    (budget : 3^c∣∏p∈P,(p+1)) (outside : ∀p∈P,¬p∣Nat.fermatNumber t) :
    c+1≤n.factorization 3 := by
  obtain ⟨q,qm,prime,qr,big,hit⟩ := fermat_witness h tl level
  have gt : 3<q := by have := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2); omega
  have fresh : q∉P := fun mem => outside q mem hit
  apply charged h only (insert q P)
  · intro p pm
    rcases mem_insert.mp pm with rfl|mem
    · exact ⟨qm,gt⟩
    · exact members p mem
  · rw [prod_insert fresh,pow_succ,Nat.mul_comm (3^c)]
    exact Nat.mul_dvd_mul (by omega : 3∣q+1) budget

end OMA.FermatPaths.UnknownPrime
#print axioms OMA.FermatPaths.UnknownPrime.fermat_witness
#print axioms OMA.FermatPaths.UnknownPrime.excludes_small
#print axioms OMA.FermatPaths.UnknownPrime.charged
#print axioms OMA.FermatPaths.UnknownPrime.charged_extra
