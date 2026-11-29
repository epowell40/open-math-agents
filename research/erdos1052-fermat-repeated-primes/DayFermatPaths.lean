import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import DayFermatCheck

/-! Divisor paths from a Fermat layer in an arbitrary unitary perfect number.
At each step a repeated prime may interrupt the path. Two distinct components
sharing an odd prime force its square to divide the original number. -/
namespace OMA.FermatPaths
open scoped BigOperators

def component (n p : ℕ) := 1+p^(n.factorization p)

theorem cop_two {p : ℕ} (hp : p.Prime) (gt : 2<p) : p.Coprime 2 :=
  hp.coprime_iff_not_dvd.mpr (fun d => (not_lt_of_ge (Nat.le_of_dvd (by decide) d)) gt)

theorem component_dvd {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mem : p∈n.primeFactors) : component n p∣2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
  exact Finset.dvd_prod_of_mem (component n) mem

theorem two_components {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mp : p∈n.primeFactors) (mq : q∈n.primeFactors) (ne : p≠q) :
    component n p * component n q∣2*n := by
  have sub : ({p,q} : Finset ℕ)⊆n.primeFactors :=
    Finset.insert_subset mp (Finset.singleton_subset_iff.mpr mq)
  have d := Finset.prod_dvd_prod_of_subset _ _ (component n) sub
  rw [Finset.prod_pair ne] at d
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
  exact d

theorem simple_component {n p : ℕ} (hn : n≠0) (mem : p∈n.primeFactors)
    (simple : ¬p^2∣n) : component n p=p+1 := by
  have prime := Nat.prime_of_mem_primeFactors mem
  have lo := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
  have hi : ¬2≤n.factorization p := fun h => simple ((prime.pow_dvd_iff_le_factorization hn).mpr h)
  simp only [component,show n.factorization p=1 by omega,pow_one,Nat.add_comm 1 p]

theorem member {n p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (mem : p∈n.primeFactors)
    (prime : r.Prime) (gt : 2<r) (d : r∣component n p) : r∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨prime,(cop_two prime gt).dvd_of_dvd_mul_left
    (d.trans (component_dvd perfect mem)),perfect.2.ne'⟩

theorem square {n p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (mem : p∈n.primeFactors)
    (prime : r.Prime) (gt : 2<r) (d : r^2∣component n p) : r^2∣n :=
  ((cop_two prime gt).pow_left _).dvd_of_dvd_mul_left (d.trans (component_dvd perfect mem))

theorem collision {n p q r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mp : p∈n.primeFactors) (mq : q∈n.primeFactors) (ne : p≠q)
    (prime : r.Prime) (gt : 2<r) (d1 : r∣component n p) (d2 : r∣component n q) :
    r^2∣n := by
  apply ((cop_two prime gt).pow_left _).dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul d1 d2).trans (two_components perfect mp mq ne)

theorem two_member {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect perfect,perfect.2.ne'⟩

theorem seed {n t r : ℕ} (level : padicValNat 2 n%(2*2^t)=2^t)
    (checked : OMA.FermatBudgetScreen.tower r t+1=r) : r∣component n 2 := by
  have d : r∣2^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod,←OMA.FermatBudgetScreen.tower_eq r t,checked,Nat.mod_self]
  have layer := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) level
  simp only [component,Nat.factorization_def n Nat.prime_two]
  exact (by simpa only [Nat.add_comm 1] using d : r∣1+2^(2^t)).trans layer

end OMA.FermatPaths
#print axioms OMA.FermatPaths.collision
#print axioms OMA.FermatPaths.seed

namespace OMA.FermatPaths

def Only (n z : ℕ) := ∀p : ℕ, p.Prime → 2<p → p^2∣n → p=z
def Preserves (n : ℕ) (S : Finset ℕ) :=
  ∀p∈S, p∈n.primeFactors → 2<p → Odd (n.factorization p)

theorem preserved_shift {n p : ℕ} (odd : Odd (n.factorization p)) :
    p+1∣component n p := by
  simpa only [component,one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow p 1

theorem preserves_of_only {n z : ℕ} {S : Finset ℕ} (hn : n≠0) (only : Only n z)
    (allow : z∉S ∨ Odd (n.factorization z)) : Preserves n S := by
  intro p hp mem gt
  by_cases eq : p=z
  · subst p
    exact allow.resolve_left (not_not_intro hp)
  have prime := Nat.prime_of_mem_primeFactors mem
  have lo := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
  have hi : ¬2≤n.factorization p :=
    fun k => eq (only p prime gt ((prime.pow_dvd_iff_le_factorization hn).mpr k))
  rw [show n.factorization p=1 by omega]
  decide

theorem guard_of_path {n z r : ℕ} {S : Finset ℕ} (hn : n≠0) (only : Only n z)
    (prime : r.Prime) (gt : 2<r) (path : Preserves n S → r^2∣n) : z∈insert r S := by
  by_contra outside
  have ne : z≠r := fun eq => outside (eq ▸ Finset.mem_insert_self r S)
  have rest : z∉S := fun mem => outside (Finset.mem_insert_of_mem mem)
  exact ne (only r prime gt (path (preserves_of_only hn only (Or.inl rest)))).symm

theorem even_of_pair {n z r s : ℕ} {S T : Finset ℕ} (hn : n≠0) (only : Only n z)
    (pr : r.Prime) (gr : 2<r) (ps : s.Prime) (gs : 2<s) (ne : r≠s)
    (first : Preserves n S → r^2∣n) (second : Preserves n T → s^2∣n) :
    Even (n.factorization z) := by
  rcases Nat.even_or_odd (n.factorization z) with even|odd
  · exact even
  · have h1 := only r pr gr (first (preserves_of_only hn only (Or.inr odd)))
    have h2 := only s ps gs (second (preserves_of_only hn only (Or.inr odd)))
    exact False.elim (ne (h1.trans h2.symm))

theorem two_of_no_single {n : ℕ} (none : ∀z,¬Only n z) :
    ∃r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  by_contra absent
  by_cases first : ∃r : ℕ,r.Prime ∧ 2<r ∧ r^2∣n
  · obtain ⟨r,pr,gr,dr⟩ := first
    apply none r
    intro s ps gs ds
    by_contra ne
    exact absent ⟨s,r,ps,pr,gs,gr,ne,ds,dr⟩
  · apply none 3
    intro s ps gs ds
    exact False.elim (first ⟨s,ps,gs,ds⟩)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.guard_of_path
#print axioms OMA.FermatPaths.even_of_pair
#print axioms OMA.FermatPaths.two_of_no_single
