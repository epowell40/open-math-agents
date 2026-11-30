import DayFermatPaths
import Mathlib.NumberTheory.LucasLehmer

/-! Restrict the small prime divisors of the binary component of a unitary
perfect number by counting the odd factors used in the unitary divisor sum. -/
namespace OMA.BinaryCapacity
open Finset OMA.FermatPaths
open scoped BigOperators

def pool (n b : ℕ) := n.primeFactors.filter fun q => 2<q ∧ q≤2^b
def simple (n b : ℕ) := (pool n b).filter fun q => ¬q^2∣n
def repeated (n b : ℕ) := (pool n b).filter fun q => q^2∣n
def repeatedBudget (n b : ℕ) := ∑q∈repeated n b,n.factorization q
def primeExponents (b : ℕ) := (range (b+1)).filter Nat.Prime

private theorem props {n b q : ℕ} (hq : q∈pool n b) : q∈n.primeFactors ∧ 2<q ∧ q≤2^b :=
  mem_filter.mp hq

private theorem simple_one {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q∈simple n b) :
    n.factorization q=1 := by
  obtain ⟨qp,no⟩ := mem_filter.mp hq
  have mem := (props qp).1
  have prime := Nat.prime_of_mem_primeFactors mem
  have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have bound : ¬2≤n.factorization q := fun le => no ((prime.pow_dvd_iff_le_factorization h.2.ne').mpr le)
  omega

private theorem odd_binary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : ¬2∣component n 2 := by
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (two_member h))
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change ¬2∣1+2^(n.factorization 2)
  rw [eq,pow_succ]
  omega

private theorem partial_product {n b d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hd : d∣component n 2) : d*(∏p∈simple n b,(p+1))∣2*n := by
  have sub : insert 2 (simple n b) ⊆ n.primeFactors := by
    apply insert_subset (two_member h)
    intro p hp
    exact (props (mem_filter.mp hp).1).1
  have ne : 2∉simple n b := fun hp => (by omega : ¬2<2) (props (mem_filter.mp hp).1).2.1
  have product := Finset.prod_dvd_prod_of_subset _ _ (component n) sub
  rw [prod_insert ne] at product
  have equal : (∏p∈simple n b,component n p) = ∏p∈simple n b,(p+1) := by
    apply prod_congr rfl
    intro p hp
    exact simple_component h.2.ne' (props (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
  rw [equal] at product
  rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact (Nat.mul_dvd_mul hd (dvd_refl _)).trans product

private theorem column {n b d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hd : d∣component n 2)
    (qm : q∈pool n b) :
    d.factorization q + (∑p∈simple n b,(p+1).factorization q) ≤ n.factorization q := by
  have pr := Nat.prime_of_mem_primeFactors (props qm).1
  apply (pr.pow_dvd_iff_le_factorization h.2.ne').mp
  apply ((cop_two pr (props qm).2.1).pow_left _).dvd_of_dvd_mul_left
  apply dvd_trans _ (partial_product (b:=b) h hd)
  rw [pow_add,←Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_dvd_mul (Nat.ordProj_dvd d q) (prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordProj_dvd (p+1) q))

private theorem sum_pool {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑q∈pool n b,n.factorization q)=(simple n b).card+repeatedBudget n b := by
  have split := sum_filter_add_sum_filter_not (s:=pool n b) (p:=fun q => q^2∣n) (f:=fun q=>n.factorization q)
  have eq : (∑q∈simple n b,n.factorization q)=(simple n b).card := by
    exact (sum_congr rfl (fun p hp => simple_one h hp)).trans (by simp)
  change _ = _ + ∑q∈(pool n b).filter (fun q=>q^2∣n),n.factorization q
  rw [←eq,add_comm]
  exact split.symm

noncomputable def powers (n b : ℕ) : Finset ℕ := by
  classical
  exact (simple n b).filter fun p => ∃e,p+1=2^e

private theorem mersenne_slots {n b : ℕ} :
    (powers n b).card≤(primeExponents b).card := by
  classical
  let M := (primeExponents b).image (fun e => 2^e-1)
  have sub : ((simple n b).filter fun p => ∃e,p+1=2^e) ⊆ M := by
    intro p hp
    obtain ⟨sm,⟨e,shape⟩⟩ := mem_filter.mp hp
    have prop := props (mem_filter.mp sm).1
    have prime := Nat.prime_of_mem_primeFactors prop.1
    have mer : (mersenne e).Prime := by
      have id : mersenne e=p := by unfold mersenne; omega
      rwa [id]
    have top : e≤b := by
      by_contra! larger
      have pw := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : b+1≤e)
      rw [pow_succ] at pw
      omega
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),mer.of_mersenne⟩,by omega⟩
  exact (card_le_card sub).trans card_image_le

private theorem shifted_weight {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (sp : p∈simple n b)
    (outside : ¬∃e,p+1=2^e) : 1≤∑q∈pool n b,(p+1).factorization q := by
  have prop := props (mem_filter.mp sp).1
  have prime := Nat.prime_of_mem_primeFactors prop.1
  have found : ∃q,q.Prime ∧ q≠2 ∧ q∣p+1 := by
    by_contra! none
    apply outside
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro q qp odd dv
    exact none q qp odd dv
  obtain ⟨q,qp,ne,dv⟩ := found
  have gt : 2<q := by have := qp.two_le; omega
  have pm := simple_component h.2.ne' prop.1 (mem_filter.mp sp).2
  have belongs := member h prop.1 qp gt (pm ▸ dv)
  have le : q≤p := by
    have lim := Nat.le_of_dvd (by omega : 0<p+1) dv
    by_contra! larger
    have same : q=p+1 := by omega
    obtain ⟨i,a⟩ := qp.odd_of_ne_two ne
    obtain ⟨j,bj⟩ := prime.odd_of_ne_two (by omega)
    omega
  have qm : q∈pool n b := mem_filter.mpr ⟨belongs,gt,le.trans prop.2.2⟩
  exact (qp.factorization_pos_of_dvd (by omega) dv).trans_le
    (single_le_sum (f:=fun q=>(p+1).factorization q) (fun _ _=>Nat.zero_le _) qm)


theorem small_factor_count {n b d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hd : d∣component n 2) :
    (∑q∈pool n b,d.factorization q)≤(primeExponents b).card+repeatedBudget n b := by
  classical
  let S := simple n b
  let W (p : ℕ) := ∑q∈pool n b,(p+1).factorization q
  have sub : powers n b⊆S := filter_subset _ _
  have one (p : ℕ) (hp : p∈S\powers n b) : 1≤W p := by
    obtain ⟨sm,no⟩ := mem_sdiff.mp hp
    exact shifted_weight h sm (fun eq => no (mem_filter.mpr ⟨sm,eq⟩))
  have needed : (S\powers n b).card ≤ ∑p∈S,W p := by
    have first := sum_le_sum one
    have second := Finset.sum_le_sum_of_subset_of_nonneg (show S\powers n b⊆S from sdiff_subset) (f:=W)
      (fun _ _ _ => Nat.zero_le _)
    simpa using first.trans second
  have available := sum_le_sum (s:=pool n b) (fun q qm => column h hd qm)
  rw [sum_add_distrib,sum_comm (s:=pool n b) (t:=simple n b),sum_pool h] at available
  change (∑q∈pool n b,d.factorization q)+(∑p∈S,W p)≤S.card+repeatedBudget n b at available
  rw [card_sdiff_of_subset sub] at needed
  have inside := card_le_card sub
  have count := mersenne_slots (n:=n) (b:=b)
  omega

theorem binary_member {n d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hd : d∣component n 2)
    (qm : q∈d.primeFactors) : q∈n.primeFactors ∧ 2<q := by
  have pr := Nat.prime_of_mem_primeFactors qm
  have dv := (Nat.dvd_of_mem_primeFactors qm).trans hd
  have ne : q≠2 := by rintro rfl; exact odd_binary h dv
  have gt : 2<q := by have := pr.two_le; omega
  exact ⟨member h (two_member h) pr gt dv,gt⟩

theorem smooth_divisor_bound {n d b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hd : d∣component n 2) (cap : ∀q∈d.primeFactors,q≤2^b) :
    d≤2^(b*((primeExponents b).card+repeatedBudget n b)) := by
  have dz : d≠0 := by
    rintro rfl
    have zero := zero_dvd_iff.mp hd
    simp [component] at zero
  have sub : d.primeFactors⊆pool n b := by
    intro q qm
    obtain ⟨mem,gt⟩ := binary_member h hd qm
    exact mem_filter.mpr ⟨mem,gt,cap q qm⟩
  have count := (Finset.sum_le_sum_of_subset_of_nonneg sub (f:=fun q=>d.factorization q)
    (fun _ _ _=>Nat.zero_le _)).trans (small_factor_count h hd)
  calc
    d = ∏q∈d.primeFactors,q^(d.factorization q) := (Nat.prod_factorization_pow_eq_self dz).symm
    _ ≤ ∏q∈d.primeFactors,(2^b)^(d.factorization q) :=
      prod_le_prod' (fun q qm => Nat.pow_le_pow_left (cap q qm) _)
    _ = 2^(b*∑q∈d.primeFactors,d.factorization q) := by rw [prod_pow_eq_pow_sum,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b count)

theorem large_binary_prime {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (room : b*((primeExponents b).card+repeatedBudget n b)≤n.factorization 2) :
    ∃q∈n.primeFactors,q∣component n 2 ∧ 2^b<q := by
  by_contra! no
  have cap (q : ℕ) (qm : q∈(component n 2).primeFactors) : q≤2^b :=
    no q (binary_member h (dvd_refl _) qm).1 (Nat.dvd_of_mem_primeFactors qm)
  have le := (smooth_divisor_bound h (dvd_refl _) cap).trans (Nat.pow_le_pow_right (by decide) room)
  change 1+2^(n.factorization 2) ≤ 2^(n.factorization 2) at le
  omega

end OMA.BinaryCapacity
#print axioms OMA.BinaryCapacity.small_factor_count
#print axioms OMA.BinaryCapacity.smooth_divisor_bound
#print axioms OMA.BinaryCapacity.large_binary_prime
