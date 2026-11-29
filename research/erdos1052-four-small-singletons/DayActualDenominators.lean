import DayDenominatorBound
import DaySingletonAlternatives
import DayNamedMultiplicities
import DayDeeper23

/-! Connect the explicitly bounded product search to the actual prime powers in a unitary perfect number. -/
namespace OMA.FermatPaths.DenominatorBound
open Finset
open scoped BigOperators

def odds (n : ℕ) := n.primeFactors.erase 2
def val (n p : ℕ) := p^(n.factorization p)

theorem odd_mem {n p : ℕ} : p∈odds n ↔ p≠2 ∧ p∈n.primeFactors := Finset.mem_erase

theorem pos_val {n p : ℕ} (hp : p∈odds n) : 0<val n p :=
  pow_pos (Nat.prime_of_mem_primeFactors (odd_mem.mp hp).2).pos _

theorem odd_card {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : (odds n).card≤padicValNat 2 n+1 := by
  have eq : odds n = n.primeFactors.filter (fun p => p≠2) := by
    ext p; simp only [odd_mem,mem_filter]; tauto
  rw [eq]
  exact OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h

theorem odd_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (2^(padicValNat 2 n)+1)*(∏p∈odds n,(val n p+1))=2*(2^(padicValNat 2 n))*(∏p∈odds n,val n p) := by
  have prod : ∏p∈n.primeFactors,val n p=n := Nat.prod_factorization_pow_eq_self h.2.ne'
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  simp_rw [Nat.add_comm 1] at eq
  change ∏p∈n.primeFactors,(val n p+1)=2*n at eq
  have balance : (∏p∈n.primeFactors,(val n p+1))=2*(∏p∈n.primeFactors,val n p) := eq.trans (congrArg (fun w : ℕ => 2*w) prod.symm)
  rw [←Finset.mul_prod_erase n.primeFactors (fun p => val n p+1) (two_member h),
    ←Finset.mul_prod_erase n.primeFactors (val n) (two_member h)] at balance
  simpa only [val,odds,Nat.factorization_def n Nat.prime_two,Nat.mul_assoc] using balance

theorem each_odd_power {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (mem : p∈odds n) :
    val n p≤(2*(padicValNat 2 n+1)*2^(padicValNat 2 n))^(2^(padicValNat 2 n)) := by
  exact factor_bound (padicValNat 2 n) (odd_card h) (Nat.mul_le_mul_left 2 (odd_card h))
    (fun _ hp => pos_val hp) (by positivity) (by positivity) (odd_balance h) p mem

theorem named_case {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (rep : z^2∣n) (four : 4∣padicValNat 2 n) : NamedMultiplicity.Case n z := by
  have mem := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans rep,h.2.ne'⟩
  exact ⟨h,only,mem,zg,(OMA.GrahamVariable.singleton_alternatives h only zp zg rep four).1⟩

private theorem impossible_power {n z d : ℕ} (C : NamedMultiplicity.Case n z) (dp : 0<d)
    (dl : d∣n.factorization z)
    (large : (2*(padicValNat 2 n+1)*2^(padicValNat 2 n))^(2^(padicValNat 2 n))<z^d) : False := by
  have zp := Nat.prime_of_mem_primeFactors C.mem
  have ep := zp.factorization_pos_of_dvd C.perfect.2.ne' (Nat.dvd_of_mem_primeFactors C.mem)
  have low := Nat.pow_le_pow_right (n:=z) zp.pos (Nat.le_of_dvd ep dl)
  have high := each_odd_power C.perfect (odd_mem.mpr ⟨by have := C.gt; omega,C.mem⟩)
  exact (not_lt_of_ge (low.trans high)) large

theorem not_four_or_eight {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (rep : z^2∣n) : padicValNat 2 n≠4 ∧ padicValNat 2 n≠8 := by
  constructor
  · intro eq
    have lv : padicValNat 2 n%(2*2^2)=2^2 := by rw [eq] <;> decide
    obtain ⟨rfl,_⟩ := OMA.GrahamVariable.level_two_all h only zg lv
    have C := named_case h only zp zg rep (by rw [eq] <;> decide)
    exact impossible_power C (d:=512) (by decide) (NamedMultiplicity.bound17 C) (by rw [eq] <;> decide +kernel)
  · intro eq
    have four : 4∣padicValNat 2 n := by rw [eq] <;> decide
    obtain ⟨_,pick⟩ := OMA.GrahamVariable.singleton_alternatives h only zp zg rep four
    rw [eq] at pick
    norm_num at pick
    obtain rfl := pick
    have C := named_case h only zp zg rep four
    exact impossible_power C (d:=1024) (by decide) (NamedMultiplicity.bound257 C) (by rw [eq] <;> decide +kernel)

end OMA.FermatPaths.DenominatorBound
#print axioms OMA.FermatPaths.DenominatorBound.each_odd_power
#print axioms OMA.FermatPaths.DenominatorBound.not_four_or_eight
