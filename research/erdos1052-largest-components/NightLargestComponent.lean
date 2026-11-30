import NightFermatContraction
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Reduce the finiteness problem to numbers with a largest component whose
prime occurs at least twice. A simple maximal component must equal 2^a+1. -/
namespace OMA.LargestComponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors card_primeFactors_le prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

def repeatedTop (n : ℕ) : Prop := ∃p∈n.primeFactors, 2 ≤ n.factorization p ∧
  ∀q∈n.primeFactors, q^n.factorization q ≤ p^n.factorization p

private theorem two_mem {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩

theorem simple_top {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2)
    (simple : ¬repeatedTop n) :
    let p := 2^n.factorization 2+1
    p.Prime ∧ n.factorization p=1 := by
  obtain ⟨r,mem,top⟩ := Finset.exists_max_image n.primeFactors (fun q => q^n.factorization q) ⟨2,two_mem h⟩
  have prime := Nat.prime_of_mem_primeFactors mem
  have positive := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have low : ¬2 ≤ n.factorization r := fun repeated => simple ⟨r,mem,repeated,top⟩
  have one : n.factorization r=1 := by omega
  have notTwo : r≠2 := by rintro rfl; omega
  have divides : r ∣ ∏q∈n.primeFactors,(1+q^n.factorization q) := by
    rw [prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) _
  obtain ⟨q,qmem,shift⟩ := (prime.prime.dvd_finsetProd_iff (fun q=>1+q^n.factorization q)).mp divides
  have less := top q qmem
  rw [one,pow_one] at less
  have rt := prime.one_lt
  have eq : 1+q^n.factorization q=r := by
    obtain ⟨k,hk⟩ := shift
    by_cases k1 : k=1
    · simpa [k1] using hk
    have kp : k≠0 := by rintro rfl; simp at hk
    have atLeast := Nat.mul_le_mul_left r (show 2≤k by omega)
    omega
  obtain ⟨t,ht⟩ := prime.odd_of_ne_two notTwo
  have dq : 2∣q := Nat.prime_two.dvd_of_dvd_pow (show 2∣q^n.factorization q from ⟨t,by omega⟩)
  have qtwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors qmem)).mp dq
  have identity : 2^n.factorization 2+1=r := by simpa [←qtwo,Nat.add_comm] using eq
  simpa only [identity] using And.intro prime one

private theorem seed_even {a : ℕ} (ha : 1<a) (prime : Nat.Prime (2^a+1)) : Even a := by
  rcases Nat.even_or_odd a with even|odd
  · exact even
  · have dv : 3∣2^a+1 := by simpa using (odd.nat_add_dvd_pow_add_pow 2 1)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
    have size := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤a)
    omega

def extend (m : ℕ) := 2*(2^(m.factorization 2+1)+1)*m

theorem comes_from_repeated {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 3 ≤ n.factorization 2) (simple : ¬repeatedTop n) :
    ∃ m<n, Erdos1052.IsUnitaryPerfect m ∧ repeatedTop m ∧ n=extend m ∧
      m.factorization 2=n.factorization 2-1 ∧ Odd (m.factorization 2) := by
  let a := n.factorization 2
  let p := 2^a+1
  let m := n/(2*p)
  obtain ⟨prime,one⟩ := simple_top h (by omega) simple
  have pp : Nat.Prime p := prime
  have p1 : n.factorization p=1 := one
  have exponent : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have aval : 3 ≤ a := ha
  have ha' : 1<padicValNat 2 n := by omega
  have peq : p=2^padicValNat 2 n+1 := by simp [p,a,exponent]
  obtain ⟨perfect,ex,_,_⟩ := OMA.ExtremalContraction.contract h ha' pp peq p1
  have hm : Erdos1052.IsUnitaryPerfect m := perfect
  have ex' : m.factorization 2=a-1 := (Nat.factorization_def m Nat.prime_two).trans (by simpa [m,a,exponent] using ex)
  have powLower : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤a)
  have pn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have p2 : 2≠p := by dsimp [p]; omega
  have dv : 2*p ∣ n := ((Nat.coprime_primes Nat.prime_two pp).mpr p2).mul_dvd_of_dvd_of_dvd
    (two_dvd_of_isUnitaryPerfect h) pn
  have shrink : m<n := Nat.div_lt_self h.2 (by dsimp [p]; omega)
  obtain ⟨u,even⟩ := seed_even (by omega : 1<a) pp
  have strongM : 1 < Nat.factorization m 2 := by omega
  refine ⟨m,shrink,hm,?_,?_,ex',u-1,by omega⟩
  · by_contra no
    obtain ⟨primeM,_⟩ := simple_top hm (by omega) no
    obtain ⟨v,hv⟩ := seed_even strongM primeM
    omega
  · have restore : m.factorization 2+1=a := by omega
    simpa only [extend,restore,p,m] using (Nat.mul_div_cancel' dv).symm

theorem finite_iff :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ repeatedTop n}.Finite := by
  constructor
  · exact fun f => f.subset fun _ h => h.1
  · intro base
    have small := (Set.finite_Iic (4:ℕ)).biUnion fun k _ => finite_card_primeFactors k
    apply ((small.union base).union (base.image extend)).subset
    intro n h
    by_cases ha : 3 ≤ n.factorization 2
    · by_cases top : repeatedTop n
      · exact Or.inl (Or.inr ⟨h,top⟩)
      · obtain ⟨m,_,hm,mt,eq,_,_⟩ := comes_from_repeated h ha top
        exact Or.inr ⟨m,⟨hm,mt⟩,eq.symm⟩
    · have cnt := card_primeFactors_le h
      rw [←Nat.factorization_def n Nat.prime_two] at cnt
      exact Or.inl (Or.inl (Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨h,rfl⟩))

end OMA.LargestComponent
#print axioms OMA.LargestComponent.simple_top
#print axioms OMA.LargestComponent.comes_from_repeated
#print axioms OMA.LargestComponent.finite_iff
