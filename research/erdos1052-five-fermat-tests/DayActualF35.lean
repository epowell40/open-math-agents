import DayFermatSizeFive
import DayFermatSieveMass

/-! The large prime factors forced at level 35, including their combined size. -/
namespace OMA.FermatSize
open Finset OMA.FermatPaths OMA.SeedBudgets
open scoped BigOperators
set_option maxRecDepth 64000

theorem factor_residues {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (high : 1048576∣padicValNat 2 n) (tl : 20≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (zp : z.Prime) (zm : z%3=2)
    (zF : z∣Nat.fermatNumber t) :
    Squarefree (Nat.fermatNumber t) ∧ z∈(Nat.fermatNumber t).primeFactors ∧
    ∀q∈(Nat.fermatNumber t).primeFactors.erase z,
      2^(t+2)<q ∧ q%3=1 ∧ 3*2^(t+2)∣q-1 := by
  let m := padicValNat 2 n
  let F := Nat.fermatNumber t
  have fd : F∣2^m+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul level
  have only : Only n 3 := fun p pp gt sq => (onlyThree p).mp ⟨pp,by omega,sq⟩
  have even : Even m := even_iff_two_dvd.mpr ((by decide : 2∣1048576).trans high)
  have square := (only_three_even_binary h only even).1.squarefree_of_dvd fd
  have zmem : z∈F.primeFactors := Nat.mem_primeFactors.mpr ⟨zp,zF,square.ne_zero⟩
  have card := (actual_seed_ledger h onlyThree seven high).1
  obtain ⟨one,single⟩ := card_eq_one.mp card
  have unique (p : ℕ) (pp : p.Prime) (hit : p∣F) (res : p%3=2) : p=one := by
    have mem : p∈Exceptional m := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pp,hit.trans fd,by positivity⟩,res⟩
    change p∈Exceptional (padicValNat 2 n) at mem
    rw [single,mem_singleton] at mem
    exact mem
  let W := 2^(t+2)
  have residue (q : ℕ) (mem : q∈F.primeFactors.erase z) : W<q ∧ q%3=1 ∧ 3*2^(t+2)∣q-1 := by
    obtain ⟨diff,inside⟩ := mem_erase.mp mem
    have qp := Nat.prime_of_mem_primeFactors inside
    have qF := Nat.dvd_of_mem_primeFactors inside
    obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp qF
    have kp : 0<k := by
      by_contra! zero
      have e : k=0 := by omega
      rw [e,zero_mul,zero_add] at form
      exact qp.ne_one form
    have grow := Nat.le_mul_of_pos_left (2^(t+2)) kp
    have big : W<q := by dsimp [W]; omega
    have different : q≠3 := by
      have lo := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2)
      omega
    have no0 : q%3≠0 := fun zero => different ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero zero)).symm
    have no2 : q%3≠2 := fun eq => diff ((unique q qp qF eq).trans (unique z zp zF zm).symm)
    have three : q%3=1 := by omega
    have two : 2^(t+2)∣q-1 := ⟨k,by rw [form]; simp [Nat.mul_comm]⟩
    exact ⟨big,three,((by decide : Nat.Coprime 3 2).pow_right (t+2)).mul_dvd_of_dvd_of_dvd (by omega) two⟩
  exact ⟨square,zmem,residue⟩

theorem level35_mass {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (high : 1048576∣padicValNat 2 n) (level : padicValNat 2 n%(2*2^35)=2^35)
    (zp : z.Prime) (zm : z%3=2) (cap : z≤2^69) (zF : z∣Nat.fermatNumber 35) :
    (2^1155488402 < ∏q∈OMA.FermatSieve.largeFactors (Nat.fermatNumber 35),q) ∧
    ∃q∈n.primeFactors,q≠z ∧ q∣Nat.fermatNumber 35 ∧ q%3=1 ∧ 2^69<q := by
  obtain ⟨square,mem,res⟩ := factor_residues h onlyThree seven high (by decide : 20≤35) level zp zm zF
  have all (q : ℕ) (qm : q∈(Nat.fermatNumber 35).primeFactors.erase z) := (res q qm).2.2
  refine ⟨OMA.FermatSieve.large_mass square mem cap all,?_⟩
  obtain ⟨q,qm,big⟩ := OMA.FermatSieve.above_cutoff square mem cap all
  obtain ⟨diff,inside⟩ := mem_erase.mp qm
  have prime := Nat.prime_of_mem_primeFactors inside
  have div := Nat.dvd_of_mem_primeFactors inside
  exact ⟨q,fermat_member h level prime (lt_trans (by decide : 2<2^69) big) div,
    diff,div,(res q qm).2.1,big⟩

end OMA.FermatSize
#print axioms OMA.FermatSize.factor_residues
#print axioms OMA.FermatSize.level35_mass
