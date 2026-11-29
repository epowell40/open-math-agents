import NightTerminalCount
import DayFermatSizeFive

/-! A necessary lower bound on the largest prime in each surviving Fermat layer. -/
namespace OMA.NightSeven
open Finset OMA.FermatPaths OMA.ReservedSeven.Search
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem large_factor {n t b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (tl : 20≤t) (level : padicValNat 2 n%(2*2^t)=2^t)
    (room : b*((exponentPool b).card+7)≤2^t) :
    ∃q∈n.primeFactors, q∣Nat.fermatNumber t ∧ 2^b<q := by
  let m := padicValNat 2 n
  let F := Nat.fermatNumber t
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  obtain ⟨P,exactSet,pr,base,E⟩ := actual h onlyThree seven
  obtain ⟨C,total⟩ := conditions pr base high E
  have fd : F∣2^m+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul level
  have only : Only n 3 := fun p pp gt sq => (onlyThree p).mp ⟨pp,by omega,sq⟩
  have even : Even m := even_iff_two_dvd.mpr ((by decide : 2∣1048576).trans high)
  have square := (only_three_even_binary h only even).1.squarefree_of_dvd fd
  have big (q : ℕ) (qm : q∈F.primeFactors) : 3<q := by
    have qp := Nat.prime_of_mem_primeFactors qm
    obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp (Nat.dvd_of_mem_primeFactors qm)
    have kp : 0<k := by
      by_contra! no
      have eq : k=0 := by omega
      rw [eq,zero_mul,zero_add] at form
      exact qp.ne_one form
    have grow := Nat.le_mul_of_pos_left (2^(t+2)) kp
    have pow := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2)
    omega
  have memberF (q : ℕ) (qm : q∈F.primeFactors) : q∈n.primeFactors :=
    fermat_member h level (Nat.prime_of_mem_primeFactors qm) (by have := big q qm; omega) (Nat.dvd_of_mem_primeFactors qm)
  have sub : F.primeFactors⊆P := fun q qm =>
    (exactSet q (Nat.prime_of_mem_primeFactors qm) (big q qm)).mpr (Nat.dvd_of_mem_primeFactors (memberF q qm))
  have unused (q : ℕ) (qm : q∈F.primeFactors) (p : ℕ) (hp : p∈P) (dv : q∣p+1) : False := by
    have qp := Nat.prime_of_mem_primeFactors qm
    have qg := big q qm
    obtain ⟨pp,pg⟩ := pr p hp
    have pn := (exactSet p pp pg).mp hp
    have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    have simple : ¬p^2∣n := fun sq => (by omega : p≠3) (only p pp (by omega) sq)
    have d1 : q∣component n 2 := by
      simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1,m] using (Nat.dvd_of_mem_primeFactors qm).trans fd
    have d2 : q∣component n p := by rwa [simple_component h.2.ne' pm simple]
    have repeated := collision h (two_member h) pm (by omega) qp (by omega) d1 d2
    exact (by omega : q≠3) (only q qp (by omega) repeated)
  by_contra! none
  have cap (q : ℕ) (qm : q∈F.primeFactors) : q≤2^b := none q (memberF q qm) (Nat.dvd_of_mem_primeFactors qm)
  have count := terminal_card C.rules total b sub cap unused
  have product : F≤(2^b)^F.primeFactors.card := by
    calc
      _ = ∏q∈F.primeFactors,q := (Nat.prod_primeFactors_of_squarefree square).symm
      _ ≤ ∏q∈F.primeFactors,2^b := prod_le_prod' cap
      _ = _ := by simp
  rw [←pow_mul] at product
  have close := product.trans (Nat.pow_le_pow_right (n:=2) (by decide) ((Nat.mul_le_mul_left b count).trans room))
  exact (Nat.not_succ_le_self (2^(2^t))) close

end OMA.NightSeven
#print axioms OMA.NightSeven.large_factor
