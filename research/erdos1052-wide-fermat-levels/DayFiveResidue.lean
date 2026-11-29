import DaySparseFermatIdentity

/-! If 5 divides the number, an odd prime congruent to 2 modulo 3
forces a repeated prime among three explicitly named possibilities. -/
namespace OMA.FermatPaths

theorem residue_repetition {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (five : 5∣n)
    (mq : q∈n.primeFactors) (gt : 5<q) (res : q%3=2) : 3^2∣n ∨ 5^2∣n ∨ q^2∣n := by
  by_cases sq5 : 5^2∣n
  · exact Or.inr (Or.inl sq5)
  by_cases sqq : q^2∣n
  · exact Or.inr (Or.inr sqq)
  have mf : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,h.2.ne'⟩
  have f := simple_component h.2.ne' mf sq5
  have p := simple_component h.2.ne' mq sqq
  exact Or.inl (collision h mf mq (by omega) Nat.prime_three (by decide)
    (show 3∣component n 5 by rw [f]; decide) (show 3∣component n q by rw [p]; omega))

theorem five_singleton_factor {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (five : 5∣n)
    (only : Only n z) (ne3 : z≠3) (ne5 : z≠5) (tl : 2≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : z∣Nat.fermatNumber t ∧ z%3=2 := by
  have even : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have mod3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,prime,dv,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime dv
  have kp : 0<k := by
    by_contra! zero
    have eq : k=0 := by omega
    rw [eq,Nat.zero_mul,Nat.zero_add] at form
    exact prime.ne_one form
  have big := Nat.le_mul_of_pos_left (2^(t+2)) kp
  have powlo := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 3≤t+2)
  have gt : 5<q := by omega
  have mq := fermat_member h level prime (by omega) dv
  rcases residue_repetition h five mq gt res with a|b|c
  · exact False.elim (ne3 (only 3 Nat.prime_three (by decide) a).symm)
  · exact False.elim (ne5 (only 5 (by decide) (by decide) b).symm)
  · exact (only q prime (by omega) c) ▸ And.intro dv res

theorem fermat_test_of_factor {p t : ℕ} (pp : p.Prime) (hit : p∣Nat.fermatNumber t) :
    OMA.FermatBudgetScreen.tower p t+1=p := by
  have pos := pp.pos
  have zero : (2^(2^t)+1)%p=0 := Nat.mod_eq_zero_of_dvd hit
  rw [←Nat.mod_add_mod,←OMA.FermatBudgetScreen.tower_eq p t] at zero
  have small : OMA.FermatBudgetScreen.tower p t < p := by
    rw [OMA.FermatBudgetScreen.tower_eq]; exact Nat.mod_lt _ pos
  by_contra! ne
  have lt : OMA.FermatBudgetScreen.tower p t+1<p := by omega
  rw [Nat.mod_eq_of_lt lt] at zero
  omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.residue_repetition
#print axioms OMA.FermatPaths.five_singleton_factor
#print axioms OMA.FermatPaths.fermat_test_of_factor
