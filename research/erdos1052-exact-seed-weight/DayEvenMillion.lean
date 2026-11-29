import DayEvenTwo
import DayEvenEight
import DayBound19
import DayBound47
import DayBoundNeither
import ExtendedSevenBases

/-! The explicit parity bounds in the prior project proofs, combined with
the earlier Fermat sieve, force every even binary exponent to be a
multiple of 1,048,576 in the seven-factor family. -/
namespace OMA.EvenMillion

theorem even_divisibility {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) : 1048576∣padicValNat 2 n := by
  have lo := OMA.SmallSevenExponents.unitary_exponent h onlyThree seven
  have sixteen : padicValNat 2 n%16=0 := by
    by_contra! rem
    have cls : padicValNat 2 n%4=2 ∨ padicValNat 2 n%8=4 ∨ padicValNat 2 n%16=8 := by
      obtain ⟨k,hk⟩ := even
      omega
    have small : padicValNat 2 n≤63 := by
      rcases cls with two|four|eight
      · exact OMA.P_Erdos1052_z3_e7_even_c1.explicit_bound n h onlyThree seven two
      · by_cases a : 19∣n
        · exact OMA.Bound19Search.explicit_bound n h onlyThree seven four a
        by_cases b : 47∣n
        · exact OMA.Bound47Search.explicit_bound n h onlyThree seven four a b
        · exact OMA.BoundNeitherSearch.explicit_bound n h onlyThree seven four a b
      · exact OMA.P_Erdos1052_z3_e7_r3_h3.explicit_bound n h onlyThree seven eight
    omega
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance h onlyThree seven
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.v2_split _ _ sixteen
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e7 pr no3 E
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.fermat_e7 pr no3 E

theorem even_lower {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) : 1048576≤padicValNat 2 n := by
  have lo := OMA.SmallSevenExponents.unitary_exponent h onlyThree seven
  exact Nat.le_of_dvd (by omega) (even_divisibility h onlyThree seven even)

end OMA.EvenMillion
#print axioms OMA.EvenMillion.even_divisibility
#print axioms OMA.EvenMillion.even_lower
