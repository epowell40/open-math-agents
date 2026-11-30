import NightDoubleKills
import NightCurveCounts

namespace OMA.DoubleCounts
open OMA.KiloCounts (middle late middle_member late_member power_divides)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (three_exponent_residues_200)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1 (core3_residues_new odd_mul_three_new)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1 (core3_residues_800 odd_mul_three_800)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
def provisional : List ℕ := [1009, 1063, 1094, 1097, 1132, 1153, 1172, 1223, 1244, 1301, 1306, 1324, 1354, 1366, 1423, 1459, 1466, 1483, 1489, 1546, 1556, 1571, 1579, 1597, 1601, 1637, 1646, 1663, 1676, 1718, 1741, 1747, 1756, 1759, 1777, 1795, 1811, 1823, 1858, 1871, 1894, 1901, 1951]

private def passes (x : ℕ) := (middle ++ late ++ excluded).any (fun d => decide (x%(2*d)=d)) || decide (x∈provisional)

theorem grid {e : ℕ} (lo : 1000<e) (hi : e≤2000) :
    (∃d∈middle++late++excluded, e%(2*d)=d) ∨ e∈provisional := by
  have tested : (List.range 1000).all (fun i => passes (1001+i))=true := by decide +kernel
  have member : e-1001∈List.range 1000 := List.mem_range.mpr (by omega)
  have done := List.all_eq_true.mp tested (e-1001) member
  rw [show 1001+(e-1001)=e by omega] at done
  simpa only [passes,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] using done

theorem survivors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (other : n≠90) (bound : n.factorization 3≤2000) :
    n.factorization 3∈([11,13,19,764,877,914,953,983] : List ℕ)++provisional := by
  by_cases small : n.factorization 3≤1000
  · exact List.mem_append.mpr (Or.inl (OMA.CurveCounts.eight_counts h only other small))
  apply List.mem_append.mpr ∘ Or.inr
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have bad : ¬2≤n.factorization r := fun k => three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr k⟩)
    omega
  have div : 3∣n := (by decide : 3∣3^2).trans ((only 3).mpr rfl).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div,h.2.ne'⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one h mem (by decide) simple
  rcases grid (by omega : 1000<n.factorization 3) bound with ⟨d,hd,res⟩ | rem
  · simp only [List.mem_append] at hd
    rcases hd with (a|b)|c
    · exact ((odd_mul_three_new (three_exponent_residues_200 h div simple) (core3_residues_new pr eq)) d (middle_member a) res).elim
    · exact ((odd_mul_three_800 (core3_residues_800 pr eq)) d (late_member b) res).elim
    · exact (table_sound c pr eq (power_divides res)).elim
  · exact rem

end OMA.DoubleCounts
#print axioms OMA.DoubleCounts.grid
#print axioms OMA.DoubleCounts.survivors
