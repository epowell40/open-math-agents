import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3

namespace OMA.OddSeedChild
theorem odd_ledger {P : Finset ℕ} {m : ℕ} (odd : Odd m) (h547 : 547∈P)
    (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    (∏p∈P,(p+1))∣2^(m+1)*3^6*∏p∈P.erase 547,p := by
  have div : 3∣2^m+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2:ℕ) 1
  obtain ⟨v,hv⟩ := div
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [←prod] at E
  refine ⟨4*v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=1641) (by decide)
  calc
    1641*(2^(m+1)*3^6*∏p∈P.erase 547,p) =
      2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = 1641*((∏p∈P,(p+1))*(4*v)) := by rw [hv]; ring


end OMA.OddSeedChild

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 := fun odd known E => OMA.OddSeedChild.odd_ledger odd known E
