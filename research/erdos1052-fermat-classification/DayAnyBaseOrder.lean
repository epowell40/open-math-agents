import DaySparseOrder

/-! Odd prime divisors of a power plus one have a prescribed power of two in their order minus one. -/
namespace OMA.FermatPaths

theorem base_successor_power {q x e j : ℕ} (prime : q.Prime) (gt : 2<q)
    (cop : ¬q∣x) (high : 2^j∣e) (hit : q∣x^e+1) : 2^(j+1)∣q-1 := by
  letI : Fact q.Prime := ⟨prime⟩
  have xn : (x : ZMod q)≠0 := fun h => cop ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have two : (2 : ZMod q)≠0 := by
    change ((2:ℕ):ZMod q)≠0
    exact fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))) gt
  obtain ⟨u,k,odd,form⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q-1) (by omega) 2 (by decide)
  by_cases enough : j+1≤u
  · rw [form]
    exact (pow_dvd_pow 2 enough).trans (dvd_mul_right _ _)
  have pd : q-1∣2^j*k := by
    rw [form]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : u≤j)) (dvd_refl k)
  have flt : (x:ZMod q)^(q-1)=1 := by simpa using (FiniteField.pow_card_sub_one_eq_one (x:ZMod q) xn)
  obtain ⟨a,ha⟩ := high
  have dv : q-1∣e*k := by
    rw [ha,show 2^j*a*k=(2^j*k)*a by ring]
    exact pd.trans (dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := dv
  have one : ((x:ZMod q)^e)^k=1 := by rw [←pow_mul,hv,pow_mul,flt,one_pow]
  have zero : (((x^e+1:ℕ):ZMod q))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have negative : (x:ZMod q)^e = -1 := by linear_combination zero
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  rw [negative,ko.neg_one_pow] at one
  exact False.elim (two (by linear_combination -one))

end OMA.FermatPaths
#print axioms OMA.FermatPaths.base_successor_power
