import DaySparseSingleton
import DaySparseMultiplier
import Mathlib.FieldTheory.Finite.Basic

/-! An elementary order restriction sharpens the sparse-singleton conclusion
obtained from @adammcarter's theorem based on Graham's product bound. -/
namespace OMA.FermatPaths

theorem odd_lift_impossible {z m t k : ℕ} (prime : z.Prime) (gt : 2<z)
    (high : 2^t∣m) (odd : Odd k) (period : z-1∣2^t*k) (hit : z∣2^m+1) : False := by
  letI : Fact z.Prime := ⟨prime⟩
  have nz : (2 : ZMod z)≠0 := by
    change ((2:ℕ):ZMod z)≠0
    exact fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))) gt
  have flt : (2:ZMod z)^(z-1)=1 := by
    simpa using (FiniteField.pow_card_sub_one_eq_one (2:ZMod z) nz)
  obtain ⟨a,ha⟩ := high
  have dv : z-1∣m*k := by
    rw [ha,show 2^t*a*k=(2^t*k)*a by ring]
    exact period.trans (dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := dv
  have one : ((2:ZMod z)^m)^k=1 := by rw [←pow_mul,hv,pow_mul,flt,one_pow]
  have zero : (((2^m+1:ℕ):ZMod z))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have negative : (2:ZMod z)^m = -1 := by linear_combination zero
  rw [negative,odd.neg_one_pow] at one
  exact nz (by linear_combination -one)

theorem successor_power {z m t : ℕ} (prime : z.Prime) (gt : 2<z) (high : 2^t∣m)
    (hit : z∣2^m+1) : 2^(t+1)∣z-1 := by
  obtain ⟨u,k,odd,form⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=z-1) (by omega) 2 (by decide)
  by_cases h : t+1≤u
  · rw [form]
    exact (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
  have pd : z-1∣2^t*k := by
    rw [form]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : u ≤ t)) (dvd_refl k)
  exact False.elim (odd_lift_impossible prime gt high (Nat.odd_iff.mpr (by omega)) pd hit)

theorem sparse_order {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (prime : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : z%3=2 ∧ 2^(t+1)∣z-1 := by
  obtain ⟨k,_,meq⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
  have dv : 2^t∣padicValNat 2 n := ⟨k,by simpa only [one_mul] using meq⟩
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  obtain ⟨factor,res⟩ := sparse_single h only prime large (by omega)
  exact ⟨res,successor_power prime (by omega) dv factor⟩

end OMA.FermatPaths
#print axioms OMA.FermatPaths.sparse_order
