import DaySparseOrder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! For a positive multiple of four in the exponent, the quadratic
character of 2 supplies one further power of two in every odd prime divisor. -/
namespace OMA.FermatPaths

theorem double_successor_power {z m t : ℕ} (prime : z.Prime) (gt : 2<z)
    (tlow : 2≤t) (high : 2^t∣m) (hit : z∣2^m+1) : 2^(t+2)∣z-1 := by
  letI : Fact z.Prime := ⟨prime⟩
  have basic := successor_power prime gt high hit
  have eight : 8∣z-1 := (show (2:ℕ)^3∣2^(t+1) from pow_dvd_pow _ (by omega)).trans basic
  have mod8 : z%8=1 := by omega
  obtain ⟨a,square⟩ := (ZMod.exists_sq_eq_two_iff (p:=z) (by omega)).mpr (Or.inl mod8)
  have nz : (2 : ZMod z)≠0 := by
    change ((2:ℕ):ZMod z)≠0
    exact fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))) gt
  have an : a≠0 := by
    rintro rfl
    exact nz (by simpa using square)
  have flt : a^(z-1)=1 := by simpa using (FiniteField.pow_card_sub_one_eq_one a an)
  obtain ⟨k,form⟩ := basic
  rcases Nat.even_or_odd k with even|odd
  · obtain ⟨j,hj⟩ := even
    refine ⟨j,?_⟩
    rw [form,hj,show t+2=(t+1)+1 by omega,pow_succ 2 (t+1)]
    ring
  obtain ⟨b,hb⟩ := high
  have exp : 2*m*k=(z-1)*b := by rw [hb,form,pow_succ]; ring
  have pos : ((2:ZMod z)^m)^k=1 := by
    calc
      _ = (a^2)^(m*k) := by rw [←pow_mul,square,pow_two]
      _ = (a^(z-1))^b := by rw [←pow_mul,←pow_mul,←exp]; congr 1; ring
      _ = 1 := by rw [flt,one_pow]
  have zero : (((2^m+1:ℕ):ZMod z))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have neg : (2:ZMod z)^m = -1 := by linear_combination zero
  rw [neg,odd.neg_one_pow] at pos
  exact False.elim (nz (by linear_combination -pos))

theorem sparse_double_order {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (prime : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : z%3=2 ∧ 2^(t+2)∣z-1 := by
  obtain ⟨k,_,meq⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
  have dv : 2^t∣padicValNat 2 n := ⟨k,by simpa only [one_mul] using meq⟩
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  obtain ⟨factor,res⟩ := sparse_single h only prime large (by omega)
  exact ⟨res,double_successor_power prime (by omega) (by omega) dv factor⟩

end OMA.FermatPaths
#print axioms OMA.FermatPaths.double_successor_power
#print axioms OMA.FermatPaths.sparse_double_order
