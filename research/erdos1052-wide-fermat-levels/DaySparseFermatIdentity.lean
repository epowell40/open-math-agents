import DaySparseDoubleOrder
import Mathlib.NumberTheory.Fermat

/-! The large singleton determines the Fermat level. The project theorem
about the prime 5, derived from Graham's bound, supplies the uniqueness. -/
namespace OMA.FermatPaths

theorem fermat_member {n q t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^t)=2^t) (qp : q.Prime) (gt : 2<q)
    (factor : q∣Nat.fermatNumber t) : q∈n.primeFactors := by
  have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) level
  have small : q∣1+2^(2^t) := by simpa only [Nat.fermatNumber,Nat.add_comm] using factor
  exact member h (two_member h) qp gt (by simpa only [component,Nat.factorization_def n Nat.prime_two] using small.trans upper)

theorem singleton_fermat_residue {n z t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (qp : q.Prime) (res : q%3=2)
    (factor : q∣Nat.fermatNumber t) : q=z := by
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  obtain ⟨five,_⟩ := singleton_five_chain h only zp large (by omega)
  obtain ⟨k,qform⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp factor
  have kp : 0<k := by
    by_contra! zero
    have eq : k=0 := by omega
    rw [eq,Nat.zero_mul,Nat.zero_add] at qform
    exact qp.ne_one qform
  have big := Nat.le_mul_of_pos_left (2^(t+2)) kp
  have powlo := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 3≤t+2)
  have gt : 5<q := by omega
  exact (unique_small_residue h only large five (fermat_member h level qp (by omega) factor) (by omega) res).resolve_left (by omega)

theorem singleton_fermat_factor {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : z∣Nat.fermatNumber t ∧ z%3=2 := by
  have even : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have mod3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,prime,dv,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  have eq := singleton_fermat_residue h only zp large tl level prime res dv
  exact eq ▸ And.intro dv res

theorem singleton_determines_level {n₁ n₂ z s t : ℕ}
    (h₁ : Erdos1052.IsUnitaryPerfect n₁) (h₂ : Erdos1052.IsUnitaryPerfect n₂)
    (only₁ : Only n₁ z) (only₂ : Only n₂ z) (zp : z.Prime) (large : 2100≤z)
    (sl : 4 ≤ s) (tl : 4 ≤ t)
    (a : padicValNat 2 n₁%(2*2^s)=2^s) (b : padicValNat 2 n₂%(2*2^t)=2^t) : s=t := by
  by_contra ne
  have one := Nat.coprime_fermatNumber_fermatNumber ne
  have d := Nat.dvd_gcd (singleton_fermat_factor h₁ only₁ zp large sl a).1
    (singleton_fermat_factor h₂ only₂ zp large tl b).1
  rw [one.gcd_eq_one] at d
  exact zp.ne_one (Nat.dvd_one.mp d)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.singleton_fermat_residue
#print axioms OMA.FermatPaths.singleton_fermat_factor
#print axioms OMA.FermatPaths.singleton_determines_level
