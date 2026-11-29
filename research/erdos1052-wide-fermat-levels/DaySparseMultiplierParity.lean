import DaySparseFermatIdentity
import Mathlib.NumberTheory.Multiplicity

/-! A single residue-two prime supplies an odd multiplicity in both the
full binary component and its Fermat factor. Lifting the exponent then
forces an even multiplicity in the binary exponent itself. -/
namespace OMA.FermatPaths

theorem residue_prime_odd {A z : ℕ} (zp : z.Prime) (zm : z%3=2) (am : A%3=2)
    (sole : ∀q : ℕ,q.Prime → q%3=2 → q∣A → q=z) : Odd (padicValNat z A) := by
  letI : Fact z.Prime := ⟨zp⟩
  rcases Nat.even_or_odd (padicValNat z A) with even|yes
  · obtain ⟨w,split⟩ := (pow_padicValNat_dvd (p:=z) (n:=A))
    have notw : ¬z∣w := by
      rintro ⟨v,hv⟩
      apply pow_succ_padicValNat_not_dvd (p:=z) (show A≠0 by omega)
      exact ⟨v,by nth_rw 1 [split]; rw [hv,pow_succ]; ring⟩
    obtain ⟨b,hb⟩ := even
    have ze : (z^(padicValNat z A))%3=1 := by
      rw [hb,show b+b=2*b by omega,pow_mul,Nat.pow_mod]
      have sq : z^2%3=1 := by rw [Nat.pow_mod,zm]
      rw [sq,one_pow]
      decide
    have modw : w%3=2 := by
      have mod := am
      nth_rw 1 [split] at mod
      rw [Nat.mul_mod,ze,Nat.one_mul,Nat.mod_mod] at mod
      exact mod
    obtain ⟨q,qp,dv,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ modw
    have wA : w∣A := ⟨z^(padicValNat z A),by nth_rw 1 [split]; ring⟩
    exact False.elim (notw ((sole q qp res (dv.trans wA)) ▸ dv))
  · exact yes

theorem singleton_binary_residue {n z t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (qp : q.Prime) (res : q%3=2)
    (factor : q∣2^(padicValNat 2 n)+1) : q=z := by
  obtain ⟨k,_,meq⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
  have high : 2^t∣padicValNat 2 n := ⟨k,by simpa only [one_mul] using meq⟩
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  have two : 2∣(2:ℕ)^(padicValNat 2 n) := dvd_pow_self 2 (by omega)
  have gt : 2<q := by
    have mn := qp.two_le
    by_contra! small
    have eq : q=2 := by omega
    rw [eq] at factor
    omega
  have eight : 8∣q-1 := (show (2:ℕ)^3∣2^(t+1) from pow_dvd_pow _ (by omega)).trans (successor_power qp gt high factor)
  have not5 : q≠5 := by omega
  have mem := member h (two_member h) qp gt (by simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using factor)
  have five := (singleton_five_chain h only zp large (by omega)).1
  exact (unique_small_residue h only large five mem gt res).resolve_left not5

theorem valuation_in_binary_exponent {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Even (padicValNat z (padicValNat 2 n)) := by
  letI : Fact z.Prime := ⟨zp⟩
  obtain ⟨k,odd,meq⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
  simp only [one_mul] at meq
  have ev : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have modF : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := ev
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have modA : (2^(padicValNat 2 n)+1)%3=2 := by
    have de : 2∣padicValNat 2 n := meq ▸ ev.trans (dvd_mul_right _ _)
    obtain ⟨j,hj⟩ := de
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨factor,res⟩ := singleton_fermat_factor h only zp large tl level
  have oddF := residue_prime_odd zp res modF (fun q qp rq hit => singleton_fermat_residue h only zp large tl level qp rq hit)
  have oddA := residue_prime_odd zp res modA (fun q qp rq hit => singleton_binary_residue h only zp large tl level qp rq hit)
  have cop : ¬z∣(2:ℕ)^t := fun d => (not_lt_of_ge (Nat.le_of_dvd (by decide) (zp.dvd_of_dvd_pow d))) (by omega)
  have lift := padicValNat.pow_add_pow (p:=z) (x:=2^2^t) (y:=1)
    (zp.odd_of_ne_two (by omega)) factor (fun d => cop (zp.dvd_of_dvd_pow d |> fun h => h.trans (dvd_pow_self 2 (by omega : t≠0)))) odd
  have add : padicValNat z (2^(padicValNat 2 n)+1)=padicValNat z (2^(2^t)+1)+padicValNat z k := by
    simpa only [one_pow,←pow_mul,←meq] using lift
  have ke := Odd.pos odd
  have val : padicValNat z (padicValNat 2 n)=padicValNat z k := by
    rw [meq,padicValNat.mul (by positivity) (by omega),padicValNat.eq_zero_of_not_dvd cop,zero_add]
  rw [val]
  have A := Nat.odd_iff.mp oddA
  have F := Nat.odd_iff.mp oddF
  change padicValNat z (2^(2^t)+1)%2=1 at F
  change padicValNat z (2^(padicValNat 2 n)+1)%2=1 at A
  apply Nat.even_iff.mpr
  omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.residue_prime_odd
#print axioms OMA.FermatPaths.valuation_in_binary_exponent
