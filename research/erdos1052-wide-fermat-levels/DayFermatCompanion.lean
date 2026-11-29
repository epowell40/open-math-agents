import DaySparseUniversalEven

/-! A proper large exceptional Fermat factor forces a second factor in a
different residue class. The odd geometric sum argument also handles
possible repeated prime factors of a Fermat number. -/
namespace OMA.FermatPaths

private theorem odd_quotient (u k : ℕ) (odd : Odd (u+1)) :
    ∃w : ℕ,Odd w ∧ (u+1)^(2*k+1)=u*w+1 := by
  induction k with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ k ih =>
    obtain ⟨w,wo,eq⟩ := ih
    refine ⟨w*(u+1)^2+(u+1+1),?_,?_⟩
    · exact (wo.mul odd.pow).add_even (by obtain ⟨v,hv⟩ := odd; exact ⟨v+1,by omega⟩)
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,eq]
      ring

theorem odd_power_at_one_more_than_two_power {z v N : ℕ} (oddZ : Odd z) (oddV : Odd v)
    (form : z^v=2^N+1) : z=2^N+1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero oddZ.pos.ne'
  obtain ⟨k,hk⟩ := oddV
  obtain ⟨w,wo,eq⟩ := odd_quotient u k oddZ
  rw [hk] at form
  have product : u*w=2^N := Nat.add_right_cancel (eq.symm.trans form)
  have dv : w∣2^N := product ▸ dvd_mul_left w u
  have one := Nat.eq_one_of_dvd_coprimes (wo.coprime_two_right.pow_right N) (dvd_refl w) dv
  rw [one,Nat.mul_one] at product
  omega

theorem fermat_companion {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (proper : z≠Nat.fermatNumber t) :
    ∃q∈n.primeFactors,q≠z ∧ q∣Nat.fermatNumber t ∧ q%3=1 ∧ 3*2^(t+2)∣q-1 := by
  letI : Fact z.Prime := ⟨zp⟩
  let F := Nat.fermatNumber t
  have de : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have modF : F%3=2 := by
    obtain ⟨j,hj⟩ := de
    dsimp [F,Nat.fermatNumber]
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have oddF := residue_prime_odd zp (singleton_fermat_factor h only zp large tl level).2 modF
    (fun q qp rq hit => singleton_fermat_residue h only zp large tl level qp rq hit)
  obtain ⟨w,split⟩ := pow_padicValNat_dvd (p:=z) (n:=F)
  have notw : ¬z∣w := by
    rintro ⟨v,hv⟩
    apply pow_succ_padicValNat_not_dvd (p:=z) (show F≠0 by omega)
    exact ⟨v,by nth_rw 1 [split]; rw [hv,pow_succ]; ring⟩
  have nontriv : w≠1 := by
    rintro rfl
    rw [Nat.mul_one] at split
    exact proper (odd_power_at_one_more_than_two_power (zp.odd_of_ne_two (by omega)) oddF split.symm)
  obtain ⟨q,qp,qw⟩ := Nat.exists_prime_and_dvd nontriv
  have wF : w∣F := ⟨z^(padicValNat z F),by nth_rw 1 [split]; ring⟩
  have qF := qw.trans wF
  have diff : q≠z := fun eq => notw (eq ▸ qw)
  have res2 : q%3≠2 := fun e => diff (singleton_fermat_residue h only zp large tl level qp e qF)
  have res0 : q%3≠0 := fun e => by have := (Nat.dvd_of_mod_eq_zero e).trans qF; omega
  have res : q%3=1 := by omega
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp qF
  have gt : 2<q := by have := qp.two_le; omega
  have two : 2^(t+2)∣q-1 := ⟨k,by rw [form]; simp [Nat.mul_comm]⟩
  have cop : Nat.Coprime 3 (2^(t+2)) := (by decide : Nat.Coprime 3 2).pow_right _
  exact ⟨q,fermat_member h level qp gt qF,diff,qF,res,cop.mul_dvd_of_dvd_of_dvd (by omega) two⟩

end OMA.FermatPaths
#print axioms OMA.FermatPaths.odd_power_at_one_more_than_two_power
#print axioms OMA.FermatPaths.fermat_companion
