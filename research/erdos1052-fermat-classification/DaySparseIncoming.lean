import DaySparseMultiplierParity

/-! An even multiplicity in the number and an odd multiplicity in the
binary component force a second source for the large repeated prime. -/
namespace OMA.FermatPaths
open Finset

theorem incoming_odd_component {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (evenZ : Even (n.factorization z)) :
    ∃p∈n.primeFactors,p≠2 ∧ p≠z ∧ z∣p+1 := by
  letI : Fact z.Prime := ⟨zp⟩
  have ztwo : ¬z∣2 := fun e => (not_lt_of_ge (Nat.le_of_dvd (by decide) e)) (by omega)
  obtain ⟨_,zm⟩ := singleton_fermat_factor h only zp large tl level
  obtain ⟨k,_,meq⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
  have de : 2∣padicValNat 2 n := by
    rw [meq,one_mul]
    exact (dvd_pow_self 2 (by omega : t≠0)).trans (dvd_mul_right _ _)
  have modA : (2^(padicValNat 2 n)+1)%3=2 := by
    obtain ⟨j,hj⟩ := de
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have oddA := residue_prime_odd zp zm modA (fun q qp rq hit => singleton_binary_residue h only zp large tl level qp rq hit)
  have odd2 : Odd (padicValNat z (component n 2)) := by
    simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using oddA
  by_contra! missing
  let R := n.primeFactors.erase 2
  have clear : ¬z∣∏p∈R,component n p := by
    intro all
    obtain ⟨p,hp,hit⟩ := (zp.prime.dvd_finsetProd_iff (fun p : ℕ => component n p)).mp all
    obtain ⟨ne2,mem⟩ := Finset.mem_erase.mp hp
    by_cases eq : p=z
    · subst p
      have pos := zp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      have dv := dvd_pow_self z (by omega : n.factorization z≠0)
      unfold component at hit
      have one := (Nat.dvd_add_left dv).mp hit
      exact zp.ne_one (Nat.dvd_one.mp one)
    · have gt : 2<p := by have := (Nat.prime_of_mem_primeFactors mem).two_le; omega
      exact missing p mem ne2 eq (by rwa [simple_at h only mem gt eq] at hit)
  have prod : component n 2*(∏p∈R,component n p)=2*n :=
    (Finset.mul_prod_erase n.primeFactors (component n) (two_member h)).trans
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
  have pos2 : component n 2≠0 := (Nat.add_pos_left Nat.zero_lt_one _).ne'
  have posR : (∏p∈R,component n p)≠0 := by
    apply Nat.ne_of_gt
    exact Finset.prod_pos (fun p _ => by dsimp [component]; omega)
  have equality := congrArg (padicValNat z) prod
  rw [padicValNat.mul pos2 posR,padicValNat.eq_zero_of_not_dvd clear,add_zero,
    padicValNat.mul (by decide) h.2.ne',padicValNat.eq_zero_of_not_dvd ztwo,zero_add] at equality
  rw [equality,←Nat.factorization_def n zp] at odd2
  exact (Nat.not_even_iff_odd.mpr odd2) evenZ

theorem larger_supplier {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (evenZ : Even (n.factorization z)) :
    ∃p∈n.primeFactors, ∃k : ℕ,4≤k ∧ p+1=z*k := by
  obtain ⟨p,mem,ne2,_,k,hk⟩ := incoming_odd_component h only zp large tl level evenZ
  have pp := Nat.prime_of_mem_primeFactors mem
  have podd := Nat.odd_iff.mp (pp.odd_of_ne_two ne2)
  have zodd := Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  have zm := (singleton_fermat_factor h only zp large tl level).2
  have pe : 2<p := by have := pp.two_le; omega
  have zpLe : z≤p+1 := Nat.le_of_dvd (by omega) ⟨k,hk⟩
  have p3 : p%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  refine ⟨p,mem,k,?_,hk⟩
  by_contra! lt
  interval_cases k <;> omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.incoming_odd_component
#print axioms OMA.FermatPaths.larger_supplier
