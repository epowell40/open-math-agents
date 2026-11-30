import NightLargestExamples

/-! Small proper divisors independently rule out the Fermat levels 5 to 19.
The factor witnesses come from the FermatSearch table. -/
namespace OMA.LargestComponent

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let x := residue q t; x*x%q

private theorem residue_eq (q t : ℕ) : residue q t = 2^(2^t)%q := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    simp only [residue,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

private def witnesses : List ℕ := [641,274177,59649589127497217,1238926361552897,2424833,
  45592577,319489,114689,2710954639361,116928085873074369829035993834596371340386703423373313,
  1214251009,825753601,31065037602817,13631489,70525124609]

theorem excluded_fermat_levels {t : ℕ} (lo : 5≤t) (hi : t<20) : ¬(2^(2^t)+1).Prime := by
  let q := witnesses[t-5]!
  have tab : ∀ i : Fin 15, let d := witnesses[i.val]!
        1<d ∧ d<2^(min (2^(i.val+5)) 256) ∧ residue d (i.val+5)+1=d := by decide +kernel
  have off : t-5+5=t := by omega
  have data := tab ⟨t-5,by omega⟩
  change 1<q ∧ q<2^(min (2^(t-5+5)) 256) ∧ residue q (t-5+5)+1=q at data
  rw [off,residue_eq] at data
  obtain ⟨ql,qs,rem⟩ := data
  have small := Nat.pow_le_pow_right (by decide : 0<2) (min_le_left (2^t) 256)
  have dvd : q∣2^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<q),rem,Nat.mod_self]
  intro prime
  rcases (Nat.dvd_prime prime).mp dvd with one|whole <;> omega

theorem large_simple_top {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (high : 16<n.factorization 2) (simple : ¬repeatedTop n) :
    (∃t, 20≤t ∧ n.factorization 2=2^t ∧ (2^(2^t)+1).Prime) ∧
      10^600000<n := by
  let a := n.factorization 2
  have ah : 16<a := high
  obtain ⟨prime,one⟩ := simple_top h (by omega) simple
  change Nat.Prime (2^a+1) at prime
  obtain ⟨t,eq⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : a≠0) prime
  have lo : 5≤t := by
    by_contra! low
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤4)
    omega
  have pp : (2^(2^t)+1).Prime := eq ▸ prime
  have hi : 20≤t := by by_contra! low; exact excluded_fermat_levels lo low pp
  refine ⟨⟨t,hi,eq,pp⟩,?_⟩
  have bound := Nat.pow_le_pow_right (by decide : 0<2) hi
  have ab : 1000000≤a := by omega
  have evenPart : 2^a∣n := Nat.ordProj_dvd n 2
  have simpleExp : n.factorization (2^a+1)=1 := one
  have pPart : (2^a+1)∣n := Nat.dvd_of_factorization_pos (by omega)
  have cop : Nat.Coprime (2^a) (2^a+1) := by simp
  have prod := Nat.le_of_dvd h.2 (cop.mul_dvd_of_dvd_of_dvd evenPart pPart)
  have near : 2^(1000000*2) ≤ 2^(a*2) := Nat.pow_le_pow_right (by decide) (by omega)
  have dec : 10^600000 ≤ 2^2000000 := by
    calc
      10^600000 = (10^3)^200000 := by rw [←pow_mul]
      _ ≤ (2^10)^200000 := Nat.pow_le_pow_left (by decide) _
      _ = 2^2000000 := by rw [←pow_mul]
  have bigger : (2^a)^2 < 2^a*(2^a+1) := by
    rw [pow_two,Nat.mul_add,Nat.mul_one]
    exact Nat.lt_add_of_pos_right (by positivity)
  rw [pow_mul 2 a 2] at near
  exact lt_of_le_of_lt (dec.trans near) (bigger.trans_le prod)

end OMA.LargestComponent
#print axioms OMA.LargestComponent.excluded_fermat_levels
#print axioms OMA.LargestComponent.large_simple_top
