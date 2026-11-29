import DaySparseMultiplierParity

/-! Common prime factors of the binary exponent and its unitary component
must repeat in the original number. In the large singleton case the
greatest common divisor is an explicit square. -/
namespace OMA.FermatPaths

theorem binary_valuation_lift {q m : ℕ} (qp : q.Prime) (gt : 2<q)
    (hit : q∣2^m+1) : padicValNat q m < padicValNat q (2^m+1) := by
  letI : Fact q.Prime := ⟨qp⟩
  let v := padicValNat q m
  obtain ⟨b,form⟩ := pow_padicValNat_dvd (p:=q) (n:=m)
  have eq : m=b*q^v := form.trans (Nat.mul_comm _ _)
  have zero : (((2^m+1:ℕ):ZMod q))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  rw [eq,pow_mul,ZMod.pow_card_pow] at zero
  have base : q∣2^b+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  have nonzero : ¬q∣2^b := fun d => (not_lt_of_ge (Nat.le_of_dvd (by decide) (qp.dvd_of_dvd_pow d))) gt
  have lift := padicValNat.pow_add_pow (p:=q) (x:=2^b) (y:=1)
    (qp.odd_of_ne_two (by omega)) base nonzero (show Odd (q^v) from (qp.odd_of_ne_two (by omega)).pow)
  have add : padicValNat q (2^m+1)=padicValNat q (2^b+1)+v := by
    simpa only [one_pow,←pow_mul,←eq,padicValNat.prime_pow] using lift
  have positive : 1≤padicValNat q (2^b+1) := (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using base)
  change v<_
  omega

theorem binary_gcd_prime_repeats {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (factor : q∣Nat.gcd (padicValNat 2 n) (2^(padicValNat 2 n)+1)) :
    2<q ∧ q^2∣n := by
  let m := padicValNat 2 n
  have two := two_member h
  have pos : 0 < m := by
    change 0<padicValNat 2 n
    rw [←Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors two)
  have qm : q∣m := factor.trans (Nat.gcd_dvd_left _ _)
  have qa : q∣2^m+1 := factor.trans (Nat.gcd_dvd_right _ _)
  have gt : 2<q := by
    have lower := qp.two_le
    by_contra! small
    have e : q=2 := by omega
    have twoP := dvd_pow_self 2 pos.ne'
    rw [e] at qa
    omega
  letI : Fact q.Prime := ⟨qp⟩
  have lifted := binary_valuation_lift qp gt qa
  have one : 1≤padicValNat q m := (padicValNat_dvd_iff_le pos.ne').mp (by simpa using qm)
  have sq : q^2∣2^m+1 := (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  apply And.intro gt
  apply ((cop_two qp gt).pow_left 2).dvd_of_dvd_mul_left
  apply dvd_trans _ (component_dvd h two)
  simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using sq

theorem binary_gcd_singleton {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (gt : 2<z) (hit : z∣2^(padicValNat 2 n)+1) :
    Nat.gcd (padicValNat 2 n) (2^(padicValNat 2 n)+1) = z^(padicValNat z (padicValNat 2 n)) := by
  letI : Fact z.Prime := ⟨zp⟩
  let m := padicValNat 2 n
  let g := Nat.gcd m (2^m+1)
  have mn : m≠0 := by
    intro eq
    change z∣2^m+1 at hit
    rw [eq] at hit
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide) hit)) gt
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (n:=g) (by dsimp [g]; positivity)
    (p:=z) (fun qp d => by obtain ⟨big,square⟩ := binary_gcd_prime_repeats h qp d; exact only _ qp big square)
  have gm : g∣m := Nat.gcd_dvd_left _ _
  have lo := binary_valuation_lift zp gt hit
  have dv : z^(padicValNat z m)∣g := Nat.dvd_gcd pow_padicValNat_dvd
    ((padicValNat_dvd_iff_le (by positivity)).mpr (Nat.le_of_lt lo))
  apply Nat.dvd_antisymm _ dv
  rw [pure] at gm ⊢
  exact pow_dvd_pow z ((padicValNat_dvd_iff_le mn).mp gm)

theorem binary_gcd_square {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (large : 2100≤z) (tl : 4≤t) (level : padicValNat 2 n%(2*2^t)=2^t) :
    IsSquare (Nat.gcd (padicValNat 2 n) (2^(padicValNat 2 n)+1)) := by
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have base := Nat.pow_le_pow_right (n:=2) (by decide) tl
  have za := (sparse_single h only zp large (by omega)).1
  rw [binary_gcd_singleton h only zp (by omega) za]
  obtain ⟨v,ev⟩ := valuation_in_binary_exponent h only zp large tl level
  exact ⟨z^v,by rw [ev,pow_add]⟩

end OMA.FermatPaths
#print axioms OMA.FermatPaths.binary_valuation_lift
#print axioms OMA.FermatPaths.binary_gcd_prime_repeats
#print axioms OMA.FermatPaths.binary_gcd_singleton
#print axioms OMA.FermatPaths.binary_gcd_square
