import DaySparsePowers

/-! A prime divisor forced by an odd divisor of the multiplicity of two. -/
namespace OMA.FermatPaths

theorem split_odd_multiplier {m t d : ℕ} (level : m%(2*2^t)=2^t) (oddD : Odd d)
    (divides : d∣m) : ∃k : ℕ, Odd k ∧ m=(d*2^t)*k := by
  let u := m/(2*2^t)
  have eq := Nat.mod_add_div m (2*2^t)
  rw [level] at eq
  have val : m=2^t*(2*u+1) := by
    calc
      _ = 2^t+(2*2^t)*u := eq.symm
      _ = _ := by ring
  have cop : d.Coprime (2^t) := (Nat.coprime_two_right.mpr oddD).pow_right t
  have fd := cop.dvd_of_dvd_mul_left (val ▸ divides)
  obtain ⟨k,hk⟩ := fd
  have oddV : Odd (2*u+1) := ⟨u,rfl⟩
  rw [hk] at oddV
  refine ⟨k,(Nat.odd_mul.mp oddV).2,?_⟩
  rw [val,hk]
  ring

theorem forbidden_multiplier {n z p t d : ℕ} (C : SingleCase n z)
    (level : padicValNat 2 n%(2*2^t)=2^t) (oddD : Odd d)
    (prime : p.Prime) (gt : 2<p) (absent : Absent z p)
    (hit : (iterSquare p (2^d) t+1)%p=0) : ¬d∣padicValNat 2 n := by
  intro divides
  obtain ⟨k,oddK,val⟩ := split_odd_multiplier level oddD divides
  have small : p∣(2^d)^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [iter_spec,Nat.mod_add_mod] using hit
  rw [←pow_mul] at small
  have large : p∣2^(padicValNat 2 n)+1 := by
    rw [val,pow_mul]
    exact small.trans (by simpa using oddK.nat_add_dvd_pow_add_pow (2^(d*2^t)) 1)
  apply absent C
  apply member C.perfect (two_member C.perfect) prime gt
  simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using large

end OMA.FermatPaths
#print axioms OMA.FermatPaths.split_odd_multiplier
#print axioms OMA.FermatPaths.forbidden_multiplier
