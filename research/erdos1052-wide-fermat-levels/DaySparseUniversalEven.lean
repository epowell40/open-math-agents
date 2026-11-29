import DaySparseTerminal

/-! The five-chain also forces the exceptional odd prime to have even
multiplicity at every sufficiently large binary exponent. -/
namespace OMA.FermatPaths

theorem sparse_even_multiplicity {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (high : 9<padicValNat 2 n) :
    Even (n.factorization z) := by
  obtain ⟨factor,res⟩ := sparse_single h only zp large high
  have zm := member h (two_member h) zp (by omega : 2<z)
    (by simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using factor)
  have five := (singleton_five_chain h only zp large high).1
  have fm : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,h.2.ne'⟩
  have f5 := simple_at h only fm (by decide) (by omega)
  rcases Nat.even_or_odd (n.factorization z) with yes|odd
  · exact yes
  have small : 3∣z+1 := by omega
  have shift : z+1∣z^(n.factorization z)+1 := by simpa using odd.nat_add_dvd_pow_add_pow z 1
  have three : 3∣component n z := by simpa only [component,Nat.add_comm] using small.trans shift
  have square := collision h fm zm (by omega) Nat.prime_three (by decide)
    (show 3∣component n 5 by rw [f5]; decide) three
  exact False.elim (by have := only 3 Nat.prime_three (by decide) square; omega)

theorem universal_larger_prime {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃q∈n.primeFactors,5*z≤q ∧ 4∣q-1 := by
  have h16 := Nat.pow_le_pow_right (n:=2) (by decide) tl
  have lower := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at lower
  have even := sparse_even_multiplicity h only zp large (by omega)
  exact large_terminal_prime (j:=1) h only zp large tl level (by decide) (by omega)
    (even_iff_two_dvd.mp even)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.sparse_even_multiplicity
#print axioms OMA.FermatPaths.universal_larger_prime
