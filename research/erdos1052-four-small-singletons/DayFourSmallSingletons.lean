import DayEightySevenLevels
import DayAllFermatSingletons
import DayTwentyNamedCut

/-! The only possible sole repeated odd primes above five and below
4,485,296,422,913 when the binary exponent is divisible by four. -/
namespace OMA.GrahamVariable
open Finset
open OMA.FermatPaths OMA.FermatPaths.Classification OMA.FiveTrials
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

theorem level_two_all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z) (zg : 3<z)
    (level : padicValNat 2 n%(2*2^2)=2^2) : z=17 ∧ Even (n.factorization z) := by
  have mem := fermat_member h level (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel)
  have ne3 : 3≠z := by omega
  have no : ¬3^2∣component n 17 := fun d => ne3 (only 3 Nat.prime_three (by decide) (square h mem Nat.prime_three (by decide) d))
  have eq : z=17 := by
    by_contra bad
    have simple := simple_at h only mem (by decide : 2<17) (Ne.symm bad)
    exact no (by rw [simple]; decide)
  subst z
  refine ⟨rfl,?_⟩
  rcases Nat.even_or_odd (n.factorization 17) with even|odd
  · exact even
  · exact (no ((by decide : 3^2∣17+1).trans (preserved_shift odd))).elim

theorem small_pairs_at_level {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 5<z) (rep : z^2∣n) (tl : 2≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    ((t,z)∈({(2,17),(3,257),(4,65537),(23,167772161)} : Finset (ℕ×ℕ)) ∨ 4485296422913≤z)
      ∧ Even (n.factorization z) := by
  by_cases two : t=2
  · subst t
    obtain ⟨eq,even⟩ := level_two_all h only (by omega) level
    exact ⟨Or.inl (by simp [eq]),even⟩
  obtain ⟨zf,res,_,floor,even,unique,_⟩ := all_fermat_singletons h only zp zg rep (by omega) level
  refine ⟨?_,even⟩
  by_cases t3 : t=3
  · subst t
    have eq := unique 257 (by norm_num) (by decide) (by decide +kernel)
    exact Or.inl (by rw [←eq]; decide)
  by_cases t4 : t=4
  · subst t
    have eq := unique 65537 OMA.SparsePowerPrimes.p65537 (by decide) (Nat.dvd_refl 65537)
    exact Or.inl (by rw [←eq]; decide)
  by_cases low : t≤19
  · obtain ⟨p,q,pp,qp,pg,qg,ne,pd,qd⟩ := fifteen_consecutive h (by omega) low level
    exact (ne ((only p pp pg pd).trans (only q qp qg qd).symm)).elim
  by_cases high : 41≤t
  · have large := Nat.pow_le_pow_right (n:=2) (by decide) (show 43≤t+2 by omega)
    exact Or.inr (by omega)
  by_cases inTable : t∈allLevels
  · have pair := surviving_pair h inTable level only
    have vals : ∀a∈survivors, a=(23,167772161) ∨ 4485296422913≤a.2 := by decide +kernel
    rcases vals (t,z) pair with eq|big
    · exact Or.inl (by rw [eq]; decide)
    · exact Or.inr big
  have outside : t∈({20,24,33,34,35} : Finset ℕ) := by
    have mid : t∈Finset.Icc 20 40 := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (show ∀v∈Finset.Icc 20 40, v∉allLevels → v∈({20,24,33,34,35}:Finset ℕ) by decide +kernel) t mid inTable
  simp only [Finset.mem_insert,Finset.mem_singleton] at outside
  rcases outside with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Batch.f20_large zp res zf).le
  · apply Or.inr
    by_contra! small
    exact excludes_factor (by decide : 24∈five) Batch.covered24 zp res (small.le.trans (by decide)) zf
  · apply Or.inr
    by_contra! small
    exact excludes_factor (by decide : 33∈five) Batch.covered33 zp res (small.le.trans (by decide)) zf
  · apply Or.inr
    by_contra! small
    exact excludes_factor (by decide : 34∈five) Batch.covered34 zp res (small.le.trans (by decide)) zf
  · apply Or.inr
    by_contra! small
    exact excludes_factor (by decide : 35∈five) Batch.covered35 zp res (small.le.trans (by decide)) zf

theorem four_possible_below {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 5<z) (rep : z^2∣n) (four : 4∣padicValNat 2 n) :
    (z∈({17,257,65537,167772161}:Finset ℕ) ∨ 4485296422913≤z) ∧ Even (n.factorization z) := by
  have mpos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (two_member h))
  rw [Nat.factorization_def n Nat.prime_two] at mpos
  obtain ⟨t,b,odd,val⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=padicValNat 2 n) mpos.ne' 2 (by decide)
  have level : padicValNat 2 n%(2*2^t)=2^t := by
    rw [val,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have tl : 2≤t := by
    by_contra! low
    interval_cases t <;> norm_num at level <;> omega
  obtain ⟨result,even⟩ := small_pairs_at_level h only zp zg rep tl level
  refine ⟨?_,even⟩
  rcases result with mem|big
  · apply Or.inl
    exact (show ∀a∈({(2,17),(3,257),(4,65537),(23,167772161)}:Finset (ℕ×ℕ)), a.2∈({17,257,65537,167772161}:Finset ℕ) by decide +kernel) (t,z) mem
  · exact Or.inr big

end OMA.GrahamVariable
#print axioms OMA.GrahamVariable.four_possible_below
