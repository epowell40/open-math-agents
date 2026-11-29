import DayNamedOddDivisors
import DaySixteenDenominator

/-! Apply the power and multiplier certificates to actual unitary perfect numbers. -/
namespace OMA.FermatPaths.NamedDivisors
open Finset DenominatorBound
open OMA.GrahamVariable

theorem actual_case {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 5<z) (rep : z^2∣n) (four : 4∣padicValNat 2 n)
    (high : 8≤padicValNat 2 n) : Case n z := by
  have upper : 8≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  exact ⟨named_case h only zp (by omega) rep four,small_residue_prime h only zp zg rep upper⟩

theorem actual2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 17)
    (rep : 17^2∣n) (lv : padicValNat 2 n%(2*2^2)=2^2) :
    148≤padicValNat 2 n ∧ 512∣n.factorization 17 ∧ ∀d∈blocked2,¬d∣padicValNat 2 n := by
  have prime : Nat.Prime 17 := by norm_num
  have off := not_four_or_eight h only prime (by decide) rep
  have out := not_sixteen h only prime (by decide) rep
  have l : padicValNat 2 n%8=4 := lv
  have C := actual_case h only prime (by decide) rep (by omega) (by omega)
  have excluded (d : ℕ) (idx : d∈blocked2) := omit2 C lv idx
  refine ⟨?_,NamedMultiplicity.bound17 C.toCase,excluded⟩
  by_contra! too
  have table : ∀i : Fin 148,i.val%8=4 → i.val=4 ∨ ∃d∈blocked2,d∣i.val := by decide +kernel
  rcases table ⟨padicValNat 2 n,too⟩ l with eq|⟨d,idx,hit⟩
  · exact off.1 eq
  · exact excluded d idx hit

theorem actual3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 257)
    (rep : 257^2∣n) (lv : padicValNat 2 n%(2*2^3)=2^3) :
    488≤padicValNat 2 n ∧ 1024∣n.factorization 257 ∧ ∀d∈blocked3,¬d∣padicValNat 2 n := by
  have prime : Nat.Prime 257 := by norm_num
  have off := not_four_or_eight h only prime (by decide) rep
  have out := not_sixteen h only prime (by decide) rep
  have l : padicValNat 2 n%16=8 := lv
  have C := actual_case h only prime (by decide) rep (by omega) (by omega)
  have excluded (d : ℕ) (idx : d∈blocked3) := omit3 C lv idx
  refine ⟨?_,NamedMultiplicity.bound257 C.toCase,excluded⟩
  by_contra! too
  have table : ∀i : Fin 488,i.val%16=8 → i.val=8 ∨ ∃d∈blocked3,d∣i.val := by decide +kernel
  rcases table ⟨padicValNat 2 n,too⟩ l with eq|⟨d,idx,hit⟩
  · exact off.2 eq
  · exact excluded d idx hit

theorem actual4 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 65537)
    (rep : 65537^2∣n) (lv : padicValNat 2 n%(2*2^4)=2^4) :
    592≤padicValNat 2 n ∧ 8192∣n.factorization 65537 ∧ ∀d∈blocked4,¬d∣padicValNat 2 n := by
  have prime : Nat.Prime 65537 := OMA.SparsePowerPrimes.p65537
  have off := not_four_or_eight h only prime (by decide) rep
  have out := not_sixteen h only prime (by decide) rep
  have l : padicValNat 2 n%32=16 := lv
  have C := actual_case h only prime (by decide) rep (by omega) (by omega)
  have excluded (d : ℕ) (idx : d∈blocked4) := omit4 C lv idx
  refine ⟨?_,NamedMultiplicity.bound65537 C.toCase,excluded⟩
  by_contra! too
  have table : ∀i : Fin 592,i.val%32=16 → i.val=16 ∨ ∃d∈blocked4,d∣i.val := by decide +kernel
  rcases table ⟨padicValNat 2 n,too⟩ l with eq|⟨d,idx,hit⟩
  · exact out eq
  · exact excluded d idx hit

theorem final_alternatives {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (rep : z^2∣n) (four : 4∣padicValNat 2 n) :
    ((z=17 ∧ 148≤padicValNat 2 n ∧ 512∣n.factorization z) ∨
     (z=257 ∧ 488≤padicValNat 2 n ∧ 1024∣n.factorization z) ∨
     (z=65537 ∧ 592≤padicValNat 2 n ∧ 8192∣n.factorization z)) ∨
     (1048576∣padicValNat 2 n ∧ (z=5 ∨ z=167772161 ∨ 4485296422913≤z)) := by
  rcases (singleton_alternatives h only zp zg rep four).2 with low|hi
  · rcases low with ⟨lv,rfl⟩|⟨lv,rfl⟩|⟨lv,rfl⟩
    · have a := actual2 h only rep lv
      exact Or.inl (Or.inl ⟨rfl,a.1,a.2.1⟩)
    · have a := actual3 h only rep lv
      exact Or.inl (Or.inr (Or.inl ⟨rfl,a.1,a.2.1⟩))
    · have a := actual4 h only rep lv
      exact Or.inl (Or.inr (Or.inr ⟨rfl,a.1,a.2.1⟩))
  · exact Or.inr hi
end OMA.FermatPaths.NamedDivisors
#print axioms OMA.FermatPaths.NamedDivisors.actual2
#print axioms OMA.FermatPaths.NamedDivisors.actual3
#print axioms OMA.FermatPaths.NamedDivisors.actual4
#print axioms OMA.FermatPaths.NamedDivisors.final_alternatives
