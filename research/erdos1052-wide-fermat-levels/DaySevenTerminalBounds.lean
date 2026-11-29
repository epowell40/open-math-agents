import DaySparseUniversalEven
import DayNineteenMultiplier
import DayDeeper23

namespace OMA.FermatPaths

def terminalPower : ℕ → ℕ
  | 21 => 10
  | 22 => 10
  | 23 => 11
  | 26 => 5
  | 28 => 8
  | 29 => 10
  | 40 => 4
  | _ => 0

theorem seven_terminal_bounds {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (idx : t∈listed) (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) :
    ∃q∈n.primeFactors,(2^(terminalPower t+1)+1)*z≤q ∧ 2^(terminalPower t+1)∣q-1 := by
  have C := selected_case h idx level only
  have choices := seven_possibilities h idx level only
  have prim := Nat.prime_of_mem_primeFactors C.member_z
  simp only [possibilities,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at choices
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact large_terminal_prime (j:=10) h only prim C.large (by decide) level (by decide) (by decide)
      (Power21.multiplicity h level only)
  · exact large_terminal_prime (j:=10) h only prim C.large (by decide) level (by decide) (by decide)
      (Power22.multiplicity h level only)
  · exact large_terminal_prime (j:=11) h only prim C.large (by decide) level (by decide) (by decide)
      (Power23.multiple2048 h level only)
  · exact large_terminal_prime (j:=5) h only prim C.large (by decide) level (by decide) (by decide)
      (Power26.multiplicity h level only)
  · exact large_terminal_prime (j:=8) h only prim C.large (by decide) level (by decide) (by decide)
      (Power28.multiplicity h level only)
  · exact large_terminal_prime (j:=10) h only prim C.large (by decide) level (by decide) (by decide)
      (Power29.multiplicity h level only)
  · exact large_terminal_prime (j:=4) h only prim C.large (by decide) level (by decide) (by decide)
      (Power40.multiplicity h level only)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.seven_terminal_bounds
