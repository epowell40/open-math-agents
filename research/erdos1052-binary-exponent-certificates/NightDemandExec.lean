import NightProfileExec
import NightBinaryExec
import Mathlib.Data.Nat.Log

/-! Numerical bounds from prime powers dividing the reduced denominator. -/
namespace OMA.BinaryDemand
open OMA.ProfileCheck (primeTest)
abbrev Requirements := List (ℕ × ℕ)

def goodRequirements (B : ℕ) (rs : Requirements) : Bool :=
  decide ((rs.map Prod.fst).Nodup) &&
  rs.all (fun z => primeTest z.1 && decide (0<z.2 ∧ z.1^z.2 ∣ B))

def lowerPower (x : ℕ) (z : ℕ×ℕ) := z.1^(max z.2 (Nat.clog z.1 x))
def weightD (x : ℕ) (rs : Requirements) := (rs.map (lowerPower x)).prod
def weightN (x : ℕ) (rs : Requirements) := (rs.map (fun z => lowerPower x z+1)).prod

def stopAt (A B r x : ℕ) (rs : Requirements) : Bool :=
  goodRequirements B rs &&
    decide (r<rs.length ∨ B*(x+(r-rs.length))*weightN x rs < A*x*weightD x rs)

end OMA.BinaryDemand
