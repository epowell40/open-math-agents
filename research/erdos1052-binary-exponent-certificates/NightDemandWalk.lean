import NightDemandExec

/-! Refined traversal: a proposed cutoff takes effect only after its proof condition succeeds. -/
namespace OMA.BinaryDemand
open OMA.BinarySearch (charge recognised)

def bases : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
def blockScreen (q : ℕ) := bases.all fun p => decide (¬p∣q ∨ p^(Nat.log p q)=q)

abbrev Hint := Option (ℕ × Requirements)
def adjust (A B r high : ℕ) (hint : Hint) :=
  match hint with
  | none => high
  | some (t,rs) => if stopAt A B r (t+1) rs then min high t else high

def walk (hints : ℕ → Hint) (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, used, _, a,b => if a=b then recognised (scale*used) else true
  | fuel+1, last,used,r,a,b =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    if ¬ B.Coprime (2*used) then true else
    if A=B then recognised (scale*used) else
    if A<B then true else
    let first := max (last+1) (B/(A-B))
    let high := adjust A B r (B*r/(A-B)) (hints used)
    (List.range (high+1-first)).all fun i =>
      let q := first+i
      if q%2=1 ∧ charge q≤r ∧ q.Coprime used ∧ blockScreen q=true then
        walk hints scale fuel q (used*q) (r-charge q) (A*q) (B*(q+1))
      else true

def check (hints : ℕ → Hint) (m : ℕ) := walk hints (2^m) (m+1) 1 1 (m+1) (2^(m+1)) (2^m+1)

end OMA.BinaryDemand
