import Mathlib.Data.Nat.Basic

/-! An integer search for coprime odd prime-power blocks at a given exponent of two. -/
namespace OMA.BinarySearch

def charge (q : ℕ) := if (q+1)%16=0 then 4 else if (q+1)%8=0 then 3 else if (q+1)%4=0 then 2 else 1
def recognised (n : ℕ) := decide (n=6 ∨ n=60 ∨ n=90 ∨ n=87360 ∨ n=146361946186458562560000)

def walk (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, used, _, a,b => if a=b then recognised (scale*used) else true
  | fuel+1, last,used,r,a,b =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    if ¬ B.Coprime (2*used) then true else
    if A=B then recognised (scale*used) else
    if A<B then true else
    let first := max (last+1) (B/(A-B))
    let high := B*r/(A-B)
    (List.range (high+1-first)).all fun i =>
      let q := first+i
      if q%2=1 ∧ charge q≤r ∧ q.Coprime used then
        walk scale fuel q (used*q) (r-charge q) (A*q) (B*(q+1))
      else true

def check (m : ℕ) := walk (2^m) (m+1) 1 1 (m+1) (2^(m+1)) (2^m+1)

end OMA.BinarySearch
