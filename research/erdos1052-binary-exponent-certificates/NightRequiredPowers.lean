import NightDemandWalk

/-! Enumerating required prime powers when they fill all remaining slots. -/
namespace OMA.BinaryDemand
open OMA.BinarySearch (charge recognised)

def powChoices (low high : ℕ) (rs : Requirements) : List ℕ :=
  rs.flatMap fun z => ((List.range (Nat.log z.1 high+1)).map fun j=>z.1^j).filter
    (fun q=>decide (low≤q ∧ q≤high))

def options (A B r low raw : ℕ) (hint : Hint) :=
  let high := adjust A B r raw hint
  let full := (List.range (high+1-low)).map (low+·)
  match hint with
  | none => full
  | some (_,rs) =>
    if goodRequirements B rs && decide (r≤rs.length) then powChoices low high rs else full

def key (used A B last r : ℕ) := (used*1000003+A*1000033+B*1000037+last*1000039+r)%18446744073709551557

def fullWalk (hints : ℕ → Hint) (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, used, _, a,b => if a=b then recognised (scale*used) else true
  | fuel+1, last,used,r,a,b =>
    let A := a / a.gcd b
    let B := b / a.gcd b
    if ¬ B.Coprime (2*used) then true else
    if A=B then recognised (scale*used) else
    if A<B then true else
    let first := max (last+1) (B/(A-B))
    (options A B r first (B*r/(A-B)) (hints (key used A B last r))).all fun q =>
      if q%2=1 ∧ charge q≤r ∧ q.Coprime used ∧ blockScreen q=true then
        fullWalk hints scale fuel q (used*q) (r-charge q) (A*q) (B*(q+1))
      else true

def fullCheck (hints : ℕ → Hint) (m : ℕ) := fullWalk hints (2^m) (m+1) 1 1 (m+1) (2^(m+1)) (2^m+1)

end OMA.BinaryDemand
