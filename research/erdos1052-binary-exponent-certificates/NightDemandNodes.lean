import NightRequiredPowers

/-! Literal arithmetic steps for large binary-exponent proof trees. -/
namespace OMA.BinaryDemand
open OMA.BinarySearch (charge recognised)

structure State where
  last : ℕ
  used : ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
deriving DecidableEq

def mixed (q d : ℕ) := decide (1<d ∧ d<q ∧ d∣q ∧ d.Coprime (q/d))

def successor (s : State) (q : ℕ) : State :=
  let a := s.num*q
  let b := s.den*(q+1)
  let g := a.gcd b
  ⟨q,s.used*q,s.budget-charge q,a/g,b/g⟩

inductive Keys where
  | empty
  | single (q : ℕ)
  | branch (pivot : ℕ) (left right : Keys)

def Keys.has : Keys → ℕ → Bool
  | .empty, _ => false
  | .single q, n => decide (n=q)
  | .branch p l r, n => if n<p then l.has n else r.has n

def Keys.Filled (f : ℕ → Prop) : Keys → Prop
  | .empty => True
  | .single q => f q
  | .branch _ l r => l.Filled f ∧ r.Filled f

theorem Keys.get {f : ℕ → Prop} {t : Keys} (all : t.Filled f) {q : ℕ} (yes : t.has q=true) : f q := by
  induction t with
  | empty => contradiction
  | single v =>
    have eq : q=v := of_decide_eq_true yes
    exact eq ▸ all
  | branch p l r il ir =>
    by_cases left : q<p
    · exact il all.1 (by simpa [Keys.has,left] using yes)
    · exact ir all.2 (by simpa [Keys.has,left] using yes)

def checkedStep (scale : ℕ) (s : State) (proposal : Hint) (factor : ℕ → ℕ) (kids : Keys) : Bool :=
  let A := s.num
  let B := s.den
  if ¬B.Coprime (2*s.used) then true else
  if A=B then recognised (scale*s.used) else
  if A<B then true else
  let first := max (s.last+1) (B/(A-B))
  (options A B s.budget first (B*s.budget/(A-B)) proposal).all fun q =>
    if q%2=1 ∧ charge q≤s.budget ∧ q.Coprime s.used ∧ blockScreen q=true ∧ mixed q (factor q)=false then
      kids.has q
    else true

def Covered (scale : ℕ) (s : State) : Prop := ∀ good : State → Prop,
  (∀ t hint fac children, checkedStep scale t hint fac children=true →
    (∀q,children.has q=true → good (successor t q)) → good t) → good s

theorem node {scale : ℕ} (s : State) (hint : Hint) (fac : ℕ → ℕ) (children : Keys)
    (pass : checkedStep scale s hint fac children=true)
    (saved : children.Filled (fun q => Covered scale (successor s q))) : Covered scale s :=
  fun good step => step s hint fac children pass (fun _ mem=>(Keys.get saved mem) good step)

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.node
