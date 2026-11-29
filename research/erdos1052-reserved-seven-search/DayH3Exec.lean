import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Log

/-! Executable integer checks for the six-unit gap. Their connection to the
original mathematical question is proved in Gap69Core. -/

namespace OMA.H3Seven.Search
open scoped BigOperators

def core : Finset ℕ := {5,7,11,13,23,137,547}

def cost (p : ℕ) : ℕ :=
  if 243 ∣ p+1 then 5 else if 81 ∣ p+1 then 4 else if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2*(F.length+b)+4

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1+1)))) ++ [z.1],
    s.budget-z.2,s.num*(z.1+1),s.den*z.1⟩

def lowNum : ℕ := 4374*2^69

def lowDen : ℕ := 2188*(2^69+1)

def above (s : State) : Bool := decide (4374*s.den ≤ 2188*s.num)

def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget*lowNum*s.den/(lowNum*s.den-lowDen*s.num)+1)

def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget<k ∧ s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget))

def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def keep (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  (decide (547<q) || decide (q∉core)) && decide (q≠19) && !(properFactor q (factor q))

def massCut (s : State) : ℕ :=
  max s.cut (2188*s.num/(4374*s.den-2188*s.num))

def initial : State := ⟨13,[5,11,13],3,∏p∈core,(p+1),∏p∈core,p⟩

/-- An upper endpoint below the next possible Mersenne prime. The finite
table needs only proper divisors for the excluded exponents, and larger
exponents are covered by an elementary power bound. -/
def merList : List ℕ := [0,1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951,618970019642690137449562111,162259276829213363391578010288127,170141183460469231731687303715884105727]

def merLimit (x : ℕ) : List ℕ → ℕ → ℕ
  | [],bound => bound
  | p::ps,bound => merLimit x ps (if x<p then min bound (p-1) else bound)

def merFloor (x : ℕ) : ℕ := merLimit x merList (max x (2^127-1))

def unit : ℕ := 2^128

structure Offer where
  k : ℕ
  h : ℕ
  m : ℕ
  three : ℕ
  tickets : List (ℕ × ℕ)
  deriving Inhabited

def Offer.ticket (o : Offer) (p : ℕ) : ℕ := (o.tickets.lookup p).getD 0

def users (s : State) (p : ℕ) : Finset ℕ := s.free.toFinset.filter (fun q => q∣p+1)

def payment (s : State) (o : Offer) (p v : ℕ) : ℕ :=
  v*o.three + ∑ q∈users s p, o.ticket q

def pool (s : State) (o : Offer) : ℕ := s.budget*o.three + ∑ q∈s.free.toFinset, o.ticket q

/-- A prime successor has the form 2*j*q-1. A proper divisor rules out j
and improves the bound on every descendant of q, including at a tree root. -/
def excludedStep (q j : ℕ) : Bool :=
  let n := 2*j*q-1
  properFactor n (Nat.gcd n 6541380665835015)

def firstStep (q j : ℕ) : ℕ → ℕ
  | 0 => j
  | d+1 => if excludedStep q j then firstStep q (j+1) d else j

def scale (q : ℕ) := firstStep q 1 7

def paidPrice (p credit : ℕ) : Prop :=
  unit*((scale p*p-1)+(p+1))≤(p+1)*(scale p*p-1)*credit

instance (p credit : ℕ) : Decidable (paidPrice p credit) := inferInstanceAs (Decidable (_ ≤ _))

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (paidPrice z.1 (payment s o z.1 z.2))

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+3*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

/-- Check outputs while they are generated, without constructing the lists of
all shifted primes and advanced states. The membership theorem relates it
directly to the original exhaustive enumeration. -/
def testDoubles (cap : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | u,t+1 => if cap<u then true else test u && testDoubles cap test (2*u) t

def testAbove (x K u : ℕ) (test : ℕ → Bool) : Bool :=
  if K+1<u then true
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    testDoubles (K+1) test (2^j*u) (K+2)

def testProducts (test : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [],_,a => test a
  | s::ss,cap,a => testProducts test ss cap a &&
      (s==0 || decide (cap<s) || testProducts test ss (cap/s) (s*a))

def testShifts (F : List ℕ) (b x K : ℕ) (test : ℕ×ℕ → Bool) : Bool :=
  testProducts (fun d => (List.range (b+1)).all (fun v =>
    testAbove x K (2*3^v*d) (fun y => test (y-1,v)))) F.reverse ((K+1)/2) 1

def isSeed (q : ℕ) : Bool := decide (q%2097152=1 ∧ q%3=2)

def testBranches (factor : ℕ → ℕ) (s : State) (k : ℕ) (test : State → Bool) : Bool :=
  testShifts s.free s.budget (massCut s) k fun z => !keep factor s z.1 || (!isSeed z.1 && (decide (s.budget≤z.2) || test (advance s z)))

def testOffer (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m ≤ merFloor o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
    testShifts s.free s.budget o.k o.h (auditRow factor s o)

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && testBranches factor s k (smartWalk factor pick stop d)
    | some o => testOffer factor s o && testBranches factor s o.k (smartWalk factor pick stop d)

/-- Recover the complete search state after an increasing prefix of extra primes. -/
def pathFrom : State → List ℕ → State
  | s,[] => s
  | s,p::ps => pathFrom (advance s (p,cost p)) ps

/-- Evidence obtained by closing a finite tree under the checked arithmetic step. -/
def Certified (s : State) : Prop := ∀ good : State → Prop,
    (∀ factor pick stop d t, (∀ r, stop r=true → good r) →
      smartWalk factor pick stop d t=true → good t) → good s

theorem certified_walk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool)
    (stored : ∀ t,stop t=true → Certified t) (d : ℕ) (s : State)
    (pass : smartWalk factor pick stop d s=true) : Certified s := by
  intro good close
  exact close factor pick stop d s (fun t hit => stored t hit good close) pass

end OMA.H3Seven.Search

#print axioms OMA.H3Seven.Search.certified_walk
