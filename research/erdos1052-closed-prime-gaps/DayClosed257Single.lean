import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Log


/-! The closed 257 case from the 13-present, 19-absent branch.
The parent formulation comes from @futurum-dev (PR 50485), adapting @aroth01.
The finite product-gap method follows @nocluetoday (PR 50413).
The certificate tables share repeated integer weights. The kernel checks all
the proposed weights, divisors and searches against the correctness theorem. -/
set_option Elab.async false


namespace OMA.Closed257Single.Search
open scoped BigOperators

def core : Finset ℕ := {5,7,11,13,23,43,137,257,547}

def cost (p : ℕ) : ℕ :=
  if 81 ∣ p+1 then 4 else if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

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

def initial : State := ⟨13,[5,13],2,∏p∈core,(p+1),∏p∈core,p⟩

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

def testBranches (factor : ℕ → ℕ) (s : State) (k : ℕ) (test : State → Bool) : Bool :=
  testShifts s.free s.budget (massCut s) k fun z => !keep factor s z.1 || test (advance s z)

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

end OMA.Closed257Single.Search

namespace OMA.Closed257Single.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)



def parents (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p+1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier,h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p+1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩,hq3⟩
  have hne : (parents p).Nonempty := ⟨q,hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

def ab (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def loss (p : ℕ) : ℚ := 1/((p:ℚ)+1)
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def upper : ℚ := 4374/2188
def lower : ℚ := upper*((2:ℚ)^69/((2:ℚ)^69+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

structure Conditions (_a : ℕ) (P : Finset ℕ) : Prop where
  fixed : core⊆P
  no19 : 19∉P
  marked : ∀p∈P,¬257∣p+1
  rules : Divisors P
  closed : ∀p∈P, ¬547∣p+1
  left : ∑p∈P\core,cost p≤2
  interval : lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper

theorem divisors {a P} (C : Conditions a P) : Divisors P := C.rules

theorem mass_interval {a P} (C : Conditions a P) (_ha : 64≤a) :
    lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper := C.interval

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

structure Prefix (P Q : Finset ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  init : core ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3<s → s∣p+1 → s∈F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  two : b ≤ 3

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1=0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S⊆T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm
    apply Finset.sum_subset hST
    intro p hp hn
    have eq : g p=1 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [eq,hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image
    intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter,←himage]
    calc
      _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union,Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : 0<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2*((F.length:ℚ)+b)+4)/K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p=1 then 0 else if p∈T then pathWeight p else 2/(K:ℚ)
  let pure (p : ℕ) : Prop := supplier p=1 ∧ cost p=0
  let r (p : ℕ) : ℚ := (p |> cost : ℚ) * (2/(K:ℚ)) + if pure p then 2*pathWeight p else 0
  have kpos : 0 < (K:ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p∈T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split
    · rfl
    · split
      · rename_i h
        have gt : 3<(p:ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight
        exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p∈T) : w p=pathWeight p := by
    have g := (ps hp).2
    simp [w,hp,show p≠1 by omega]
  have pospath {p : ℕ} (hp : p∈T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p∈T) : 0≤r p := by
    dsimp only [r]
    split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p∈T) (hne : supplier p≠1) :
      supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hne
    by_cases qin : supplier p∈Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv,qin⟩)
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : supplier p≠1)
      (he : supplier p=supplier q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (supplier p) := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K:ℚ)+1 ≤ p := by exact_mod_cast (show K+1≤p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight
      apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2*pathWeight p ≤ 2/(K:ℚ) := by
      rw [pathWeight,mul_one_div]
      apply (div_le_div_iff₀ (by linarith) kpos).2
      linarith
    rw [inside hp]
    by_cases hs : supplier p=1
    · by_cases hz : cost p=0
      · simp [w,r,pure,hs,hz]
        linarith
      · have c1 : 1 ≤ (cost p:ℚ) := by exact_mod_cast (show 1≤cost p by omega)
        have c := le_mul_of_one_le_left (by positivity : 0≤2/(K:ℚ)) c1
        simp [w,r,pure,hs,hz]
        linarith
    · have non := rootpos p hp
      have bound : 2*pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p∈T
        · rw [inside hT]
          obtain ⟨pr,hq,dv⟩ := parent_spec p hs
          have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
            (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2*(supplier p : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast two
          have gq : 3 < (supplier p:ℚ) := by exact_mod_cast hq
          rw [pathWeight,pathWeight,mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith
        · simpa [w,hs,hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p∈F.toFinset) : w p ≤ 2/(K:ℚ) := by
    have ht : p∉T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p=1 <;> simp [w,h,ht] <;> positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const,nsmul_eq_mul] at fsum
  have card : (F.toFinset.card:ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p∈R) : K<p ∧ ∃ j : ℕ, p+1=2^j := by
    obtain ⟨hT,hs,hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT,two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q=3
    · subst q
      by_cases extra : 81 ∣ p+1 <;> by_cases h27 : 27 ∣ p+1 <;> by_cases h9 : 9 ∣ p+1 <;> simp [cost,extra,h27,h9,hd] at hz
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p):ℚ) * (2/(K:ℚ)) + ∑ p ∈ R, 2*pathWeight p := by
    simp only [r,Finset.sum_add_distrib,←Finset.sum_mul, Nat.cast_sum,Finset.sum_filter,R]
  have ncost : ((∑ p ∈ T, cost p):ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0≤2/(K:ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem loss_product (T : Finset ℕ) :
    1-(∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1-loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq,Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss
      apply (div_le_iff₀ (by positivity)).2
      simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]


theorem tail_bound {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : allowance F b<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K:ℚ)/((K:ℚ)-(allowance F b:ℚ)) := by
  have kpos : 0<(K:ℚ) := by exact_mod_cast (show 0<K by omega)
  have slack : 0<(K:ℚ)-(allowance F b:ℚ) := by exact_mod_cast (sub_pos.mpr (show (allowance F b:ℚ)<K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b:ℚ)/K := by
    simpa [allowance] using loss_sum D S (by omega : 0<K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab
    positivity
  have inv : (∏ p ∈ P \ Q, (1-loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab
    field_simp
    ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv,← one_div,le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo
  linarith

def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | s::ss => let rest := subsetProducts ss; rest ++ rest.map (s*·)

theorem subset_complete (F : List ℕ) (U : Finset ℕ) (h : U ⊆ F.toFinset) :
    (∏ s ∈ U, s) ∈ subsetProducts F := by
  classical
  induction F generalizing U with
  | nil =>
    have : U=∅ := Finset.subset_empty.mp (by simpa using h)
    simp [this,subsetProducts]
  | cons s ss ih =>
    simp only [subsetProducts,List.mem_append,List.mem_map]
    by_cases hs : s∈U
    · right
      have sub : U.erase s ⊆ ss.toFinset := by
        intro r hr
        obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
        simpa [hne] using h hr
      exact ⟨_,ih _ sub,by
        rw [mul_comm,Finset.prod_erase_mul U (fun x => x) hs]⟩
    · left
      apply ih
      intro r hr
      have hne : r≠s := fun he => hs (he ▸ hr)
      simpa [hne] using h hr

def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t

theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

def aboveDoubles (x K u : ℕ) : List ℕ :=
  if K+1<u then []
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    doubles (K+1) (2^j*u) ((K+1).log2+1-j)

theorem above_complete {x K u e : ℕ} (hu : 0<u) (hlo : x+1<2^e*u) (hhi : 2^e*u≤K+1) :
    2^e*u ∈ aboveDoubles x K u := by
  let j := if x+1<u then 0 else ((x+1)/u).log2+1
  have hj : j≤e := by
    dsimp only [j]
    split
    · omega
    · rename_i h
      have hd : 0<(x+1)/u := Nat.div_pos (by omega) hu
      by_contra! bad
      have bound := (Nat.le_log2 hd.ne').mp (show e≤((x+1)/u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp bound
      omega
  have el : e≤(K+1).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans hhi)
  have heq : 2^(e-j)*(2^j*u)=2^e*u := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  have block := doubles_complete (by omega : e-j<(K+1).log2+1-j)
    (heq ▸ hhi : 2^(e-j)*(2^j*u)≤K+1)
  have us : u≤K+1 := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hhi
  dsimp only [aboveDoubles]
  rw [if_neg (by omega : ¬K+1<u)]
  rw [←heq]
  exact block


/-- A large factor rules out its whole branch of subset products. -/
def limitedProducts : List ℕ → ℕ → List ℕ
  | [],_ => [1]
  | s::ss,cap =>
    let without := limitedProducts ss cap
    if s=0 ∨ cap<s then without else without ++ (limitedProducts ss (cap/s)).map (s*·)

theorem limited_complete (F : List ℕ) (U : Finset ℕ) (sub : U ⊆ F.toFinset)
    {cap : ℕ} (positive : 0<∏q∈U,q) (limit : (∏q∈U,q)≤cap) :
    (∏ q∈U,q) ∈ limitedProducts F cap := by
  classical
  induction F generalizing U cap with
  | nil =>
    have := Finset.subset_empty.mp (by simpa using sub : U⊆∅)
    simp [this,limitedProducts]
  | cons s tail ih =>
    by_cases mem : s∈U
    · let V := U.erase s
      have sv : V⊆tail.toFinset := by
        intro r hr
        obtain ⟨neq,hin⟩ := Finset.mem_erase.mp hr
        simpa [neq] using sub hin
      have eq : s*(∏r∈V,r) = ∏q∈U,q := by
        rw [mul_comm]; exact Finset.prod_erase_mul U (fun r => r) mem
      have prodPos : 0<s*(∏r∈V,r) := eq ▸ positive
      have posS : 0<s := Nat.pos_of_mul_pos_right prodPos
      have posV : 0<∏r∈V,r := Nat.pos_of_mul_pos_left prodPos
      have fits : s*(∏r∈V,r)≤cap := eq ▸ limit
      have sc : s≤cap := (Nat.le_mul_of_pos_right s posV).trans fits
      have div : (∏r∈V,r)≤cap/s := (Nat.le_div_iff_mul_le posS).mpr (by rwa [mul_comm])
      rw [limitedProducts,if_neg (by omega : ¬(s=0 ∨ cap<s))]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih _ sv posV div,eq⟩
    · have st : U⊆tail.toFinset := by
        intro r hr
        have ne : r≠s := fun e => mem (e ▸ hr)
        simpa [ne] using sub hr
      have keep := ih _ st positive limit
      rw [limitedProducts]
      split
      · exact keep
      · exact List.mem_append_left _ keep


def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ×ℕ) :=
  (limitedProducts F.reverse ((K+1)/2)).flatMap fun d =>
    (List.range (b+1)).flatMap fun v =>
      (aboveDoubles x K (2*3^v*d)).map fun y => (y-1,v)

theorem exact_three {p : ℕ} (h : cost p≤3) :
    (p+1).factorization 3 = cost p := by
  have nz : p+1 ≠ 0 := by omega
  have no81 : ¬81∣p+1 := by
    intro hd
    simp [cost,hd] at h
  have not4 : ¬4≤(p+1).factorization 3 := fun hh =>
    no81 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases no27 : 27∣p+1
  · have ge : 3≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp no27
    simp [cost,no81,no27]; omega
  have not3 : ¬3≤(p+1).factorization 3 := fun hh =>
    no27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h9 : 9∣p+1
  · have ge : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
    simp [cost,no81,no27,h9]; omega
  · have lt : ¬2≤(p+1).factorization 3 := fun hh =>
      h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h3 : 3∣p+1
    · have ge : 1≤(p+1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
      simp [cost,no81,no27,h9,h3]; omega
    · simp [cost,no81,no27,h9,h3,Nat.factorization_eq_zero_of_not_dvd h3]

theorem shift_available {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (available : parents p ⊆ F.toFinset) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
  let U := parents p
  have sub : U⊆F.toFinset := available
  have ones (q : ℕ) (hq : q∈U) : (p+1).factorization q=1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1≤(p+1).factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬2≤(p+1).factorization q := fun hh =>
      D.sq q pr gt p pP (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2∉U := by simp [U,parents]
  have not3 : 3∉U := by simp [U,parents]
  have ext : (p+1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq
    have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q=2
    · simp [e2]
    by_cases e3 : q=3
    · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,by omega⟩))
  have big := Finset.prod_subset (f := fun q => q^(p+1).factorization q) ext (by
    intro q _ hq
    have z : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]),Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q^(p+1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq,pow_one]
  rw [expo,exact_three (hcost.trans S.two)] at fac
  have even : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have epos : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e,ee⟩ : ∃ e, (p+1).factorization 2=e+1 := ⟨(p+1).factorization 2-1,by omega⟩
  rw [ee,pow_succ] at fac
  let u := 2*3^(cost p)*(∏ q ∈ U, q)
  have eq : 2^e*u=p+1 := by dsimp [u]; rw [fac]; ring
  have nonzero : u≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have low := S.cut p hp
  apply List.mem_flatMap.mpr
  have pU : 0 < ∏q∈U,q := Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have fU : (∏q∈U,q) ≤ (K+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have base : 2*(∏q∈U,q) ≤ u := by
      dsimp only [u]
      have := Nat.one_le_pow (cost p) 3 (by decide)
      nlinarith
    have ue : u≤2^e*u := Nat.le_mul_of_pos_left _ (by positivity)
    rw [eq] at ue
    omega
  refine ⟨_,limited_complete F.reverse U (by simpa using sub) pU fU,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,above_complete (by omega : 0<u) (by omega : x+1<2^e*u) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

theorem shift_complete {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  let U := parents p
  have sub : U⊆F.toFinset := by
    intro q hq
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q∈Q := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨inP,hn⟩)
      omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  exact shift_available D S hp sub lim



structure Fits {a P} (_C : Conditions a P) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q s.free s.cut s.budget
  positive : 0<s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num:ℚ)/s.den

theorem can_advance {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) :
    Fits C (insert p Q) (advance s (p,cost p)) := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r∈P\Q ∧ r≠p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2,(Finset.mem_erase.mp hr).1⟩
  have costLe : cost p≤ s.budget :=
    (Finset.single_le_sum (f := cost) (fun i _ => Nat.zero_le (cost i)) hp).trans H.pref.remaining
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · exact H.pref.init.trans (Finset.subset_insert _ _)
    · intro q hq
      simp only [advance,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton] at hq
      rcases hq with h|eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance,List.mem_append,List.mem_filter,List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq|qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv,?_⟩
        have no : ¬q∣p+1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, cost r ≤ s.budget-cost p
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) cost hp
      have := H.pref.remaining
      omega
    · exact (Nat.sub_le _ _).trans H.pref.two
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ,H.ratio]
    change ab p * ((s.num:ℚ)/s.den) = ((s.num*(p+1):ℕ):ℚ)/((s.den*p:ℕ):ℚ)
    push_cast
    have pp : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    unfold ab
    field_simp


theorem impossible_above {a P Q s} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (high : above s = true) : False := by
  have test : 4374*s.den ≤ 2188*s.num := of_decide_eq_true high
  have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
  have qt : upper ≤ (s.num:ℚ)/s.den := by
    unfold upper
    apply (div_le_div_iff₀ (by norm_num) den).2
    exact_mod_cast (by simpa [Nat.mul_comm] using test : 4374*s.den≤ s.num*2188)
  have mass := (mass_interval C ha).2
  have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
    (fun p h => by unfold ab; positivity)
    (fun p hp _ => by
      have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p hp).1.pos
      unfold ab
      apply (le_div_iff₀ pos).2; linarith)
  rw [H.ratio] at hq
  exact (not_lt_of_ge (qt.trans hq)) mass

theorem least_below {a P Q s k} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (valid : adequate s k=true) :
    ∃ p ∈ P \ Q, (∀ r ∈ P \ Q, p≤r) ∧ p≤k := by
  have facts := of_decide_eq_true valid
  change allowance s.free s.budget<k ∧
    s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget) at facts
  obtain ⟨hk,num⟩ := facts
  have existsSmall : ∃p∈P\Q, p≤k := by
    by_contra! no
    have bd := tail_bound D H.pref hk no
    have eq := Finset.prod_sdiff (f := ab) H.pref.sub
    rw [H.ratio] at eq
    have pos : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    have ck : (allowance s.free s.budget:ℚ) < k := by exact_mod_cast hk
    have cross : (s.num:ℚ)*lowDen*k < (lowNum:ℚ)*s.den*((k:ℚ)-allowance s.free s.budget) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast num
    have marker : lower = (lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
    have rat : (k:ℚ)/((k:ℚ)-allowance s.free s.budget)*((s.num:ℚ)/s.den) < lower := by
      rw [marker,div_mul_div_comm]
      apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) (by norm_num [lowDen])).2
      linarith
    have h := (mul_le_mul_of_nonneg_right bd (by positivity : 0≤(s.num:ℚ)/s.den)).trans_lt rat
    rw [eq] at h
    exact (not_lt_of_ge (mass_interval C ha).1) h
  obtain ⟨p,hp,lim⟩ := existsSmall
  let q := (P\Q).min' ⟨p,hp⟩
  exact ⟨q,Finset.min'_mem _ _,fun r hr => Finset.min'_le _ r hr,(Finset.min'_le _ p hp).trans lim⟩


def smallFactors : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]


theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have ne : p≠19 := fun eq => C.no19 (eq ▸ pP)
  simp [keep,pc,no,ne]


theorem mass_prefix {a P Q s p} {C : Conditions a P} (D : Divisors P)
    (H : Fits C Q s) (ha : 64≤a) (hp : p∈P\Q) (least : ∀ r∈P\Q,p≤r) :
    Prefix P Q s.free (massCut s) s.budget := by
  have nxt := can_advance D H hp least
  have good : 2188*(s.num*(p+1)) < 4374*(s.den*p) := by
    by_contra! bad
    exact impossible_above D ha nxt (decide_eq_true bad)
  let X := 2188*s.num
  let Y := 4374*s.den
  have bound : X*(p+1)<Y*p := by simpa only [X,Y,Nat.mul_assoc] using good
  have xy : X<Y := by
    by_contra! bad
    have lo := Nat.mul_le_mul_right p bad
    rw [Nat.mul_succ] at bound
    omega
  have split : Y=(Y-X)+X := (Nat.sub_add_cancel xy.le).symm
  have limit : X<(Y-X)*p := by
    have expanded : X*(p+1)<((Y-X)+X)*p := by rwa [←split]
    simp only [Nat.add_mul,Nat.mul_succ] at expanded
    omega
  have low : X/(Y-X)<p := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt xy)).mpr
    (by simpa only [Nat.mul_comm] using limit)
  exact {H.pref with cut := fun r hr => (max_lt (H.pref.cut r hr) (low.trans_le (least r hr)))}

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget (massCut s) k).filter (fun z => keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {a P}, ∀ C : Conditions a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) (mass_prefix (divisors C) fit ha hp least) hp least lim

def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    (let k := threshold s; adequate s k && (branches factor s k).all (walk factor stop d))

theorem walk_sound (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    walk factor stop d s=true → impossible s := by
  induction d generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · intro a P C h64 Q fit
      exact impossible_above (divisors C) h64 fit ha
  | succ d ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · intro a P C h64 Q fit
        exact impossible_above (divisors C) h64 fit ha
    · obtain ⟨valid,cont⟩ := Bool.and_eq_true_iff.mp h
      exact branch_sound factor valid (fun t ht => ih t (List.all_eq_true.mp cont t ht))


theorem start {a P} (C : Conditions a P) : Fits C core initial := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · decide
    · intro p hp
      obtain ⟨inP,outside⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨prime,gt⟩ := D.prime p inP
      change 13<p
      by_contra! small
      interval_cases p <;> first | exact outside (by decide) | omega | norm_num at prime
    · intro p hp q hq pr gt dv
      obtain ⟨pP,pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3<s) (ht : t∈core) (hd : s∣t+1) (h : s∣p+1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.marked p pP) dv)
      · exact False.elim ((C.closed p pP) dv)
    · exact C.left
    · decide
  · decide
  · decide +kernel

end OMA.Closed257Single.Search

namespace OMA.Closed257Single.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

/-- Each unknown prime follows an unknown factor of its successor if one exists. -/
def inner (T : Finset ℕ) (p : ℕ) : ℕ :=
  if h : (parents p ∩ T).Nonempty then (parents p ∩ T).min' h else 1

theorem inner_mem {T : Finset ℕ} {p : ℕ} (h : inner T p ≠ 1) :
    inner T p ∈ parents p ∩ T := by
  by_cases ne : (parents p ∩ T).Nonempty
  · simpa [inner,ne] using Finset.min'_mem (parents p ∩ T) ne
  · simp [inner,ne] at h

theorem inner_empty {T : Finset ℕ} {p : ℕ} (h : inner T p = 1) :
    ∀ q ∈ parents p, q ∉ T := by
  intro q hp hT
  have ne : (parents p ∩ T).Nonempty := ⟨q,Finset.mem_inter.mpr ⟨hp,hT⟩⟩
  have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.min'_mem _ ne)).1).2
  simp only [inner,dif_pos ne] at h
  omega

theorem parent_divides {p q : ℕ} (hm : q∈parents p) : q.Prime ∧ 3<q ∧ q∣p+1 := by
  obtain ⟨hf,gt⟩ := Finset.mem_filter.mp hm
  exact ⟨Nat.prime_of_mem_primeFactors hf,gt,Nat.dvd_of_mem_primeFactors hf⟩

theorem root_available {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p ∈ P\Q) (root : inner (P\Q) p=1) : parents p ⊆ F.toFinset := by
  intro q hq
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  have inP := D.step q pr gt p (Finset.mem_sdiff.mp hp).1 dv
  have inQ : q ∈ Q := by
    by_contra miss
    exact inner_empty root q hq (Finset.mem_sdiff.mpr ⟨inP,miss⟩)
  exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)

/-- No known prime can be charged by two different roots. -/
theorem total_parent_prices {P R F : Finset ℕ} (D : Divisors P) (Rsub : R ⊆ P)
    (avail : ∀ p ∈ R, parents p ⊆ F) (price : ℕ → ℚ) (pos : ∀ q, 0≤price q) :
    (∑ p ∈ R, ∑ q ∈ parents p, price q) ≤ ∑ q ∈ F, price q := by
  classical
  have expand (p : ℕ) (hp : p∈R) :
      (∑ q ∈ parents p, price q) = ∑ q ∈ F, if q ∈ parents p then price q else 0 := by
    rw [← Finset.sum_filter]
    have eq : F.filter (· ∈ parents p) = parents p := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨avail p hp h,h⟩⟩
    rw [eq]
  calc
    _ = ∑ p ∈ R, ∑ q ∈ F, if q ∈ parents p then price q else 0 := Finset.sum_congr rfl expand
    _ = ∑ q ∈ F, ∑ p ∈ R, if q ∈ parents p then price q else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ F, price q := by
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have unique : (R.filter (fun p => q∈parents p)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp t ht
        obtain ⟨pR,pq⟩ := Finset.mem_filter.mp hp
        obtain ⟨tR,tq⟩ := Finset.mem_filter.mp ht
        obtain ⟨pr,gt,dv⟩ := parent_divides pq
        exact D.single q pr gt p (Rsub pR) t (Rsub tR) dv (parent_divides tq).2.2
      have k : ((R.filter (fun p => q∈parents p)).card:ℚ) ≤ 1 := by exact_mod_cast unique
      simpa using mul_le_mul_of_nonneg_right k (pos q)

def roots (T : Finset ℕ) : Finset ℕ := T.filter (fun p => inner T p=1)

/-- The unknown primes decompose into paths starting at roots. A potential
for the unused part of each path cancels once along each internal edge. -/
theorem forest_loss {P T : Finset ℕ} (D : Divisors P) (sub : T ⊆ P)
    (weight : ℕ → ℚ) (nonneg : ∀ p∈T, 0≤weight p)
    (edge : ∀ p ∈ T, ∀ q ∈ parents p, q∈T → loss p+weight p ≤ weight q) :
    (∑ p∈T, loss p) ≤ ∑ p∈roots T, (loss p+weight p) := by
  classical
  let g := inner T
  let w (p : ℕ) := if p∈T then weight p else 0
  let r (p : ℕ) := if g p=1 then loss p+weight p else 0
  have one : 1∉T := by
    intro h
    have := (D.prime 1 (sub h)).2
    omega
  have wp (p : ℕ) : 0≤w p := by
    by_cases hp : p∈T <;> simp [w,hp,nonneg p]
  have parent (p : ℕ) (_ : p∈T) (hn : g p≠1) : g p∈T∪(∅:Finset ℕ) := by
    exact Finset.mem_union_left _ (Finset.mem_inter.mp (inner_mem hn)).2
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : g p≠1) (eq : g p=g q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_divides (Finset.mem_inter.mp (inner_mem hn)).1
    have hnq : g q ≠ 1 := eq ▸ hn
    have dvq := (parent_divides (Finset.mem_inter.mp (inner_mem hnq)).1).2.2
    change g q ∣ q+1 at dvq
    have same : g p ∣ q+1 := eq ▸ dvq
    exact D.single _ pr gt p (sub hp) q (sub hq) dv same
  have local_bound (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (g p) := by
    by_cases hn : g p=1
    · simp [w,r,hp,hn,one]
    · obtain ⟨hm,ht⟩ := Finset.mem_inter.mp (inner_mem hn)
      have ht' : g p ∈ T := ht
      simpa [w,r,hp,hn,ht'] using edge p hp (g p) hm ht
  have bound := charged_sum g loss w r wp (by simp [w,one]) parent inj local_bound
  simpa [roots,r,g,Finset.sum_filter] using bound

abbrev bare (p : ℕ) : Prop := parents p=∅ ∧ cost p=0

theorem bare_power {p : ℕ} (hp : bare p) : ∃ j : ℕ, p+1=2^j := by
  apply two_pow_of_no_odd_prime
  intro q pr odd dv
  by_cases eq : q=3
  · subst q
    obtain ⟨_,hz⟩ := hp
    by_cases extra : 81∣p+1 <;> by_cases h : 27∣p+1 <;> by_cases k : 9∣p+1 <;> simp [cost,extra,h,k,dv] at hz
  · have := pr.two_le
    have hm : q ∈ parents p := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,by omega⟩
    simpa [hp.1] using hm



def merDivisor (e : ℕ) : ℕ :=
  match e with
  | 4 => 3
  | 6 => 3
  | 8 => 3
  | 9 => 7
  | 10 => 3
  | 11 => 23
  | 12 => 3
  | 14 => 3
  | 15 => 7
  | 16 => 3
  | 18 => 3
  | 20 => 3
  | 21 => 7
  | 22 => 3
  | 23 => 47
  | 24 => 3
  | 25 => 31
  | 26 => 3
  | 27 => 7
  | 28 => 3
  | 29 => 233
  | 30 => 3
  | 32 => 3
  | 33 => 7
  | 34 => 3
  | 35 => 31
  | 36 => 3
  | 37 => 223
  | 38 => 3
  | 39 => 7
  | 40 => 3
  | 41 => 13367
  | 42 => 3
  | 43 => 431
  | 44 => 3
  | 45 => 7
  | 46 => 3
  | 47 => 2351
  | 48 => 3
  | 49 => 127
  | 50 => 3
  | 51 => 7
  | 52 => 3
  | 53 => 6361
  | 54 => 3
  | 55 => 31
  | 56 => 3
  | 57 => 7
  | 58 => 3
  | 59 => 179951
  | 60 => 3
  | 62 => 3
  | 63 => 7
  | 64 => 3
  | 65 => 31
  | 66 => 3
  | 67 => 193707721
  | 68 => 3
  | 69 => 7
  | 70 => 3
  | 71 => 228479
  | 72 => 3
  | 73 => 439
  | 74 => 3
  | 75 => 7
  | 76 => 3
  | 77 => 127
  | 78 => 3
  | 79 => 2687
  | 80 => 3
  | 81 => 7
  | 82 => 3
  | 83 => 167
  | 84 => 3
  | 85 => 31
  | 86 => 3
  | 87 => 7
  | 88 => 3
  | 90 => 3
  | 91 => 127
  | 92 => 3
  | 93 => 7
  | 94 => 3
  | 95 => 31
  | 96 => 3
  | 97 => 11447
  | 98 => 3
  | 99 => 7
  | 100 => 3
  | 101 => 7432339208719
  | 102 => 3
  | 103 => 2550183799
  | 104 => 3
  | 105 => 7
  | 106 => 3
  | 108 => 3
  | 109 => 745988807
  | 110 => 3
  | 111 => 7
  | 112 => 3
  | 113 => 3391
  | 114 => 3
  | 115 => 31
  | 116 => 3
  | 117 => 7
  | 118 => 3
  | 119 => 127
  | 120 => 3
  | 121 => 2047
  | 122 => 3
  | 123 => 7
  | 124 => 3
  | 125 => 31
  | 126 => 3
  | _ => 1

private theorem merTable :
    (List.range 128).all (fun e =>
      let n := 2^e-1
      let d := merDivisor e
      merList.contains n || decide (1<d ∧ d<n ∧ d∣n))=true := by decide +kernel


theorem merLimit_le (x : ℕ) (ps : List ℕ) (b : ℕ) : merLimit x ps b ≤ b := by
  induction ps generalizing b with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [merLimit]
    apply (ih _).trans
    split <;> first | exact le_rfl | exact min_le_left _ _

theorem merLimit_mem {x p : ℕ} {ps : List ℕ} (hp : p∈ps) (xp : x<p) (b : ℕ) :
    merLimit x ps b<p := by
  induction ps generalizing b with
  | nil => simp at hp
  | cons r ps ih =>
    rw [merLimit]
    rcases List.mem_cons.mp hp with rfl|mem
    · rw [if_pos xp]
      have bound := merLimit_le x ps (min b (p-1))
      omega
    · exact ih mem _


theorem merFloor_lt {x p : ℕ} (xp : x<p) (pr : p.Prime) (power : ∃ e : ℕ, p+1=2^e) :
    merFloor x<p := by
  obtain ⟨e,he⟩ := power
  by_cases small : e<128
  · have checked := List.all_eq_true.mp merTable e (List.mem_range.mpr small)
    have back : 2^e-1=p := by omega
    change (merList.contains (2^e-1) || decide (1 < merDivisor e ∧ merDivisor e<2^e-1 ∧ merDivisor e∣2^e-1)) =true at checked
    rw [back] at checked
    rcases Bool.or_eq_true_iff.mp checked with mem|bad
    · exact merLimit_mem (List.contains_iff_mem.mp mem) xp _
    · obtain ⟨lo,hi,dv⟩ := of_decide_eq_true bad
      rcases (Nat.dvd_prime pr).mp dv with v|v <;> omega
  · have exp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 128≤e)
    have gt : 2^127-1<p := by rw [←he] at exp; omega
    exact (merLimit_le x merList _).trans_lt (max_lt xp gt)

theorem mersenne_odd_exponent {p e : ℕ} (pr : p.Prime) (gt : 3<p) (shape : p+1=2^e) :
    Odd e := by
  have ident : mersenne e=p := by unfold mersenne; omega
  have pmer : (mersenne e).Prime := by rwa [ident]
  have ep : e.Prime := pmer.of_mersenne
  apply ep.odd_of_ne_two
  rintro rfl
  norm_num at shape
  omega

/-- Consecutive possible prime exponents above two are two or more units apart. -/
theorem tight_mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ r.Prime ∧ 3<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 3/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,pr,gr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 4*K<s ∧ s.Prime ∧ 3<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,ps,gs,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        obtain ⟨u,hu⟩ := mersenne_odd_exponent pr gr hj
        obtain ⟨v,hv⟩ := mersenne_odd_exponent ps gs he
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+2≤e by omega)
        rw [pow_add,← hj,← he] at le
        norm_num at le
        exact ⟨by omega,ps,gs,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (4*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      apply (add_le_add tail root).trans
      field_simp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {P Q F x b M} (D : Divisors P) (S : Prefix P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 3/(M:ℚ) := by
  classical
  let T := P\Q
  let R := roots T
  let B := R.filter bare
  have rt : R⊆T := Finset.filter_subset _ _
  have sub : T⊆P := Finset.sdiff_subset
  have sp := total_parent_prices D (rt.trans sub)
    (fun p hp => root_available D S (rt hp) (Finset.mem_filter.mp hp).2) price upos
  have sb : (∑ p∈R, cost p) ≤ b := (Finset.sum_le_sum_of_subset_of_nonneg rt
    (fun p _ _ => Nat.zero_le (cost p))).trans S.remaining
  have sc : ((∑ p∈R, cost p):ℚ)*price3 ≤ (b:ℚ)*price3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sb) tpos
  have bm := tight_mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
      (D.prime p (sub (rt (Finset.mem_filter.mp hp).1))).1,
      (D.prime p (sub (rt (Finset.mem_filter.mp hp).1))).2,
      bare_power (Finset.mem_filter.mp hp).2⟩)
  have point (p : ℕ) (hp : p∈R) : loss p+weight p ≤
      (cost p:ℚ)*price3 + (∑ q∈parents p,price q) + (if bare p then 2*pathWeight p else 0) := by
    by_cases hb : bare p
    · rw [if_pos hb]
      have non : 0 ≤ ∑ q∈parents p,price q := Finset.sum_nonneg (fun q _ => upos q)
      have nc : 0≤(cost p:ℚ)*price3 := mul_nonneg (by positivity) tpos
      linarith [(barebound p hp hb).2]
    · simpa [hb] using rootbound p hp hb
  have sums := Finset.sum_le_sum point
  have exactSum : (∑ p∈R, ((cost p:ℚ)*price3+(∑ q∈parents p,price q)+
      (if bare p then 2*pathWeight p else 0))) =
      ((∑ p∈R,cost p):ℚ)*price3 + (∑ p∈R,∑ q∈parents p,price q) +
      (∑ p∈B,2*pathWeight p) := by
    simp only [Finset.sum_add_distrib,Finset.sum_mul,Nat.cast_sum,B,Finset.sum_filter]
  exact (((forest_loss D sub weight wpos edge).trans sums).trans_eq exactSum).trans
    (add_le_add (add_le_add sc sp) bm)

theorem ordinary_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+pathWeight p ≤ pathWeight q := by
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have tw := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
    pp (by omega) dv
  have h : 2*(q:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast tw
  have qp : 3<(q:ℚ) := by exact_mod_cast gt
  have pq : 3<(p:ℚ) := by exact_mod_cast pg
  have first : loss p ≤ pathWeight p :=
    one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have second : 2*pathWeight p ≤ pathWeight q := by
    rw [pathWeight,pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  linarith

end OMA.Closed257Single.Search


namespace OMA.Closed257Single.Search










theorem firstStep_lo (q j d : ℕ) : j≤firstStep q j d := by
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih => rw [firstStep]; split <;> first | exact le_rfl | exact (Nat.le_succ _).trans (ih _)

theorem firstStep_le {q j d k : ℕ} (jk : j≤k) (valid : excludedStep q k=false) :
    firstStep q j d≤k := by
  induction d generalizing j with
  | zero => exact jk
  | succ d ih =>
    rw [firstStep]
    split
    next h =>
      apply ih
      by_contra! bad
      have same : j=k := by omega
      subst j
      simp_all
    next => exact jk

def tailWeight (q : ℕ) : ℚ := 1/((scale q:ℚ)*q-1)

theorem mult_pos (q : ℕ) : 1≤ scale q := firstStep_lo .. 

theorem tailBounds {q : ℕ} (h : 3<q) : 0≤tailWeight q ∧ tailWeight q≤pathWeight q := by
  have qs : (3:ℚ)<q := by exact_mod_cast h
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have big : (q:ℚ)≤(scale q:ℚ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by linarith) (by linarith)⟩

theorem successor_range {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pg : 3<p) (qg : 3<q)
    (dv : q∣p+1) : 2*scale q*q≤p+1 := by
  have cop := qp.coprime_iff_not_dvd.mpr (fun h : q∣2 =>
    (not_lt_of_ge (Nat.le_of_dvd (by decide : 0<2) h)) (by omega : 2<q))
  obtain ⟨m,hm⟩ := pp.odd_of_ne_two (by omega)
  have two : 2∣p+1 := ⟨m+1,by omega⟩
  obtain ⟨k,hk⟩ := cop.symm.mul_dvd_of_dvd_of_dvd two dv
  have eq : p+1=2*k*q := by rw [hk]; ring
  have pos : 0<k := by
    by_contra! h
    have zero : k=0 := by omega
    rw [zero] at eq
    omega
  have openK : excludedStep q k=false := by
    have cv : 2*k*q-1=p := by omega
    unfold excludedStep
    rw [cv]
    apply decide_eq_false
    rintro ⟨lo,hi,dvd⟩
    rcases (Nat.dvd_prime pp).mp dvd with a|a <;> omega
  rw [eq]
  gcongr
  exact firstStep_le pos openK

theorem improved_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+tailWeight p≤tailWeight q := by
  obtain ⟨qp,qg,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have bound : 2*(scale q:ℚ)*q≤(p:ℚ)+1 := by exact_mod_cast successor_range pp qp pg qg dv
  have pq : (3:ℚ)<p := by exact_mod_cast pg
  have qq : (3:ℚ)<q := by exact_mod_cast qg
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have denom : 0<(scale q:ℚ)*q-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  have own : loss p≤pathWeight p := one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have double : 2*pathWeight p≤tailWeight q := by
    rw [pathWeight,tailWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) denom).mpr
    linarith
  linarith [(tailBounds pg).2]


theorem improved_price {p credit : ℕ} (pg : 3<p) (paid : paidPrice p credit) :
    loss p+tailWeight p≤(credit:ℚ)/unit := by
  have sc := mult_pos p
  have gp : (0:ℕ)<scale p*p := Nat.mul_pos (by omega) (by omega)
  have gt : 1<scale p*p := (by omega : 1<p).trans_le (Nat.le_mul_of_pos_left p (by omega))
  have convert := (show (((unit*((scale p*p-1)+(p+1)):ℕ):ℚ))≤(((p+1)*(scale p*p-1)*credit:ℕ):ℚ) by exact_mod_cast paid)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤ scale p*p)] at convert
  have den : (0:ℚ)<(scale p:ℚ)*p-1 := by exact sub_pos.mpr (by exact_mod_cast gt)
  unfold loss tailWeight
  rw [div_add_div _ _ (by positivity : (p:ℚ)+1≠0) den.ne']
  apply (div_le_div_iff₀ (mul_pos (by positivity) den) (by norm_num [unit])).mpr
  linarith only [convert]



def offerOK (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m ≤ merFloor o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
  (shifts s.free s.budget o.k o.h).all (auditRow factor s o)

theorem all_users {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p∈P\Q) (root : inner (P\Q) p=1) :
    F.toFinset.filter (fun q => q∣p+1) = parents p := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hf,dv⟩
    obtain ⟨pr,gt⟩ := D.prime q (S.sub (S.free hf))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  · intro hq
    exact ⟨root_available D S hp root hq,(parent_divides hq).2.2⟩

theorem payment_quotient (s : State) (o : Offer) (p v : ℕ) :
    ((payment s o p v:ℕ):ℚ)/(unit:ℚ) =
      (v:ℚ)*((o.three:ℚ)/unit) + ∑ q∈users s p,(o.ticket q:ℚ)/unit := by
  simp only [payment,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]

theorem ordinary_price {p credit : ℕ} (g : 3<p) (ok : 2*unit≤(p-1)*credit) :
    loss p+pathWeight p ≤ (credit:ℚ)/unit := by
  have gt : 3<(p:ℚ) := by exact_mod_cast g
  have one : loss p ≤ pathWeight p := one_div_le_one_div_of_le
    (by linarith : 0<(p:ℚ)-1) (by linarith)
  have converted : (2:ℚ)*unit ≤ ((p:ℚ)-1)*credit := by
    rw [←Nat.cast_pred (show 0<p by omega)]
    exact_mod_cast ok
  have hi : 2*pathWeight p ≤ (credit:ℚ)/unit := by
    rw [pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by norm_num [unit])).2
    linarith
  linarith

theorem far_payment (s : State) (o : Offer) {p : ℕ} (far : o.h<p)
    (t : 2*unit≤o.h*o.three) (tickets : ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q)
    (nonempty : ¬(cost p=0 ∧ users s p=∅)) :
    2*unit≤(p-1)*payment s o p (cost p) := by
  have hh : o.h≤p-1 := by omega
  by_cases hz : cost p=0
  · have hn : (users s p).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => nonempty ⟨hz,e⟩)
    obtain ⟨q,hq⟩ := hn
    have pay : o.ticket q ≤ payment s o p (cost p) := by
      have le := Finset.single_le_sum (f := o.ticket) (fun i _ => Nat.zero_le (o.ticket i)) hq
      simp only [payment,hz,Nat.zero_mul,Nat.zero_add]
      exact le
    exact (tickets q (Finset.mem_filter.mp hq).1).trans (Nat.mul_le_mul hh pay)
  · have small := Nat.le_mul_of_pos_left o.three (show 0<cost p by omega)
    have pay : o.three ≤ payment s o p (cost p) := small.trans (Nat.le_add_right _ _)
    exact t.trans (Nat.mul_le_mul hh pay)

theorem gap_lower {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) : 1 - ((s.num:ℚ)/s.den)/lower ≤ ∑ p∈P\Q,loss p := by
  have lp : 0<lower := by norm_num [lower,upper]
  have positive (V : Finset ℕ) (sub : V⊆P) : 0<∏ p∈V,ab p := by
    apply Finset.prod_pos
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (sub hp)).1.pos
    unfold ab
    positivity
  have totalP := positive P Finset.Subset.rfl
  have tailP := positive (P\Q) Finset.sdiff_subset
  have prefP := positive Q H.pref.sub
  have inverse : (∏ p∈P\Q, (1-loss p)) = (∏ p∈P\Q,ab p)⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab loss
    field_simp
    ring
  have product := Finset.prod_sdiff (f:=ab) H.pref.sub
  have ratio : (∏ p∈P\Q,ab p)⁻¹ = (∏ p∈Q,ab p)/(∏ p∈P,ab p) := by
    rw [←one_div]
    apply (div_eq_div_iff tailP.ne' totalP.ne').2
    simpa [mul_comm] using product.symm
  have low := (mass_interval C ha).1
  have divided := div_le_div_of_nonneg_left prefP.le lp low
  have lossbd := loss_product (P\Q)
  rw [inverse,ratio] at lossbd
  rw [←H.ratio]
  linarith

theorem affordable_bound (s : State) (o : Offer) (hd : 0<s.den) (hm : 0<o.m)
    (enough : affordable s o=true) :
    (pool s o:ℚ)/unit + 3/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+3*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+3*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
      (lowNum:ℚ)*s.den*o.m*unit := by exact_mod_cast n
  have mpos : 0<(o.m:ℚ) := by exact_mod_cast hm
  have dpos : 0<(s.den:ℚ) := by exact_mod_cast hd
  have upos : 0<(unit:ℚ) := by norm_num [unit]
  have lpos : 0<(lowNum:ℚ) := by norm_num [lowNum]
  have zpos : 0<(lowDen:ℚ) := by norm_num [lowDen]
  have mark : lower=(lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
  rw [mark]
  field_simp
  linarith

theorem useful_offer {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) (factor : ℕ → ℕ) (o : Offer) (ok : offerOK factor s o=true)
    (cut : ∀ p∈P\Q, o.k<p) : False := by
  obtain ⟨h,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fallback,afford⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mpos,mh,nthree,ntick⟩ := of_decide_eq_true fallback
  let S : Prefix P Q s.free o.k s.budget := {H.pref with cut := cut}
  let R := roots (P\Q)
  have facts {p : ℕ} (hp : p∈R) : p∈P\Q ∧ inner (P\Q) p=1 := Finset.mem_filter.mp hp
  have shape {p : ℕ} (hp : p∈R) := all_users D S (facts hp).1 (facts hp).2
  have checked {p : ℕ} (hp : p∈R) (small : p≤o.h) :
      (if cost p=0 ∧ users s p=∅ then decide (o.m<p)
       else decide (paidPrice p (payment s o p (cost p))))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+tailWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith [(tailBounds (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2).2]⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · exact mh.trans_lt (merFloor_lt (by omega) (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).1 (bare_power hb))
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+tailWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have gp := (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have bound : loss p+tailWeight p ≤ (payment s o p (cost p):ℚ)/unit := by
      by_cases small : p≤o.h
      · apply improved_price gp
        simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · have ordinary := ordinary_price gp (far_payment s o (by omega) nthree ntick nz)
        exact (add_le_add_right (tailBounds gp).2 _).trans ordinary
    rwa [payment_quotient,sub] at bound
  have upperBound := priced_loss D S tailWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    (fun p hp => (tailBounds (D.prime p (Finset.mem_sdiff.mp hp).1).2).1)
    (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => improved_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.Closed257Single.Search


namespace OMA.Closed257Single.Search

theorem offered_branch {s : State} (o : Offer) (factor : ℕ → ℕ)
    (good : offerOK factor s o=true) (next : ∀ t∈branches factor s o.k, impossible t) : impossible s := by
  intro a P C ha Q fit
  let D := divisors C
  have found : ∃ p∈P\Q, p≤o.k := by
    by_contra! none
    exact useful_offer D fit ha factor o good none
  obtain ⟨r,hr,rk⟩ := found
  let p := (P\Q).min' ⟨r,hr⟩
  have hp : p∈P\Q := Finset.min'_mem _ _
  have least : ∀ t∈P\Q, p≤t := fun t ht => Finset.min'_le _ t ht
  have pk := (least r hr).trans rk
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance D fit hp least)
  exact List.mem_map.mpr ⟨(p,cost p),List.mem_filter.mpr
    ⟨shift_complete D (mass_prefix D fit ha hp least) hp least pk,keep_prime D fit hp factor⟩,rfl⟩



theorem test_double {cap u t y fuel : ℕ} {test : ℕ → Bool} (size : t≤fuel) (pass : testDoubles cap test u fuel=true)
    (mem : y∈doubles cap u t) : test y=true := by
  induction t generalizing u fuel with
  | zero => simp [doubles] at mem
  | succ t ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    by_cases high : cap<u
    · simp [doubles,high] at mem
    · rw [testDoubles,if_neg high] at pass
      rw [doubles,if_neg high,List.mem_cons] at mem
      obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp pass
      rcases mem with rfl|mem
      · exact now
      · exact ih (by omega) later mem


theorem test_above {x K u y : ℕ} {test : ℕ → Bool} (pass : testAbove x K u test=true)
    (mem : y∈aboveDoubles x K u) : test y=true := by
  by_cases high : K+1<u
  · simp [aboveDoubles,high] at mem
  · rw [aboveDoubles,if_neg high] at mem
    rw [testAbove,if_neg high] at pass
    apply test_double _ pass mem
    have bound := Nat.log2_le_self (K+1)
    omega


theorem test_prod {test : ℕ → Bool} {ss : List ℕ} {cap a u : ℕ}
    (pass : testProducts test ss cap a=true) (mem : u∈limitedProducts ss cap) :
    test (u*a)=true := by
  induction ss generalizing cap a u with
  | nil =>
    have one : u=1 := by simpa [limitedProducts] using mem
    simpa [one,testProducts] using pass
  | cons s ss ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases excluded : s=0 ∨ cap<s
    · rw [limitedProducts,if_pos excluded] at mem
      exact ih left mem
    · have z : s≠0 := fun eq => excluded (Or.inl eq)
      have h : ¬cap<s := fun eq => excluded (Or.inr eq)
      simp only [beq_iff_eq, Bool.or_eq_true,decide_eq_true_eq,z,h,false_or] at right
      rw [limitedProducts,if_neg excluded,List.mem_append] at mem
      rcases mem with kept|extra
      · exact ih left kept
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp extra
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih right hd


theorem test_shift {F : List ℕ} {b x K : ℕ} {z : ℕ×ℕ} {test : ℕ×ℕ → Bool}
    (pass : testShifts F b x K test=true) (mem : z∈shifts F b x K) : test z=true := by
  obtain ⟨d,hd,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
  have prod := test_prod pass hd
  simp only [Nat.mul_one] at prod
  exact test_above (List.all_eq_true.mp prod v hv) hy


theorem test_branch {factor : ℕ → ℕ} {s t : State} {k : ℕ} {test : State → Bool}
    (pass : testBranches factor s k test=true) (mem : t∈branches factor s k) : test t=true := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,kept⟩ := List.mem_filter.mp hz
  have row := test_shift pass hit
  simpa only [kept,Bool.not_true,Bool.false_or] using row


theorem test_offer {factor : ℕ → ℕ} {s : State} {o : Offer}
    (pass : testOffer factor s o=true) : offerOK factor s o=true := by
  obtain ⟨funds,rows⟩ := Bool.and_eq_true_iff.mp pass
  exact Bool.and_eq_true_iff.mpr ⟨funds,List.all_eq_true.mpr (fun z hz => test_shift rows hz)⟩


theorem smart_sound (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    smartWalk factor pick stop d s=true → impossible s := by
  induction d generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · intro a P C h64 Q fit
      exact impossible_above (divisors C) h64 fit ha
  | succ d ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · intro a P C h64 Q fit
        exact impossible_above (divisors C) h64 fit ha
    · cases e : pick s with
      | none =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact branch_sound factor ok (fun t ht => ih t (test_branch cont ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor (test_offer ok) (fun t ht => ih t (test_branch cont ht))

end OMA.Closed257Single.Search

namespace OMA.Closed257Single.Search

/-- A prime divisor of a shifted term has only one place in the squarefree
product on the right. This works directly with the abstract divisibility
hypothesis, without assuming an underlying unitary perfect number. -/
theorem ledger_facts {P : Finset ℕ} {a : ℕ}
    (pr : ∀ p∈P, p.Prime ∧ 3<p)
    (ledger : (∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) :
    Divisors P ∧ (∀p∈P,¬547∣p+1) ∧ ∑p∈P,cost p≤7 := by
  let V := P.erase 547
  have vpr (p : ℕ) (h : p∈V) := pr p (Finset.mem_erase.mp h).2
  have cop (q : ℕ) (hq : q.Prime) (gt : 3<q) : q.Coprime (2^a*3^7) := by
    have c2 := hq.coprime_iff_not_dvd.mpr (fun dv : q∣2 => (not_lt_of_ge
      (Nat.le_of_dvd (by decide : 0<2) dv)) (by omega : 2<q))
    have c3 := hq.coprime_iff_not_dvd.mpr (fun dv : q∣3 => (not_lt_of_ge
      (Nat.le_of_dvd (by decide : 0<3) dv)) gt)
    exact (c2.pow_right _).mul_right (c3.pow_right _)
  have member {q : ℕ} (hq : q.Prime) (gt : 3<q) {p : ℕ} (hp : p∈P) (dv : q∣p+1) : q∈V := by
    have whole := (dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)).trans ledger
    have part := (cop q hq gt).dvd_of_dvd_mul_left whole
    obtain ⟨r,hr,div⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp part
    rwa [(Nat.prime_dvd_prime_iff_eq hq (vpr r hr).1).mp div]
  have sf : Squarefree (∏p∈V,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq different
      change IsRelPrime p q
      intro d pd qd
      have one := (vpr p hp).1.coprime_iff_not_dvd.mpr
        (fun dv => different ((Nat.prime_dvd_prime_iff_eq (vpr p hp).1 (vpr q hq).1).mp dv))
      have both := Nat.dvd_gcd pd qd
      rw [show Nat.gcd p q=1 from one] at both
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp both)
    · intro p hp
      exact (vpr p hp).1.squarefree
  have square {q : ℕ} (hq : q.Prime) (gt : 3<q) : ¬q*q∣(∏p∈P,(p+1)) := by
    intro dv
    have cop2 : (q*q).Coprime (2^a*3^7) := (cop q hq gt).mul_left (cop q hq gt)
    have unit := sf q (cop2.dvd_of_dvd_mul_left (dv.trans ledger))
    have := Nat.isUnit_iff.mp unit
    omega
  have rules : Divisors P := by
    refine ⟨pr,?_,?_,?_⟩
    · exact fun q hq gt p hp dv => (Finset.mem_erase.mp (member hq gt hp dv)).2
    · intro q hq gt p hp r hr d1 d2
      by_contra ne
      have sub : ({p,r} : Finset ℕ)⊆P := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
      have parts := Finset.prod_dvd_prod_of_subset _ _ (fun j : ℕ => j+1) sub
      rw [Finset.prod_pair ne] at parts
      exact square hq gt ((Nat.mul_dvd_mul d1 d2).trans parts)
    · exact fun q hq gt p hp dv => square hq gt (dv.trans (Finset.dvd_prod_of_mem _ hp))
  refine ⟨rules,fun p hp dv => (Finset.mem_erase.mp (member (by norm_num : Nat.Prime 547)
    (by decide) hp dv)).1 rfl,?_⟩
  have localCost (p : ℕ) : 3^(cost p)∣p+1 := by
    unfold cost
    split <;> (first | assumption | skip)
    all_goals repeat' first | (split <;> (first | assumption | skip))
    all_goals simp_all
  have total : 3^(∑p∈P,cost p)∣∏p∈P,(p+1) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => localCost p)
  by_contra! excess
  have hd := ((Nat.pow_dvd_pow 3 (by omega : 8≤∑p∈P,cost p)).trans total).trans ledger
  have swapped : 2^a*3^7*(∏p∈P.erase 547,p)=3^7*(2^a*∏p∈V,p) := by dsimp only [V]; ring
  rw [swapped] at hd
  have wrapped : 3^7*3∣3^7*(2^a*∏p∈V,p) := hd
  have one := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^7) wrapped
  rcases Nat.prime_three.dvd_mul.mp one with two|some
  · have := Nat.prime_three.dvd_of_dvd_pow two
    norm_num at this
  · obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp some
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (vpr p hp).1).mp dv
    have := (vpr p hp).2
    omega

theorem ledger_mass {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (close : 2^69*4374*(∏p∈P,p)≤(2^69+1)*2188*∏p∈P,(p+1)) :
    lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper := by
  let n : ℚ := ∏p∈P,((p:ℚ)+1)
  let d : ℚ := ∏p∈P,(p:ℚ)
  have dp : 0<d := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
  have exactRatio : (∏p∈P,ab p)=n/d := by simp only [ab,Finset.prod_div_distrib,n,d]
  have high : 2188*n<4374*d := by
    have cast := (show ((2188*(∏p∈P,(p+1)):ℕ):ℚ)<((4374*(∏p∈P,p):ℕ):ℚ) by exact_mod_cast strict)
    push_cast at cast
    exact cast
  have low : (2:ℚ)^69*4374*d≤(2^69+1)*2188*n := by
    have cast := (show ((2^69*4374*(∏p∈P,p):ℕ):ℚ)≤(((2^69+1)*2188*(∏p∈P,(p+1)):ℕ):ℚ) by exact_mod_cast close)
    push_cast at cast
    norm_num [n,d]
    exact cast
  rw [exactRatio]
  constructor
  · apply (le_div_iff₀ dp).mpr
    dsimp only [lower,upper]
    field_simp
    norm_num at low ⊢
    linarith only [low]
  · dsimp only [upper]
    exact (div_lt_div_iff₀ dp (by norm_num)).mpr (by linarith only [high])

theorem finish (result : impossible initial) {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P) (no19 : 19∉P) (closed : ∀p∈P,¬257∣p+1)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*∏p∈P,p := by
  by_contra! close
  obtain ⟨a,ledger⟩ := ledger
  obtain ⟨rules,ends,total⟩ := ledger_facts pr ledger
  have consumed : ∑p∈core,cost p=5 := by decide
  have split := Finset.sum_sdiff (f:=cost) base
  let C : Conditions 64 P := ⟨base,no19,closed,rules,ends,by omega,ledger_mass pr strict close⟩
  exact result C (by decide) core (start C)

end OMA.Closed257Single.Search

namespace OMA.Closed257Single.Search


end OMA.Closed257Single.Search
namespace OMA.Closed257Single.Search

theorem sound_certificate {s : State} (checked : Certified s) : impossible s := by
  intro a P C ha Q fit
  have sealed : impossible s := @checked (fun t => impossible t) (fun factor pick stop d t stored pass =>
    @smart_sound factor pick stop stored d t pass)
  exact @sealed a P C ha Q fit

end OMA.Closed257Single.Search

namespace OMA.Closed257Single.R0000
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨8191,[17,79,127,823,1951,8191],0,83260348749520328107773798603816960,41652771890849608453497370041269065⟩
def frontier : List State := []
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 107872255 (branch 4421623 (branch 557055 (branch 138175 (branch 62431 (branch 32511 (branch 20065 (branch 16383 (branch 16255 3 5) (branch 17271 3 (branch 17407 3 13))) (branch 26335 (branch 20223 5 3) (branch 27981 5 (branch 31215 3 3)))) (branch 40447 (branch 32767 (branch 32763 3 3) (branch 34815 7 (branch 40131 3 3))) (branch 52671 (branch 42973 11 (branch 42975 7 3)) (branch 55963 3 (branch 62427 191 3))))) (branch 85947 (branch 66333 (branch 65523 (branch 65023 149 7) (branch 65527 3 (branch 65535 7 3))) (branch 69087 (branch 69085 3 5) (branch 69631 3 (branch 80895 179 3)))) (branch 124863 (branch 105343 (branch 85951 3 23) (branch 111927 7 (branch 124855 3 5))) (branch 131047 (branch 130033 3 (branch 130047 17 3)) (branch 131055 7 (branch 138171 3 3)))))) (branch 321051 (branch 249711 (branch 171895 (branch 160525 (branch 139263 5 3) (branch 160527 5 (branch 161791 3 7))) (branch 209041 (branch 171903 5 3) (branch 210687 7 (branch 223855 3 5)))) (branch 262143 (branch 260095 (branch 260067 3 3) (branch 262095 5 (branch 262141 3 11))) (branch 278493 (branch 265335 3 (branch 276351 3 3)) (branch 278527 3 (branch 308257 223 281))))) (branch 499455 (branch 343807 (branch 323583 (branch 321055 3 5) (branch 341121 3 (branch 343791 3 3))) (branch 421375 (branch 418083 89 3) (branch 447711 5 (branch 499453 3 19)))) (branch 524283 (branch 520191 (branch 520135 3 5) (branch 524191 3 (branch 524223 19 3))) (branch 530667 (branch 530637 3 (branch 530665 3 5)) (branch 530671 3 (branch 556953 29 3))))))) (branch 2096883 (branch 1061331 (branch 998847 (branch 687583 (branch 642111 (branch 642103 3 7) (branch 647167 3 (branch 682243 37 37))) (branch 836167 (branch 687615 13 3) (branch 842751 71 (branch 998845 3 5)))) (branch 1048383 (branch 998911 (branch 998907 3 3) (branch 1040271 967 (branch 1040383 3 17))) (branch 1048567 (branch 1048441 3 (branch 1048443 17 3)) (branch 1048575 13 (branch 1061275 3 5))))) (branch 1375167 (branch 1113907 (branch 1061343 (branch 1061335 3 5) (branch 1105405 3 (branch 1105407 5 3))) (branch 1113975 (branch 1113973 73 7) (branch 1284207 3 (branch 1294335 3 3)))) (branch 1997691 (branch 1672335 (branch 1375231 3 11) (branch 1790845 3 (branch 1790847 5 3))) (branch 1997823 (branch 1997695 3 (branch 1997815 5 5)) (branch 2080767 3 (branch 2096767 3 233)))))) (branch 3211345 (branch 2122687 (branch 2097147 (branch 2096895 (branch 2096887 3 13) (branch 2097135 3 (branch 2097145 3 5))) (branch 2122551 (branch 2097151 3 7) (branch 2122663 3 (branch 2122671 31 3)))) (branch 2227951 (branch 2210815 (branch 2210811 7 3) (branch 2227815 5 (branch 2227947 3 3))) (branch 2568445 (branch 2228223 11 (branch 2568415 3 5)) (branch 2568447 5 (branch 2728941 3 3))))) (branch 4193535 (branch 3581695 (branch 3371005 (branch 3344671 5 11) (branch 3371007 5 (branch 3581691 3 3))) (branch 3995391 (branch 3995383 5 7) (branch 3995631 3 (branch 4161535 3 5)))) (branch 4194291 (branch 4193775 (branch 4193767 3 41) (branch 4193787 3 (branch 4193791 3 7))) (branch 4245327 (branch 4194295 3 (branch 4194303 5 3)) (branch 4245343 3 (branch 4245375 37 3)))))))) (branch 20709375 (branch 8912827 (branch 8323071 (branch 5177343 (branch 4456443 (branch 4455903 (branch 4455895 19 5) (branch 4456413 3 (branch 4456441 3 11))) (branch 5136831 (branch 4456447 3 59) (branch 5136891 3 (branch 5177341 3 13)))) (branch 7163391 (branch 6422691 (branch 5457883 3 19) (branch 6742011 3 (branch 6742015 3 5))) (branch 7991263 (branch 7990767 3 (branch 7990783 3 59)) (branch 7991293 7 (branch 7991295 2647 3))))) (branch 8388607 (branch 8387583 (branch 8387535 (branch 8387071 3 7) (branch 8387551 3 (branch 8387575 137 5))) (branch 8388543 (branch 8388541 3 7) (branch 8388583 3 (branch 8388591 7 3)))) (branch 8843247 (branch 8490655 (branch 8490207 47 3) (branch 8490687 5 (branch 8490717 3 3))) (branch 8911773 (branch 8911261 3 (branch 8911263 53 3)) (branch 8911791 3 (branch 8911807 3 937)))))) (branch 16775071 (branch 13484031 (branch 10354683 (branch 8912895 (branch 8912883 7 3) (branch 10273663 3 (branch 10273783 23 13))) (branch 10915767 (branch 10354687 3 7) (branch 13482385 3 (branch 13484023 5 7)))) (branch 15981567 (branch 14326767 (branch 14326765 3 5) (branch 14326783 3 (branch 15981535 29 5))) (branch 15982591 (branch 15982527 3 (branch 15982587 3 3)) (branch 16646143 19 (branch 16774143 113 3))))) (branch 16981435 (branch 16777087 (branch 16775151 (branch 16775103 1447 3) (branch 16775167 3 (branch 16777083 1531 3))) (branch 16777215 (branch 16777167 71 3) (branch 16980381 3 (branch 16981311 3 3)))) (branch 17825655 (branch 17822523 (branch 17686495 5 5) (branch 17822527 3 (branch 17823547 181 7))) (branch 20547327 (branch 17825773 3 (branch 17825775 7 3)) (branch 20547567 3 (branch 20709367 3 7))))))) (branch 43663071 (branch 33554175 (branch 28653535 (branch 26963125 (branch 25689121 (branch 21831535 3 5) (branch 25690765 19 (branch 25690767 5 3))) (branch 26968047 (branch 26964771 5 3) (branch 26968063 3 (branch 28653531 643 3)))) (branch 31965175 (branch 31963071 (branch 28653567 5 3) (branch 31963135 3 (branch 31965055 5 5))) (branch 33550207 (branch 31965183 5 (branch 33550143 3 3)) (branch 33550303 761 (branch 33550335 29 3))))) (branch 35651481 (branch 33960763 (branch 33554365 (branch 33554335 3 5) (branch 33554367 5 (branch 33554431 3 31))) (branch 33962871 (branch 33962623 1163 47) (branch 35372991 3 (branch 35647095 3 3)))) (branch 35651581 (branch 35651535 (branch 35651533 3 17) (branch 35651547 3 (branch 35651551 3 13))) (branch 41095135 (branch 35651583 7 (branch 41094655 3 5)) (branch 41418735 5 (branch 41418751 3 11)))))) (branch 67108333 (branch 57307135 (branch 53929543 (branch 51381531 (branch 51378243 3 3) (branch 51381535 3 (branch 53926251 5 3))) (branch 53936127 (branch 53936095 19 5) (branch 57307063 3 (branch 57307071 11 3)))) (branch 67096573 (branch 63930111 (branch 63926271 5 3) (branch 63930351 3 (branch 63930367 3 3109))) (branch 67100415 (branch 67096575 397 (branch 67100287 3 29)) (branch 67100607 3 (branch 67100671 3 11))))) (branch 71303071 (branch 67108863 (branch 67108671 (branch 67108335 17 3) (branch 67108731 3 (branch 67108735 3 5))) (branch 67925743 (branch 67925247 3 3) (branch 70745983 29 (branch 71303067 7 3)))) (branch 82189311 (branch 71303103 (branch 71303095 7 5) (branch 71303163 3 (branch 71303167 3 13))) (branch 107852503 (branch 102756487 3 (branch 102763063 107 13)) (branch 107859087 11 (branch 107872191 3 3))))))))) (branch 2281699327 (branch 511442943 (branch 255674643 (branch 134217343 (branch 132112897 (branch 127837323 (branch 114614143 (branch 114614127 5 3) (branch 114614271 7 (branch 127837321 3 47))) (branch 127852543 (branch 127852287 3 3) (branch 127860703 7 (branch 127860735 23 3)))) (branch 134201215 (branch 134193151 (branch 134193147 7 3) (branch 134200575 1381 (branch 134200831 3 41))) (branch 134216671 (branch 134201343 5 (branch 134216667 3 3)) (branch 134216701 229 (branch 134216703 31 3))))) (branch 164378623 (branch 142606135 (branch 134217471 (branch 134217463 13 19) (branch 134217727 3 (branch 141491967 7 3))) (branch 142606191 (branch 142606143 5 3) (branch 142606207 3 (branch 142606335 131 3)))) (branch 215742865 (branch 205526127 (branch 205512975 7907 3) (branch 215705007 3 (branch 215718175 3 5))) (branch 229228255 (branch 215744383 5 (branch 215744511 101 3)) (branch 229228287 5 (branch 255673873 3 7)))))) (branch 285212287 (branch 268402431 (branch 264225795 (branch 255704575 (branch 255674647 3 23) (branch 255705087 5 (branch 255721407 3 3))) (branch 268386303 (branch 268386295 3 5) (branch 268401151 3 (branch 268401663 17 3)))) (branch 268433407 (branch 268433335 (branch 268402687 3 7) (branch 268433343 5 (branch 268433403 3 3))) (branch 268434943 (branch 268434687 11 (branch 268434927 3 3)) (branch 268435455 7 (branch 285212271 3 3))))) (branch 431488767 (branch 411025951 (branch 285212415 (branch 285212383 19 17) (branch 313186225 3 (branch 328757247 5 3))) (branch 431410015 (branch 411052255 7 5) (branch 431436351 5 (branch 431485731 3 3)))) (branch 511349287 (branch 458456511 (branch 431489023 3 7) (branch 458456575 3 (branch 511347747 5 3))) (branch 511410175 (branch 511349295 37 (branch 511409151 3 3)) (branch 511439041 5 (branch 511442815 29 5))))))) (branch 1073733613 (branch 862867765 (branch 536869887 (branch 536805375 (branch 536772607 (branch 536772591 3 3) (branch 536802303 7 (branch 536803327 3 5197))) (branch 536866687 (branch 536866671 3 3) (branch 536866815 7 (branch 536869375 3 5)))) (branch 570424831 (branch 570424543 (branch 536870911 3 233) (branch 570424575 13 (branch 570424767 3 3))) (branch 822051903 (branch 626372451 31 (branch 657514495 3 5)) (branch 822104511 3 (branch 862820031 3 3))))) (branch 1022878083 (branch 916913023 (branch 862976401 (branch 862872703 5 7) (branch 862977535 7 (branch 862978047 5 3))) (branch 1022695495 (branch 916913151 13 3) (branch 1022698575 5 (branch 1022820351 3 3)))) (branch 1056903181 (branch 1022885881 (branch 1022885631 3 3) (branch 1022885883 19 (branch 1022885887 3 7417))) (branch 1073545215 (branch 1056903183 31 (branch 1073545183 3 1483)) (branch 1073610751 3 (branch 1073733375 19 3)))))) (branch 2045390991 (branch 1252744903 (branch 1073741823 (branch 1073733631 (branch 1073733615 29 3) (branch 1073738751 8941 (branch 1073739775 3 5))) (branch 1140849151 (branch 1140849087 3 3) (branch 1140849535 13 (branch 1140849663 5 3)))) (branch 1725640063 (branch 1315028991 (branch 1314868465 21589 5) (branch 1644103807 3 (branch 1644209023 4799 19))) (branch 1725955071 (branch 1725745407 7 (branch 1725951157 3 7)) (branch 1725956095 3 (branch 1833826047 5 3))))) (branch 2147221503 (branch 2045771775 (branch 2045771263 (branch 2045640703 3 89) (branch 2045771763 659 (branch 2045771767 3 13))) (branch 2113806367 (branch 2113806363 3 3) (branch 2147090367 17 (branch 2147090431 3 7247)))) (branch 2147467231 (branch 2147466687 (branch 2147466685 3 5) (branch 2147466751 3 (branch 2147467227 31 3))) (branch 2281698175 (branch 2147467263 7 (branch 2147479551 3 3)) (branch 2281698303 5 (branch 2281699071 3 3)))))))) (branch 17176690693 (branch 5260115967 (branch 4294180735 (branch 3451910143 (branch 2630057983 (branch 2505489807 (branch 2505329281 61 7) (branch 2629576405 3 (branch 2629736931 5 3))) (branch 3288418047 (branch 3288207615 7 3) (branch 3451280127 3 (branch 3451490815 3 5)))) (branch 4091281407 (branch 3667651765 (branch 3451912191 11 3) (branch 3667652095 5 (branch 4090781983 5 281))) (branch 4091543535 (branch 4091542527 3 (branch 4091543527 3 17)) (branch 4227612727 3 (branch 4227612735 13 3))))) (branch 4294955007 (branch 4294933503 (branch 4294443007 (branch 4294180863 5 3) (branch 4294933371 33601 (branch 4294933375 3 5))) (branch 4294934463 (branch 4294934455 3 5) (branch 4294934527 3 (branch 4294955005 13 5)))) (branch 4563396607 (branch 4294967293 (branch 4294959103 3 59) (branch 4294967295 9241 (branch 4563396351 3 3))) (branch 5010658563 (branch 4563398143 7 (branch 4563398655 14387 3)) (branch 5259152811 3 (branch 5259473863 3 7)))))) (branch 8589867007 (branch 8182562815 (branch 6903820287 (branch 6902560255 (branch 6576415231 3 23) (branch 6902981631 5 (branch 6903770065 3 5))) (branch 7335303531 (branch 6903824383 3 113) (branch 7335304191 3 (branch 8181563967 3 3)))) (branch 8455225471 (branch 8183087055 (branch 8183085055 5 5) (branch 8183087071 3 (branch 8455225455 17 3))) (branch 8588886015 (branch 8588361471 7 (branch 8588361727 3 11)) (branch 8589866743 3 (branch 8589866751 17 3))))) (branch 9126796287 (branch 8589918207 (branch 8589868927 (branch 8589868911 43 3) (branch 8589910011 761 (branch 8589910015 3 5))) (branch 8589934591 (branch 8589934587 3 3) (branch 9126792703 7 (branch 9126793215 7 3)))) (branch 14670608383 (branch 10520231935 (branch 10518305623 3 7) (branch 13807640575 5 (branch 13807648767 5 3))) (branch 16366170111 (branch 16363127935 96821 (branch 16365125631 5 3)) (branch 16366174111 3 (branch 16910450911 7 42323))))))) (branch 68706697251 (branch 32732348223 (branch 17179836415 (branch 17179733503 (branch 17176723455 (branch 17176722943 263 23) (branch 17177772031 3 (branch 17179733487 7 3))) (branch 17179737823 (branch 17179734015 17 3) (branch 17179820023 59 (branch 17179820031 29 3)))) (branch 18253592575 (branch 17179869183 (branch 17179869175 5 5) (branch 18253585407 3 (branch 18253586431 3 15263))) (branch 27615281151 (branch 21036611247 5 (branch 21040463871 3 3)) (branch 29341216767 3 (branch 32732340223 3 11))))) (branch 34359640063 (branch 34353446911 (branch 34353348625 (branch 33820901823 3 3) (branch 34353381387 5 (branch 34353445887 3 3))) (branch 34359467007 (branch 34359466975 7 5) (branch 34359468031 3 (branch 34359640047 7 3)))) (branch 36507185151 (branch 34359738351 (branch 34359672831 7 3) (branch 34359738367 3 (branch 36507170815 31 5))) (branch 65460502527 (branch 42073222495 3 (branch 65452511743 5 977)) (branch 65464680447 3 (branch 67641803647 3 11)))))) (branch 146010865687 (branch 73005432843 (branch 68719280095 (branch 68711088127 (branch 68706893823 3 3) (branch 68718933951 11 (branch 68718951295 3 5))) (branch 68719476703 (branch 68719280127 5 3) (branch 68719476735 17 (branch 69551690293 3 1721)))) (branch 135283607295 (branch 73014370303 (branch 73014345727 3 93077) (branch 130905023487 7 (branch 130921005055 3 5))) (branch 137438953407 (branch 137422176255 3 (branch 137437902591 3 3)) (branch 137438953471 3 (branch 139103380587 223 3))))) (branch 523620093951 (branch 274875805183 (branch 261810046975 (branch 146028691455 167 3) (branch 261842010111 5 (branch 274844352511 3 23))) (branch 278206761175 (branch 274877906815 7 (branch 274877906943 5 3)) (branch 292021731375 5 (branch 292057382911 3 7)))) (branch 549751610367 (branch 541134429181 (branch 523684020223 3 7) (branch 541134429183 271549 (branch 549688705023 3 3))) (branch 556413522351 (branch 549755813631 3 (branch 549755813887 3 7)) (branch 584043462751 3 (branch 584114765823 7 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%4194303
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 269183527472582094454891287325066
  let w1 : ℕ := 101412827781409042953011470934421
  let w2 : ℕ := 20286124708599206022385489104170
  let w3 : ℕ := 610859002238040212952859739358691
  let w4 : ℕ := 27043264923104703563791791050683
  let w5 : ℕ := 6338301382155062435152289454735
  let w6 : ℕ := 13521712923070810754975254200588
  let w7 : ℕ := 432692367722428817632618386793450
  let w8 : ℕ := 44541803079398008088631404128004
  let w9 : ℕ := 178263875684510432881925356082
  let w10 : ℕ := 419745928526659856648479728188
  let w11 : ℕ := 719581718948335891172270511687
  let w12 : ℕ := 649116964274299081661562579689115
  let w13 : ℕ := 190893459616931975925385233364590
  let w14 : ℕ := 32405198989999812291359736549
  let w15 : ℕ := 44076965344834040415134187669
  let w16 : ℕ := 44142797215095239897462221587
  let w17 : ℕ := 60156502117329774206934781082
  let w18 : ℕ := 32858978412655449963437609243
  let w19 : ℕ := 1833771331291419322419818113718
  let w20 : ℕ := 46063776420250390820362157536
  let w21 : ℕ := 22270911326396351431685901731786
  let w22 : ℕ := 6634547467825109910022639006101
  let w23 : ℕ := 515470046206457868378636508944
  let w24 : ℕ := 170326541319070367064965321395985
  let w25 : ℕ := 101434539161482463074497317455
  let w26 : ℕ := 10533531578735293569333440462242
  let w27 : ℕ := 524062120190968466003900832727
  let w28 : ℕ := 90516798532823041168235035083
  let w29 : ℕ := 20149788661756929585296666679306
  let w30 : ℕ := 38087267268207119219788733862
  let w31 : ℕ := 19687443294545775689930051421243
  let w32 : ℕ := 729607656717547945569770451429
  let w33 : ℕ := 45989715570296081174596018523
  let w34 : ℕ := 12210132409688230728251381562379
  let w35 : ℕ := 6554033597411626656148106712704
  let w36 : ℕ := 8673470547311823051608284636910
  let w37 : ℕ := 19821482481453078113815957605563
  let w38 : ℕ := 11737812555147844718780814688893
  let w39 : ℕ := 6624797520880066017462076324032
  let w40 : ℕ := 3254121028016602915916921546720
  let w41 : ℕ := 3195092464137815051229381465479
  let w42 : ℕ := 4019075818962804708441594495371
  let w43 : ℕ := 347099930199960997393682624704910
  let w44 : ℕ := 1816818411110541846299497056088372
  let w45 : ℕ := 6878599216628622284628011526522
  let w46 : ℕ := 23861658691888028703128299483648
  let w47 : ℕ := 212381667024048781949165943669300
  let w48 : ℕ := 274549239017008301824055573833423
  let w49 : ℕ := 3548482941372595600903799752726
  let w50 : ℕ := 486379818456362793362144020098
  let w51 : ℕ := 26551055802157969370476770830416
  let w52 : ℕ := 11827662374132568704565575479543
  let w53 : ℕ := 30030050750233176362078509083107
  let w54 : ℕ := 5829382818231880615374797858191
  let w55 : ℕ := 2596475286622014875841085487422540
  let w56 : ℕ := 18010842894541577719563822182102
  let w57 : ℕ := 271433212902012667113464478883
  let w58 : ℕ := 47549268117770739512348758269138
  let w59 : ℕ := 2335313138816181216893541083242
  let w60 : ℕ := 95703372330871965719554461436
  let w61 : ℕ := 5668647815771867722809657831263
  let w62 : ℕ := 45056216523742495141226993135062
  let w63 : ℕ := 1524997288859507838932019073232
  let w64 : ℕ := 36732002239757707720453856140588
  let w65 : ℕ := 908933326937273185178840436379
  let w66 : ℕ := 2660171552830324227091191649376
  let w67 : ℕ := 444593579413242550533330381545560
  let w68 : ℕ := 4838595222885071869636720937367
  let w69 : ℕ := 51487112298777880072596294238565
  let w70 : ℕ := 58577800345724789103547025267874
  let w71 : ℕ := 33829710419468238932983142469907
  let w72 : ℕ := 102105840880051665731235461408269
  let w73 : ℕ := 129920147054830427272875504595555
  let w74 : ℕ := 53439192324544686451645440562389
  let w75 : ℕ := 2503354493544598686373900733686
  let w76 : ℕ := 5281844374085786913216027949060
  let w77 : ℕ := 5988436648620795338188618601851
  let w78 : ℕ := 2484271898199720028296283628549
  let w79 : ℕ := 5507376154265188828684901640607
  let w80 : ℕ := 41761176761706202870229421314089
  let w81 : ℕ := 32875987573038347770263544445221
  let w82 : ℕ := 83932229394485878210410628800845
  let w83 : ℕ := 2336687616933359544297545278128
  let w84 : ℕ := 1331560885254471999822214330482
  let w85 : ℕ := 132058973973540834150433020037008
  let w86 : ℕ := 3724405874310138191903544112686
  let w87 : ℕ := 12534697297470151645220974808015
  let w88 : ℕ := 4030218718926272109483024677436
  let w89 : ℕ := 63337361737651945566883333059302
  let w90 : ℕ := 126147028744676921372324883589423
  let w91 : ℕ := 18008056359349062267119811268742
  let w92 : ℕ := 9380505863745418884746563803206
  let w93 : ℕ := 10948781930611546365961475293115
  let w94 : ℕ := 32330033774991490809440878760440
  let w95 : ℕ := 2893777515689115359780045588005
  let w96 : ℕ := 19360758432632588721780906983421
  let w97 : ℕ := 84778878207681758893710256578837
  let w98 : ℕ := 20576744511176672748400925259630
  let w99 : ℕ := 72100993007120731553303809331570
  let w100 : ℕ := 5837507766593923573120282263732
  let w101 : ℕ := 194805787755417311857620451048728
  let w102 : ℕ := 631727756193802627223947505087721
  let w103 : ℕ := 64304845123390434345399656506227
  let w104 : ℕ := 86637120830531878018230282714851
  let w105 : ℕ := 53309198078911173855328071814919
  let w106 : ℕ := 19304973422569242932286075921368
  let w107 : ℕ := 5883781206075780794940803075421
  let w108 : ℕ := 693976524147552527064803609419172
  let w109 : ℕ := 304178915206684294520316465649170
  let w110 : ℕ := 46397581326908482465956019335523
  let w111 : ℕ := 45848898952432228024786178842846
  let w112 : ℕ := 37368334249116007342206652153257
  let w113 : ℕ := 216372355820277175233723693021821
  let w114 : ℕ := 7992788100264879959997219583068
  let w115 : ℕ := 14900981804487180473727392512765
  let w116 : ℕ := 91897955014913184195102367671571
  let w117 : ℕ := 53021913601423682306922508568480
  let w118 : ℕ := 100490404683378567225340548098806
  let w119 : ℕ := 100912116330131230645473512290392
  let w120 : ℕ := 78623113163177398683941837006920
  let w121 : ℕ := 174229255145898815053396434301220
  let w122 : ℕ := 101508599986325985642224061031
  let w123 : ℕ := 76870828498560932768057896115489
  let w124 : ℕ := 20012008234161830874499187653367
  let w125 : ℕ := 113307500766168370905792603374484
  let w126 : ℕ := 3181554633548726556071381407232
  let w127 : ℕ := 69186468296283573789956769418560
  let w128 : ℕ := 78159074876196701210354922156351
  let w129 : ℕ := 74583540892907878529612111776873
  let w130 : ℕ := 31324182870623819272410480496420
  let w131 : ℕ := 76371307884552289869983516966612
  let w132 : ℕ := 70260815119502425953822357999524
  let w133 : ℕ := 112460613006857367225525819420066
  let w134 : ℕ := 145752491871805888338885724823955
  let w135 : ℕ := 2597789181514248234713933722234
  let w136 : ℕ := 3873775902028376980905667859847
  let w137 : ℕ := 19351007994714192096109637780845
  let w138 : ℕ := 38757619737516388666854971953858
  let w139 : ℕ := 2457081083584272379186224546194
  let w140 : ℕ := 148994407240784664324159365036285
  let w141 : ℕ := 2657416796275007171714019235930
  let w142 : ℕ := 12728551433121983209441507709343
  let w143 : ℕ := 2661351552454807118382237136940
  let w144 : ℕ := 332729867739632452264442009192
  let w145 : ℕ := 1212561573457452895308695787107513
  let w146 : ℕ := 2826371142929307160997100116103397
  let w147 : ℕ := 367956251448912306697472719802
  let w148 : ℕ := 2126949405817573468843269802133
  let w149 : ℕ := 14355912910019599113176888416409
  let w150 : ℕ := 62282835818922803162655781723821
  let w151 : ℕ := 19405406297921752552587547193025
  (branch 1575661 (branch 749524 (branch 383548 (branch 246307 (branch 96508 (branch 53659 (offerAt 45517 ⟨2228221,102729892,2147483646,w39,[(823,w39),(15607,w39),(80263,w39),(524221,w39),(524287,w4),(1114111,w8)]⟩) (branch 92023 (offerAt 53659 ⟨524287,13218157,2147483646,w69,[(17,w3),(823,w0),(80263,w69),(262111,w69),(499423,w69)]⟩) (offerAt 92023 ⟨33554167,1621373044,2147483646,w10,[(823,w10),(16381,w10),(80263,w10),(1048573,w10),(3995647,w10),(4194271,w10),(8912887,w10)]⟩))) (branch 189244 (branch 162679 (offerAt 96508 ⟨4357068,209139343,2147483646,w40,[(823,w40),(8191,w40),(15607,w40),(80263,w40),(1114111,w8),(4194271,w6)]⟩) (offerAt 162679 ⟨1048573,11618134,2147483646,w70,[(17,w3),(823,w0),(80263,w70),(499423,w70),(524287,w70),(1048447,w113)]⟩)) (branch 215395 (offerAt 189244 ⟨1048573,20117368,2147483646,w71,[(79,244133153783326507076110347747265),(127,109161863539468239206965690913133),(823,w0),(16381,w71),(131071,w1),(265333,w71),(1048573,w71)]⟩) (offerAt 215395 ⟨8912887,371128462,2147483646,w19,[(823,w19),(16381,w2),(80263,w19),(1048573,w19),(1114111,w19),(3995647,w19),(4194271,w6)]⟩)))) (branch 271837 (branch 250930 (offerAt 246307 ⟨524287,6665287,2147483646,w72,[(17,640364856665566657631618114771355),(79,202274082630268499295873879606114),(127,180526789120052691665960534466948),(823,w0),(15607,w72),(131071,w72),(524221,w72)]⟩) (branch 255553 (offerAt 250930 ⟨4455631,213003142,2147483646,w41,[(80263,w41),(1048573,w41),(1685503,w41),(3995647,w41),(4194271,w6),(4455631,w142)]⟩) (offerAt 255553 ⟨7163383,169333639,2147483646,w42,[(15607,w42),(80263,w42),(524221,w42),(524287,w4),(895423,w42)]⟩))) (branch 333799 (branch 293296 (offerAt 271837 ⟨3995647,85147351,2147483646,w114,[(823,w115),(1951,w115),(16381,w2),(80263,w114),(131071,w1),(1048573,w114),(1114111,w8)]⟩) (offerAt 293296 ⟨524287,7405657,2147483646,w116,[(17,642916828131851278015651388205530),(79,207378025562837740063940426474463),(127,177974817653768071281927261032774),(823,w0),(15607,w116),(131071,w1),(262111,w116),(524287,w7)]⟩)) (branch 362710 (offerAt 333799 ⟨524287,5238331,2147483646,w73,[(17,w3),(823,w0),(16381,w73),(80263,w73),(249727,w73)]⟩) (offerAt 362710 ⟨33548287,945778243,2147483646,w11,[(16381,w11),(80263,w11),(524287,w11),(1685503,w11),(2228221,w11),(3995647,w11),(4194271,w6)]⟩))))) (branch 512371 (branch 441508 (branch 389551 (offerAt 383548 ⟨1073733343,14774401639,2147483646,w20,[(16381,w20),(80263,w20),(1048573,w9),(7163383,w20),(33554167,w20),(255721471,w20)]⟩) (branch 394312 (offerAt 389551 ⟨524287,12835537,2147483646,w117,[(17,w3),(823,w0),(15607,w74),(80263,w117),(524221,w117)]⟩) (offerAt 394312 ⟨132667,1960717,524286,w43,[(17,w3),(79,w43),(127,w43),(823,w43),(1951,w44),(16381,w43)]⟩))) (branch 455515 (branch 452272 (offerAt 441508 ⟨7163383,271861111,2147483646,w75,[(1951,5402676491372024640099030132590),(16381,w2),(80263,w75),(895423,w75),(1048573,w75),(4194271,w6)]⟩) (offerAt 452272 ⟨2684370,128849827,2147483646,w76,[(823,w76),(80263,w76),(262111,w76),(499423,w77),(524287,w4),(1114111,w8)]⟩)) (branch 478699 (offerAt 455515 ⟨4194271,98939437,2147483646,w45,[(1951,w45),(16381,w2),(80263,w45),(131071,w45),(524287,w4),(1685503,w45),(2228221,w21)]⟩) (offerAt 478699 ⟨524287,6772435,2147483646,w118,[(17,w3),(823,w0),(8191,w12),(15607,w118),(80263,w118),(524287,w7)]⟩)))) (branch 613594 (branch 555496 (branch 521272 (offerAt 512371 ⟨524287,6744133,2147483646,w119,[(17,640663287803046766403058602050825),(79,202870944905228716838754854165052),(127,180228357982572582894520047187479),(823,w0),(131071,w1),(262111,w119),(499423,w119)]⟩) (offerAt 521272 ⟨4194271,102578923,2147483646,w22,[(823,w22),(8191,w22),(15607,w22),(80263,w22),(131071,w22),(1114111,w8)]⟩)) (branch 594136 (offerAt 555496 ⟨7163383,273949375,2147483646,w78,[(80263,w78),(262111,w78),(499423,w77),(524287,w4),(895423,w78)]⟩) (offerAt 594136 ⟨4455631,123573316,2147483646,w79,[(17,w46),(823,w79),(16381,w2),(80263,w79),(131071,w5),(249727,w79)]⟩))) (branch 677833 (branch 666586 (offerAt 613594 ⟨63918661,1320279886,2147483646,w23,[(1951,w143),(16381,w23),(80263,w23),(131071,w5),(1048573,w23),(1114111,w23),(1685503,w23)]⟩) (offerAt 666586 ⟨132667,3204442,524286,w47,[(17,w3),(79,w47),(127,w47),(823,w0),(1951,w44),(16381,w47),(131071,w47)]⟩)) (branch 695773 (offerAt 677833 ⟨524287,8656039,2147483646,w120,[(79,214015446488705632819520691806788),(127,139279570834089113463555346853609),(823,w0),(16381,w120),(131071,w1),(265333,w120)]⟩) (offerAt 695773 ⟨499423,3906145,524286,w121,[(17,628760696438880373598520977147887),(79,262933406266022058775077249730869),(127,192130949346738975699057672090416),(823,w0),(8191,w12),(15607,w121),(131071,w121)]⟩)))))) (branch 1280410 (branch 1045051 (branch 843088 (branch 799825 (offerAt 749524 ⟨255721471,6704503204,2147483646,w122,[(1951,w144),(16381,w144),(80263,w122),(1048573,w9),(7163383,w122),(33554167,422553537372592262416700314020)]⟩) (branch 826804 (offerAt 799825 ⟨524287,16296589,2147483646,w80,[(823,w0),(16381,w80),(80263,w80),(132667,w80),(524287,w7)]⟩) (offerAt 826804 ⟨1114111,20700967,2147483646,w81,[(17,w74),(823,w0),(15607,w74),(80263,w81),(262111,w81),(1048573,w81)]⟩))) (branch 942793 (branch 862477 (offerAt 843088 ⟨132667,2478844,524286,w48,[(79,w48),(127,w48),(823,w48),(16381,w48),(132667,1442777190762903803971170557214013)]⟩) (offerAt 862477 ⟨524287,8853355,2147483646,w123,[(17,646673609760939340872412506094550),(79,214891588821013865777462662252504),(127,174218036024680008425166143143753),(823,w0),(131071,w1),(499423,w123),(524221,w123)]⟩)) (branch 1032838 (offerAt 942793 ⟨524287,8108503,2147483646,w82,[(17,w3),(823,w0),(15607,w82),(80263,w82),(262111,w82)]⟩) (offerAt 1032838 ⟨12845383,291251911,2147483646,w83,[(823,w83),(1951,5486009929677644211137207860369),(16381,w2),(80263,w83),(131071,w5),(1048573,w83),(2228221,w21)]⟩)))) (branch 1124539 (branch 1088314 (branch 1064854 (offerAt 1045051 ⟨2228221,34007818,2147483646,w124,[(823,w124),(1951,w24),(16381,w2),(80263,w124),(131071,w1),(524287,w4),(1114111,w8)]⟩) (offerAt 1064854 ⟨524287,6006352,2147483646,w125,[(17,w3),(823,w0),(8191,w12),(80263,w125),(499423,w125)]⟩)) (branch 1124401 (offerAt 1088314 ⟨255721471,6709398391,2147483646,w25,[(1951,w25),(80263,w25),(1048573,w9),(4194271,w25),(7163383,w25),(33548287,w25)]⟩) (offerAt 1124401 ⟨33548287,511102978,2147483646,w84,[(823,w84),(16381,w84),(80263,w84),(249727,w49),(4194271,w6),(17825791,w126)]⟩))) (branch 1214101 (branch 1153864 (offerAt 1124539 ⟨524287,9836674,2147483646,w127,[(17,648594699811508680616937787768783),(79,218733768922152545266513225600968),(127,172296945974110668680640861469521),(823,w0),(131071,w1),(262111,w127),(499423,w127),(524287,w7)]⟩) (offerAt 1153864 ⟨33554167,1399245421,2147483646,w50,[(823,w50),(80263,w50),(249727,w49),(17825791,w126),(33548287,w50),(33554167,w50)]⟩)) (branch 1216999 (offerAt 1214101 ⟨1685503,25632304,2147483646,w51,[(79,172440327971981641583380985123784),(127,w51),(823,45632394956345692913950573994101),(131071,w1),(499423,w51),(524221,w51),(1048573,w51),(1114111,w13)]⟩) (offerAt 1216999 ⟨3995647,57540088,2147483646,w52,[(17,w128),(1951,w52),(16381,w129),(80263,w52),(131071,w1),(1048573,w52),(1685503,w52)]⟩))))) (branch 1343407 (branch 1306837 (branch 1299385 (offerAt 1280410 ⟨265333,5153491,524286,w85,[(79,187297516083523915086275100291744),(127,165997501239270831196800938368653),(823,w0),(16381,w85),(131071,w85),(132667,w85)]⟩) (branch 1302076 (offerAt 1299385 ⟨4194271,182731087,2147483646,w86,[(16381,w2),(80263,w86),(131071,w5),(524287,w4),(1685503,w86),(2228221,w21),(3995647,w86)]⟩) (offerAt 1302076 ⟨3995647,54294469,2147483646,w87,[(1951,w87),(16381,w2),(80263,w87),(131071,w1),(524287,w4),(1114111,w8),(1685503,w87)]⟩))) (branch 1330573 (branch 1327744 (offerAt 1306837 ⟨1048573,22662790,2147483646,w53,[(79,170700830497944038087580115997439),(823,w0),(131071,w1),(499423,w53),(524221,w53),(524287,w53),(552703,w53)]⟩) (offerAt 1327744 ⟨1073733343,21001714387,2147483646,w14,[(823,w14),(16381,w14),(80263,w14),(1048573,w9),(3995647,w14),(8912887,w14),(1073733343,w14)]⟩)) (branch 1339405 (offerAt 1330573 ⟨2432234,116747305,2147483646,w54,[(17,62455330261372760495522191375117),(823,w54),(15607,44423054387716612407768689749660),(80263,w54),(524221,w54),(1048573,w54)]⟩) (offerAt 1339405 ⟨34543,561262,131070,w145,[(17,2262807600984502005377236853356433),(79,w146),(127,w146),(823,w145),(1951,2867064438637590956368038122337292),(8191,w55)]⟩)))) (branch 1462363 (branch 1382530 (branch 1357345 (offerAt 1343407 ⟨1114111,21726496,2147483646,w130,[(17,w131),(823,w0),(1951,w24),(16381,w131),(80263,w130),(131071,w1),(524287,w130)]⟩) (offerAt 1357345 ⟨524287,9686263,2147483646,w132,[(17,648326113105703967575971390623542),(79,218196595510543119184580431310486),(127,172565532679915381721607258614762),(823,w0),(15607,w132),(131071,w1),(524221,w132),(524287,w7)]⟩)) (branch 1438834 (offerAt 1382530 ⟨524287,6051583,2147483646,w133,[(17,659645017508401097512456284588464),(79,283382594171490334182267931000886),(127,161246628277218251785122364649839),(823,w0),(8191,w12),(131071,w133),(499423,w133),(524287,w7)]⟩) (offerAt 1438834 ⟨4194271,168865459,2147483646,w88,[(8191,w88),(15607,w88),(80263,w88),(131071,w5),(895423,w89)]⟩))) (branch 1515907 (branch 1485754 (offerAt 1462363 ⟨524287,5395012,2147483646,w90,[(17,634354559699410343721345759226067),(79,190253488697955871475329168515537),(127,186537086086209005576232890012237),(823,w0),(15607,w90),(131071,w90),(262111,w90)]⟩) (offerAt 1485754 ⟨528451591,15440371825,2147483646,w15,[(823,w15),(80263,w15),(1048573,w9),(3995647,w15),(4194271,w15),(8912887,w15),(33548287,w15)]⟩)) (branch 1525912 (offerAt 1515907 ⟨1073733343,15417344998,2147483646,w16,[(823,w16),(16381,w16),(80263,w16),(1048573,w9),(3995647,w16),(8912887,w16),(33554167,w16)]⟩) (offerAt 1525912 ⟨1114111,37792237,2147483646,w91,[(17,w46),(823,w0),(80263,w91),(262111,w91),(499423,w91),(524287,w4)]⟩))))))) (branch 3056125 (branch 2178721 (branch 1858837 (branch 1651630 (branch 1649077 (offerAt 1575661 ⟨2588671,64609360,2147483646,w26,[(79,10954296532686941447543363276234),(131071,w1),(499423,w26),(524221,w26),(552703,w26),(1048573,w26),(1685503,w26)]⟩) (branch 1650457 (offerAt 1649077 ⟨1685503,37786390,2147483646,w56,[(79,176710434425789837408837459447941),(823,41362288502537497088494099669944),(131071,w1),(499423,w56),(524221,w56),(552703,w56),(1048573,w56)]⟩) (offerAt 1650457 ⟨3995647,72550963,2147483646,w92,[(16381,w2),(80263,w92),(131071,w1),(524287,w4),(1114111,w8),(1685503,w92),(3995647,w92)]⟩))) (branch 1711108 (branch 1688407 (offerAt 1651630 ⟨1685503,62158945,2147483646,w93,[(17,59895630705182927620228852657655),(8191,w93),(15607,46982753943906445283062028467122),(80263,w93),(131071,w1),(1685503,w93)]⟩) (offerAt 1688407 ⟨1114111,21050542,2147483646,w94,[(823,w0),(80263,w94),(499423,w94),(1048447,w113),(1048573,w94),(1114111,w13)]⟩)) (branch 1849660 (offerAt 1711108 ⟨7163383,235182121,2147483646,w95,[(80263,w95),(499423,w77),(524221,w95),(895423,w95)]⟩) (offerAt 1849660 ⟨524287,4669318,2147483646,w134,[(17,w3),(823,w0),(8191,w12),(15607,w134),(80263,w134)]⟩)))) (branch 1959163 (branch 1878157 (branch 1866772 (offerAt 1858837 ⟨67108351,2507300881,2147483646,w57,[(823,w147),(8191,w57),(15607,w57),(80263,w147),(131071,w57),(2228221,w57)]⟩) (offerAt 1866772 ⟨1114111,14312833,2147483646,w58,[(17,w58),(79,233843485509599631641586135897841),(127,119451531813195114641489902762556),(823,w0),(131071,w1),(499423,w58),(524221,w58),(524287,w58)]⟩)) (branch 1890232 (offerAt 1878157 ⟨1685503,35151760,2147483646,w96,[(17,55689642454172406442319136812502),(823,w96),(8191,w96),(15607,51188742194916966460971744312275),(80263,w96),(131071,w1)]⟩) (offerAt 1890232 ⟨63918661,1298633707,2147483646,w27,[(1951,w143),(16381,w27),(80263,w27),(1048573,w27),(4194271,w27),(7163383,w27)]⟩))) (branch 2081845 (branch 2001805 (offerAt 1959163 ⟨17825791,319972225,2147483646,w148,[(17,w135),(823,w148),(16381,w2),(80263,w135),(249727,w49),(4194271,w6)]⟩) (offerAt 2001805 ⟨7163383,291423331,2147483646,w59,[(16381,w2),(80263,w59),(131071,w5),(895423,w59),(1048573,w59),(3995647,w59)]⟩)) (branch 2117311 (offerAt 2081845 ⟨524287,8027527,2147483646,w97,[(823,w0),(16381,w97),(80263,w97),(132667,w97)]⟩) (offerAt 2117311 ⟨148149762,7111188637,2147483646,w60,[(80263,w60),(1048573,w9),(12845383,w60),(17825767,w60),(33548287,w60),(67108351,845106860923600946693433633216)]⟩))))) (branch 2682352 (branch 2303266 (branch 2200732 (offerAt 2178721 ⟨1114111,33074461,2147483646,w98,[(17,w46),(823,w0),(80263,w98),(499423,w98),(524221,w98)]⟩) (branch 2213980 (offerAt 2200732 ⟨4194271,175685107,2147483646,w136,[(1951,5323677961916920424094861930963),(16381,w2),(80263,w136),(524287,w4),(1685503,w136),(2228221,w21),(4194271,w6)]⟩) (offerAt 2213980 ⟨1048447,9439048,2147483646,w99,[(17,w3),(823,w0),(8191,w99),(80263,w99),(499423,w99),(524287,w7)]⟩))) (branch 2647921 (branch 2505436 (offerAt 2303266 ⟨4455631,120057685,2147483646,w61,[(17,w46),(16381,w2),(80263,w61),(1048573,w61),(1685503,w61),(3995647,w61),(4194271,w6)]⟩) (offerAt 2505436 ⟨4194271,116584810,2147483646,w100,[(17,62451267787191739016649449172347),(823,w100),(15607,44427116861897633886641431952431),(80263,w100),(131071,w5),(1048447,w100)]⟩)) (branch 2677384 (offerAt 2647921 ⟨249727,3493555,524286,w101,[(17,w3),(823,w0),(1951,w101),(16381,w101),(80263,w101)]⟩) (offerAt 2677384 ⟨255721471,7518656701,2147483646,w28,[(80263,w28),(131071,w28),(1048573,w9),(1114111,w28),(1685503,w28),(33548287,w28),(255721471,776227536385605513660260353376)]⟩)))) (branch 2911984 (branch 2735413 (branch 2698360 (offerAt 2682352 ⟨131071,1077307,524286,w102,[(127,w102),(823,w102),(1951,w44),(8191,w55),(21487,w102)]⟩) (offerAt 2698360 ⟨1114111,15104791,2147483646,w62,[(17,w62),(823,w0),(80263,w62),(499423,w62),(1048447,w113),(1048573,w62)]⟩)) (branch 2800687 (offerAt 2735413 ⟨17825767,446272750,2147483646,w63,[(16381,w2),(80263,w63),(131071,w5),(1048573,w63),(2228221,w63),(12845383,w63)]⟩) (offerAt 2800687 ⟨1685503,33775279,2147483646,w29,[(823,w29),(15607,w29),(80263,w29),(262111,w29),(1048573,w29),(1114111,w13)]⟩))) (branch 3008515 (branch 2930062 (offerAt 2911984 ⟨895423,10583413,2147483646,w103,[(8191,w12),(80263,w103),(499423,w103),(524287,w7),(895423,w103)]⟩) (offerAt 2930062 ⟨536866807,17868562978,2147483646,w30,[(8191,w30),(15607,w30),(2228221,w30),(67108351,w30),(528451591,w30)]⟩)) (branch 3008998 (offerAt 3008515 ⟨1685503,34568467,2147483646,w31,[(823,w31),(131071,w1),(499423,w31),(524221,w31),(1048573,w31),(1114111,w13),(1284223,w31)]⟩) (offerAt 3008998 ⟨33548287,932781787,2147483646,w32,[(16381,w32),(80263,w32),(131071,w5),(1048573,w32),(12845383,w32),(17825767,w32)]⟩)))))) (branch 3688303 (branch 3377941 (branch 3254983 (branch 3098974 (offerAt 3056125 ⟨2228221,47406580,2147483646,w149,[(823,w115),(1951,w24),(16381,w2),(80263,w149),(131071,w1),(524287,w4),(2228221,w21)]⟩) (branch 3136717 (offerAt 3098974 ⟨536866807,11313236473,2147483646,w17,[(823,w17),(8191,w17),(15607,w17),(80263,w17),(2228221,w17),(67108351,w17)]⟩) (offerAt 3136717 ⟨511442941,14798194018,2147483646,w33,[(80263,w33),(1048573,w9),(4194271,w33),(7163383,w33),(33548287,w33),(255721471,w33)]⟩))) (branch 3329158 (branch 3256984 (offerAt 3254983 ⟨1114111,18527842,2147483646,w64,[(17,w64),(79,241956434918109405485507312494254),(127,111338582404685340797568726166144),(823,w0),(131071,w1),(499423,w64),(524221,w64),(1048573,w64)]⟩) (offerAt 3256984 ⟨2228221,55737703,2147483646,w34,[(131071,w1),(499423,w34),(524221,w34),(1048573,w34),(1114111,w8),(1284223,w34),(1685503,w34)]⟩)) (branch 3373801 (offerAt 3329158 ⟨1114111,35169472,2147483646,w137,[(17,55694517673131604755154771413790),(823,w0),(15607,51183866975957768148136109710987),(80263,w137),(524221,w137),(524287,w4)]⟩) (offerAt 3373801 ⟨33554167,748750996,2147483646,w65,[(823,w65),(80263,w65),(249727,w49),(4194271,w65),(17825791,w126),(33548287,w65)]⟩)))) (branch 3627859 (branch 3493654 (branch 3398572 (offerAt 3377941 ⟨524287,7855348,2147483646,w104,[(17,w3),(823,w0),(16381,w104),(80263,w104),(249727,w104),(524287,w7)]⟩) (offerAt 3398572 ⟨895423,17559508,2147483646,w138,[(79,233948193201536137828064124333319),(127,119346824121258608455011914327078),(131071,w1),(499423,w138),(524221,w138),(524287,w7),(895423,w89)]⟩)) (branch 3573211 (offerAt 3493654 ⟨2228221,103839067,2147483646,w35,[(131071,w1),(499423,w35),(524221,w35),(1048573,w35),(1284223,w35),(1685503,w35),(2228221,w21)]⟩) (offerAt 3573211 ⟨4737682,255834904,2147483646,w66,[(499423,w77),(524221,w66),(552703,w66),(1048573,w66),(1685503,w66),(2588671,5134789240488536455433238293976),(4194271,w6)]⟩))) (branch 3645661 (branch 3636139 (offerAt 3627859 ⟨2147477503,20711682673,2147483646,w18,[(16381,w18),(80263,w18),(1048573,w18),(7163383,w18),(255721471,w18),(1073733343,w18)]⟩) (offerAt 3636139 ⟨556987,12766366,2147483646,w105,[(823,w0),(80263,w105),(499423,w105),(524287,w7),(556987,w105)]⟩)) (branch 3656218 (offerAt 3645661 ⟨1685503,35253337,2147483646,w106,[(17,w128),(823,w106),(1951,w24),(16381,w129),(80263,w106),(131071,w1),(1048573,w106)]⟩) (offerAt 3656218 ⟨4194271,115667920,2147483646,w107,[(1951,w107),(16381,w2),(80263,w107),(131071,w5),(895423,w89),(1048573,w107)]⟩))))) (branch 3860182 (branch 3794356 (branch 3692926 (offerAt 3688303 ⟨131071,980674,524286,w108,[(79,w108),(823,w108),(1951,w44),(8191,w55),(34543,1641831810498877769689312950814064),(131071,w108)]⟩) (branch 3712108 (offerAt 3692926 ⟨131071,1530757,524286,w67,[(127,w67),(823,w67),(1951,w44),(8191,w55),(21487,w67),(131071,w67)]⟩) (offerAt 3712108 ⟨5770436,276980983,2147483646,w139,[(17,w46),(823,w139),(15607,3269595225451229017473313074744),(80263,w135),(1048447,w139),(4194271,w6)]⟩))) (branch 3857353 (branch 3812641 (offerAt 3794356 ⟨4194271,140653372,2147483646,w68,[(823,w68),(16381,w2),(80263,w68),(131071,w5),(1048573,w68),(1114111,w8),(3995647,w68)]⟩) (offerAt 3812641 ⟨524287,4567720,2147483646,w140,[(17,641378120391437448963139511780355),(79,265115697054526685632951158192776),(127,179513525394181900334439137457949),(823,w0),(8191,w12),(131071,w140),(499423,w140)]⟩)) (branch 3858457 (offerAt 3857353 ⟨524287,10927003,2147483646,w150,[(17,w3),(823,w0),(1951,w24),(16381,w131),(80263,w150),(131071,w1)]⟩) (offerAt 3858457 ⟨6097620,256100110,2147483646,w141,[(823,w141),(80263,w141),(131071,w5),(249727,w49),(4455631,w142)]⟩)))) (branch 4008670 (branch 3893647 (branch 3881986 (offerAt 3860182 ⟨4194271,78465100,2147483646,w36,[(17,w128),(16381,w129),(80263,w36),(131071,w36),(1048573,w36),(1685503,w36),(3995647,w36)]⟩) (offerAt 3881986 ⟨131071,2237383,524286,w109,[(17,w3),(79,w109),(127,w109),(823,w109),(8191,w55),(15607,908466804527066790070936739707355)]⟩)) (branch 3998527 (offerAt 3893647 ⟨1048573,14668108,2147483646,w110,[(17,w3),(823,w0),(15607,w74),(80263,w110),(262111,w110),(524287,w110)]⟩) (offerAt 3998527 ⟨1685503,34334704,2147483646,w37,[(79,153358988817793918039907181960099),(127,w37),(131071,w1),(499423,w37),(524221,w37),(1048573,w37),(1114111,w13),(1685503,w37)]⟩))) (branch 4134112 (branch 4125487 (offerAt 4008670 ⟨1048573,35070883,2147483646,w151,[(1951,w24),(16381,w2),(80263,w151),(131071,w1),(524287,w4),(895423,w89)]⟩) (offerAt 4125487 ⟨1048573,14843644,2147483646,w111,[(79,235118762383603515257258070467560),(127,118176254939191231025817968192837),(823,w0),(16381,w111),(131071,w1),(265333,w111),(524287,w111)]⟩)) (branch 4143151 (offerAt 4134112 ⟨1114111,18212338,2147483646,w112,[(79,241479185911090680769192715484752),(127,111815831411704065513883323175645),(823,w0),(131071,w1),(499423,w112),(524221,w112),(524287,w112),(1114111,w13)]⟩) (offerAt 4143151 ⟨1685503,57980542,2147483646,w38,[(15607,w38),(80263,w38),(262111,w38),(1048573,w38),(1114111,w13),(1685503,w38)]⟩))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    15 start (by decide +kernel)
end OMA.Closed257Single.R0000

namespace OMA.Closed257Single.R0001
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨131071,[17,61,8191,13183,40063,131071],0,1389054845746078784499176932888072100260085760,694850547950597204197581529753296570117355285⟩
def frontier : List State := []
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 697416703 (branch 67108335 (branch 8912895 (branch 2564031 (branch 1048567 (branch 448221 (branch 262141 (branch 160251 (branch 139263 3 3) (branch 210927 3 (branch 249855 3 3))) (branch 278527 (branch 262143 11 (branch 278493 3 3)) (branch 320503 223 (branch 421855 79 5)))) (branch 641007 (branch 530941 (branch 524223 3 (branch 524283 3 3)) (branch 530943 59 (branch 557055 3 3))) (branch 999423 (branch 843711 3 (branch 999421 3 53)) (branch 1048441 3 (branch 1048443 17 3))))) (branch 1998843 (branch 1282015 (branch 1061883 (branch 1048575 13 3) (branch 1061887 3 (branch 1113973 23 7))) (branch 1687423 (branch 1362141 5 (branch 1608325 3 5)) (branch 1792885 29 (branch 1792887 5 3)))) (branch 2097145 (branch 2096887 (branch 1998847 3 (branch 2096883 991 3)) (branch 2096895 13 (branch 2097135 3 3))) (branch 2123775 (branch 2097147 5 (branch 2097151 3 7)) (branch 2227947 3 (branch 2228223 3 3)))))) (branch 4887685 (branch 4193791 (branch 3997687 (branch 3374847 (branch 3216651 3 3) (branch 3585771 3 (branch 3585775 3 5))) (branch 4193775 (branch 3997695 317 (branch 4193767 3 41)) (branch 4193785 3 (branch 4193787 5 3)))) (branch 4247551 (branch 4194303 (branch 4194291 7 (branch 4194295 3 5)) (branch 4247533 3 (branch 4247535 97 3))) (branch 4456441 (branch 4455895 7 (branch 4456413 5 3)) (branch 4456443 11 (branch 4456447 3 59))))) (branch 8388541 (branch 7995375 (branch 6749695 (branch 5448567 5 3) (branch 7171543 5 (branch 7171551 1871 3))) (branch 8387571 (branch 8387535 3 (branch 8387551 3 137)) (branch 8387575 3 (branch 8387583 5 3)))) (branch 8495071 (branch 8388591 (branch 8388543 7 (branch 8388583 3 7)) (branch 8388607 3 (branch 8495067 47 3))) (branch 8911791 (branch 8495103 13 (branch 8911773 3 3)) (branch 8912827 3 (branch 8912883 7 3))))))) (branch 33550143 (branch 16990173 (branch 15990783 (branch 12866605 (branch 10256125 (branch 9775371 3 3) (branch 10256127 5 (branch 10897135 3 5))) (branch 14343087 (branch 12866607 5 (branch 13499391 3 3)) (branch 15990661 3 (branch 15990751 223 7)))) (branch 16777083 (branch 16775143 (branch 16775071 3 (branch 16775103 1447 3)) (branch 16775151 7 (branch 16775167 3 1531))) (branch 16777215 (branch 16777087 3 (branch 16777167 71 3)) (branch 16990135 3 (branch 16990143 5 3))))) (branch 25733211 (branch 17825757 (branch 17823513 (branch 16990207 3 13) (branch 17823547 3 (branch 17825655 7 3))) (branch 20512251 (branch 17825773 3 (branch 17825775 7 3)) (branch 20512255 3 (branch 21794271 5 3)))) (branch 28686207 (branch 27341541 (branch 25733215 3 (branch 26998783 5 7)) (branch 28686175 3 (branch 28686205 5 5))) (branch 31981503 (branch 31977541 3 (branch 31981323 79 3)) (branch 31981561 3 (branch 31981563 467 3)))))) (branch 39101485 (branch 33980287 (branch 33554175 (branch 33550287 (branch 33550207 3 761) (branch 33550303 3 (branch 33550335 29 3))) (branch 33554367 (branch 33554335 3 (branch 33554365 5 5)) (branch 33554431 3 (branch 33980271 31 3)))) (branch 35651533 (branch 35647095 (branch 33980415 11 (branch 35647027 3 13)) (branch 35651311 3 (branch 35651515 23 5))) (branch 35651551 (branch 35651535 17 (branch 35651547 3 3)) (branch 35651581 13 (branch 35651583 7 3))))) (branch 63955083 (branch 53997567 (branch 41024511 (branch 39101487 5 (branch 41024503 3 13)) (branch 51466423 3 (branch 51466431 271 3))) (branch 57372411 (branch 54683083 3 (branch 57372351 7 3)) (branch 57372415 3 (branch 63954961 5 7)))) (branch 63963135 (branch 63963123 (branch 63962647 3 (branch 63963013 7 31)) (branch 63963127 3 (branch 63963133 619 13))) (branch 67100575 (branch 67100287 3 (branch 67100415 29 3)) (branch 67100607 5 (branch 67108333 3 17)))))))) (branch 255852543 (branch 134216671 (branch 82049023 (branch 71294191 (branch 67960543 (branch 67108731 (branch 67108671 3 3) (branch 67108735 3 (branch 67108863 5 3))) (branch 67960695 (branch 67960575 7 (branch 67960693 3 281)) (branch 67960831 3 (branch 71294055 2179 3)))) (branch 71303103 (branch 71303067 (branch 71302623 401 (branch 71303031 3 3)) (branch 71303071 3 (branch 71303095 7 5))) (branch 78202971 (branch 71303163 3 (branch 71303167 3 13)) (branch 78202975 3 (branch 82049007 5 3))))) (branch 127925295 (branch 102932863 (branch 87177085 (branch 83090661 7 3) (branch 87177087 5 (branch 102932847 3 3))) (branch 114744831 (branch 107995135 11 (branch 109366167 5 3)) (branch 127909923 3 (branch 127910167 3 7)))) (branch 127926267 (branch 127926027 (branch 127925905 3 (branch 127926015 5 3)) (branch 127926247 3 (branch 127926255 43 3))) (branch 134200831 (branch 127926271 3 (branch 134200575 11 3)) (branch 134201151 41 (branch 134216667 3 3)))))) (branch 166181323 (branch 142588111 (branch 134217471 (branch 134216703 (branch 134216701 229 31) (branch 134217343 3 (branch 134217463 13 19))) (branch 135921387 (branch 134217727 3 (branch 135921087 7 3)) (branch 135921391 3 (branch 135921663 31 3)))) (branch 142606207 (branch 142606135 (branch 142588383 281 (branch 142605213 3 3)) (branch 142606143 5 (branch 142606191 3 3))) (branch 156405951 (branch 142606335 131 (branch 156405943 3 31)) (branch 164098015 3 (branch 164098047 5 3))))) (branch 229489645 (branch 215990271 (branch 174354175 (branch 174354141 7 (branch 174354171 3 3)) (branch 205865695 5 (branch 205865727 5 3))) (branch 218732335 (branch 218732091 3 (branch 218732301 3 3)) (branch 229489405 5 (branch 229489407 5 3)))) (branch 255852025 (branch 255819847 (branch 229489647 5 (branch 229489663 3 13)) (branch 255820335 4861 (branch 255851811 3 3))) (branch 255852055 (branch 255852027 5 (branch 255852031 3 9013)) (branch 255852495 5 (branch 255852535 3 5))))))) (branch 511639695 (branch 285212287 (branch 268435455 (branch 268433343 (branch 268401663 (branch 268401151 3 17) (branch 268402303 3 (branch 268433335 13 5))) (branch 268434687 (branch 268433403 3 (branch 268433407 3 11)) (branch 268434927 3 (branch 268434943 3 7)))) (branch 285210427 (branch 271843327 (branch 271842775 3 (branch 271842783 5 3)) (branch 285176223 7 (branch 285176767 3 2371))) (branch 285212125 (branch 285210493 271 (branch 285210495 83 3)) (branch 285212127 5 (branch 285212271 3 3))))) (branch 348708283 (branch 285212671 (branch 285212415 (branch 285212383 19 17) (branch 285212653 3 (branch 285212655 11 3))) (branch 328196031 (branch 312811887 149 (branch 312811903 3 1103)) (branch 328196095 3 (branch 332362647 5 3)))) (branch 437464671 (branch 411731455 (branch 348708351 7 (branch 411731391 3 3)) (branch 431980543 5 (branch 437464183 71 13))) (branch 458979291 (branch 458978811 3 (branch 458978815 3 5)) (branch 458979295 3 (branch 458979327 5 3)))))) (branch 543685567 (branch 511705087 (branch 511704055 (branch 511701061 (branch 511640671 3 353) (branch 511701183 53 (branch 511704051 3 3))) (branch 511704991 (branch 511704063 5 (branch 511704111 3 3)) (branch 511705023 7 (branch 511705071 3 3)))) (branch 536866815 (branch 536804607 (branch 536802303 29 (branch 536803327 3 5197)) (branch 536866671 3 (branch 536866687 3 7))) (branch 536869887 (branch 536869375 3 (branch 536869855 5 5)) (branch 536870911 3 (branch 543685551 233 3))))) (branch 570425307 (branch 570424221 (branch 570420855 (branch 570352447 1861 (branch 570353535 7 3)) (branch 570420987 3 (branch 570420991 3 7))) (branch 570424543 (branch 570424251 3 (branch 570424255 3 5)) (branch 570424767 13 (branch 570424831 3 31)))) (branch 656392063 (branch 625623685 (branch 570425311 3 (branch 570425343 613 3)) (branch 625623775 5 (branch 625623807 5 3))) (branch 697416567 (branch 656392191 7583 (branch 664725261 3 3)) (branch 697416685 3 (branch 697416687 5 3))))))))) (branch 8589917695 (branch 2281697023 (branch 1140850687 (branch 1073733375 (branch 1023402363 (branch 917957623 (branch 823462911 (branch 823462783 31 11) (branch 863961087 3 (branch 874928367 3 3))) (branch 917958591 (branch 917957631 11 (branch 917958583 3 6287)) (branch 917958655 3 (branch 1023402123 5 3)))) (branch 1023410143 (branch 1023408111 (branch 1023402367 3 (branch 1023408103 13 97)) (branch 1023408127 3 (branch 1023409983 7 3))) (branch 1073604607 (branch 1023410175 7 (branch 1056301057 3 7)) (branch 1073606655 43 (branch 1073609215 3 5))))) (branch 1140704895 (branch 1073739711 (branch 1073733615 (branch 1073733613 3 29) (branch 1073733631 3 (branch 1073738751 8941 3))) (branch 1087371103 (branch 1073739775 3 (branch 1073741823 5 3)) (branch 1087371135 7 (branch 1087373277 3 3)))) (branch 1140848443 (branch 1140841711 (branch 1140707071 3 (branch 1140841677 7 3)) (branch 1140841975 1579 (branch 1140841983 5 3))) (branch 1140849535 (branch 1140848511 7 (branch 1140849087 3 3)) (branch 1140850615 5 (branch 1140850623 5 3)))))) (branch 2046819967 (branch 1835915247 (branch 1394833371 (branch 1251247615 (branch 1251247551 19 3) (branch 1312784127 5 (branch 1312784383 3 29))) (branch 1646925567 (branch 1394833375 3 (branch 1394833407 5 3)) (branch 1646925823 3 (branch 1727922175 59 5)))) (branch 2046804247 (branch 1835917311 (branch 1835915263 3 (branch 1835917183 7 61)) (branch 2046558781 3 (branch 2046558783 167 3))) (branch 2046816207 (branch 2046804723 23 (branch 2046804727 3 11)) (branch 2046816255 3 (branch 2046816325 3 5))))) (branch 2147467263 (branch 2147218431 (branch 2112602115 (branch 2046820287 47 3) (branch 2147209215 3 (branch 2147213311 3 71))) (branch 2147466751 (branch 2147466685 3 (branch 2147466687 5 3)) (branch 2147467227 31 (branch 2147467231 3 7)))) (branch 2281414143 (branch 2174742207 (branch 2147479423 3 (branch 2147479551 17 3)) (branch 2174742271 3 (branch 2174746555 13 5))) (branch 2281683951 (branch 2281683355 3 (branch 2281683423 5 3)) (branch 2281696887 3 (branch 2281697007 3 3))))))) (branch 4349484415 (branch 4093609455 (branch 3293851135 (branch 2281701375 (branch 2281699071 (branch 2281698175 19 5) (branch 2281701231 3 (branch 2281701247 3 7))) (branch 2625568255 (branch 2502495103 3 (branch 2502495231 661 3)) (branch 2625568767 5 (branch 2789666815 3 5)))) (branch 3671834367 (branch 3455844351 (branch 3293851647 5 (branch 3455817985 3 5)) (branch 3671830495 3 (branch 3671830527 5 3))) (branch 4093117567 (branch 3671834623 3 (branch 4093117563 29 3)) (branch 4093608495 7 (branch 4093609447 3 239))))) (branch 4294933371 (branch 4093640575 (branch 4093632511 (branch 4093632415 3 5) (branch 4093632651 53281 (branch 4093639935 3 3))) (branch 4294418431 (branch 4093640701 5 (branch 4093640703 241 3)) (branch 4294426623 37 (branch 4294436863 3 21407)))) (branch 4294955005 (branch 4294934455 (branch 4294933375 3 (branch 4294933503 5 3)) (branch 4294934463 5 (branch 4294934527 3 13))) (branch 4294959103 (branch 4294955007 5 (branch 4294958847 3 3)) (branch 4294967293 59 (branch 4294967295 9241 3)))))) (branch 7343661055 (branch 4563396351 (branch 4562828287 (branch 4349493111 (branch 4349484543 5 3) (branch 4562819581 3 (branch 4562819583 19 3))) (branch 4563393775 (branch 4563366711 14437 (branch 4563367867 3 1031)) (branch 4563394015 5 (branch 4563394047 5 3)))) (branch 5251137535 (branch 4563402751 (branch 4563402463 3 (branch 4563402495 17 3)) (branch 5004990463 191 (branch 5251136511 11 3))) (branch 6911635971 (branch 5579333631 5 (branch 6910818625 3 5)) (branch 6911688703 3 (branch 7343660991 25097 3))))) (branch 8450408461 (branch 8187264831 (branch 8186235135 (branch 7343669247 5 (branch 8186235127 3 7)) (branch 8187216991 3 (branch 8187218895 1523 3))) (branch 8187281151 (branch 8187265023 3 (branch 8187279871 3 71)) (branch 8187281403 3 (branch 8187281407 3 103)))) (branch 8589867007 (branch 8588853247 (branch 8450408463 11 (branch 8588836863 3 3)) (branch 8589866743 13 (branch 8589866751 17 3))) (branch 8589869055 (branch 8589868911 43 (branch 8589868927 3 761)) (branch 8589910011 3 (branch 8589910015 3 5)))))))) (branch 36506933661 (branch 17179869175 (branch 13821637251 (branch 9126787551 (branch 8698969087 (branch 8589934587 (branch 8589918207 5 3) (branch 8589934591 3 (branch 8698968831 7 3))) (branch 9125656575 (branch 9125639163 809 (branch 9125639167 3 31)) (branch 9126733423 3 (branch 9126735735 59 3)))) (branch 10502275071 (branch 9126804927 (branch 9126788031 3 (branch 9126788095 3 5)) (branch 9126805503 3 (branch 10502273023 3 11))) (branch 11158667263 (branch 11158665085 3 (branch 11158665087 5 3)) (branch 13175380225 19 (branch 13821610885 5 5))))) (branch 16900816927 (branch 16372470255 (branch 13823377407 (branch 13823351041 3 647) (branch 14687322111 3 (branch 14687338495 3 5))) (branch 16374562303 (branch 16374437791 3 (branch 16374530047 17 23)) (branch 16374562807 11 (branch 16900816923 10289 3)))) (branch 17179737823 (branch 17179733487 (branch 17177673727 41 (branch 17177706495 73 3)) (branch 17179733503 3 (branch 17179734015 17 3))) (branch 17179820031 (branch 17179737855 59 (branch 17179820023 3 29)) (branch 17179835391 3 (branch 17179836415 3 5)))))) (branch 29374644223 (branch 18253611007 (branch 18251278335 (branch 17397938175 (branch 17179869183 5 3) (branch 17957117985 3 (branch 18251278327 3 89))) (branch 18253575103 (branch 18251313151 3 (branch 18253466847 19 3)) (branch 18253576191 33409 (branch 18253609855 3 5)))) (branch 22317334527 (branch 21004550143 (branch 21001905985 1109 (branch 21004546047 5 3)) (branch 22317330171 101 (branch 22317330175 3 5))) (branch 27643274503 (branch 26350760451 3 (branch 27643221771 3 3)) (branch 27646702083 13 (branch 27646754815 3 5))))) (branch 34359468031 (branch 33801633847 (branch 32748875583 (branch 29374676991 43 (branch 32744940511 3 3449)) (branch 32749060095 3 (branch 32749124607 3 3))) (branch 34355412991 (branch 33801633855 149 (branch 34355347455 3 3)) (branch 34359466975 131 (branch 34359467007 5 3)))) (branch 34359738367 (branch 34359670783 (branch 34359475711 7 (branch 34359640063 11 7)) (branch 34359672831 33773 (branch 34359738351 3 3))) (branch 36502556655 (branch 34795876351 31 (branch 35914235971 41 31)) (branch 36502556671 3 (branch 36502626303 7 3))))))) (branch 84018200575 (branch 68710825983 (branch 44634669055 (branch 42003731845 (branch 36507219711 (branch 36507152383 3 13) (branch 36507222015 3 (branch 40039843585 3 5))) (branch 42009092095 (branch 42003811971 5 (branch 42009020161 3 17)) (branch 42009100287 5 (branch 44634660343 3 7)))) (branch 65498118655 (branch 55293404167 (branch 52701520903 5 (branch 55286549007 59 3)) (branch 55293509631 27617 (branch 58749353983 3 73))) (branch 67603267695 (branch 65498120191 5 (branch 65498249215 7 5)) (branch 67603267711 3 (branch 68710694911 7 17))))) (branch 73005113311 (branch 68719341567 (branch 68718934015 (branch 68718933951 3 3) (branch 68718936063 5 (branch 68718951423 3 3))) (branch 68719476735 (branch 68719345663 3 (branch 68719476703 20897 17)) (branch 69591752703 3 (branch 71828471943 3 3)))) (branch 73014443997 (branch 73014304191 (branch 73005113343 13 (branch 73005252607 3 7)) (branch 73014304767 3 (branch 73014439423 3 131))) (branch 84007623943 (branch 73014444031 3 (branch 80079687171 38197 3)) (branch 84018040323 31 (branch 84018184191 3 3)))))) (branch 146028878847 (branch 130996498431 (branch 110586808335 (branch 89269338111 (branch 89269320687 5 3) (branch 105403041807 3 (branch 110573098015 3 5))) (branch 117498707967 (branch 110587019263 3 (branch 117483916641 7 3)) (branch 130996237311 3 (branch 130996240383 3 3)))) (branch 137437902847 (branch 137421389823 (branch 135206535391 3 (branch 135206535423 23 3)) (branch 137421651967 3 (branch 137437868031 28627 3))) (branch 137438953407 (branch 137438683135 7 (branch 137438691327 5 3)) (branch 137438953471 3 (branch 146028608383 223 7))))) (branch 274877906943 (branch 261992996863 (branch 221146196031 (branch 168015247887 3 (branch 168036401151 3 3)) (branch 221174038527 3 (branch 261992474623 3 11))) (branch 274875736063 (branch 270413070783 13 (branch 274843303935 3 3)) (branch 274877382655 79 (branch 274877906815 5 5)))) (branch 523984949247 (branch 336030495775 (branch 292057216767 3 (branch 292057757695 3 5)) (branch 336072802303 5 (branch 442348077055 7 5))) (branch 1047969898495 (branch 549755813887 3 (branch 584114433535 7 5)) (branch 1099511627775 5 (branch 1168228867071 3 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%2097151
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 101412827781409042953011470934421
  let w1 : ℕ := 88475856005933045626097203770339
  let w2 : ℕ := 6338301382155062435152289454735
  let w3 : ℕ := 50335195096001299858962113375
  let w4 : ℕ := 2305843009213693950
  let w5 : ℕ := 27043264923104703563791791050683
  let w6 : ℕ := 85119631277805872535081278242694
  let w7 : ℕ := 13521712923070810754975254200588
  let w8 : ℕ := 10639974037522611988402827759288
  let w9 : ℕ := 1590780261706723307803002551915
  let w10 : ℕ := 22270911326396351431685901731786
  let w11 : ℕ := 44541803079398008088631404128004
  let w12 : ℕ := 99759059557476308961612176429
  let w13 : ℕ := 3706946812502059269629750778499
  let w14 : ℕ := 3216457866792979125826480134
  let w15 : ℕ := 473422241941000749855761835009
  let w16 : ℕ := 3181554633548726556071381407232
  let w17 : ℕ := 97819112155238137346733422106
  let w18 : ℕ := 752526108548828342300132037983
  let w19 : ℕ := 708245056989839335958180030066
  let w20 : ℕ := 269382396296531800434907449737
  let w21 : ℕ := 47662209932074438043153458777
  let w22 : ℕ := 235463730803398320886015656486
  let w23 : ℕ := 870508866711039926182381286668
  let w24 : ℕ := 81580876109981972256994315515
  let w25 : ℕ := 24187019418247105655208029856
  let w26 : ℕ := 2659988487827961701432428035957
  let w27 : ℕ := 38427178391193218773475911435
  let w28 : ℕ := 74567686557671179120618881646
  let w29 : ℕ := 1255406971479872038451985532815
  let w30 : ℕ := 395313886569889010210261899126
  let w31 : ℕ := 116292763601232264541870373425
  let w32 : ℕ := 823304852935316732730484816745
  let w33 : ℕ := 4879182946449927399763823305596
  let w34 : ℕ := 610859002238040212952859739358691
  let w35 : ℕ := 5513625907338136675743774493
  let w36 : ℕ := 81368162058583935909893916120
  let w37 : ℕ := 422553537372592262416700314020
  let w38 : ℕ := 23805626640329421242148864863
  let w39 : ℕ := 179886439392592395122748284294
  let w40 : ℕ := 3472518453823820804411249489
  let w41 : ℕ := 2299044015805908629468539671167
  let w42 : ℕ := 867494543540967214872704034116
  let w43 : ℕ := 7973156336067443878837992988
  let w44 : ℕ := 78789406029718494438460600758
  let w45 : ℕ := 21758866504381585904514142108
  let w46 : ℕ := 3713069163135141371968580846988
  let w47 : ℕ := 19710754584806950591128161140
  let w48 : ℕ := 10815539405695734357562378478
  let w49 : ℕ := 76885048118934768385510277656
  let w50 : ℕ := 27916246458068958880475467922
  let w51 : ℕ := 9442594851199076327006278095
  let w52 : ℕ := 756683317936980266714192475188
  let w53 : ℕ := 782800894755669529616665122145
  let w54 : ℕ := 1459539114316488464691574471594
  let w55 : ℕ := 100833437792475143147997325015
  let w56 : ℕ := 261491926808897628386252938198
  let w57 : ℕ := 50215215977426678976613872597
  let w58 : ℕ := 17549901688501784462673077463
  let w59 : ℕ := 95476466530747296982370461105
  let w60 : ℕ := 12685312529322128702887525342370
  let w61 : ℕ := 10120462704911540281249967412586
  let w62 : ℕ := 27474246400814915251667993841
  let w63 : ℕ := 2214897056013252107012100684686
  let w64 : ℕ := 95567875420986675416217567155
  let w65 : ℕ := 2284534219578958286854922337114
  let w66 : ℕ := 8295432122892516795180399343532
  let w67 : ℕ := 2541629390990332777762527349705
  let w68 : ℕ := 2831696059310908240665650382934
  let w69 : ℕ := 12413278073482032452068299762996
  let w70 : ℕ := 5838129563333892673257116844668
  let w71 : ℕ := 6666443988212114464707051269664
  let w72 : ℕ := 182965673703116113080721464429
  let w73 : ℕ := 39463622601631599006478157403506
  let w74 : ℕ := 341979366686515190870332979462
  let w75 : ℕ := 19361379728304086450757107720383
  let w76 : ℕ := 16130799782649009097255304225999
  let w77 : ℕ := 663454704095369042461473700993
  let w78 : ℕ := 2121668459423548868183042857569
  let w79 : ℕ := 15057063027668929198550810129304
  let w80 : ℕ := 51482812378231803345644602588870
  let w81 : ℕ := 53629420853103125245578686431
  let w82 : ℕ := 4915006133437205184477511095527
  let w83 : ℕ := 198277336853187123283728503421
  let w84 : ℕ := 2006700994399221153640913205669
  let w85 : ℕ := 658138264435512875670300799533
  let w86 : ℕ := 1463695371052953173222647714466
  let w87 : ℕ := 39825805488694956341553451358
  let w88 : ℕ := 4464363007978897404905988407520
  let w89 : ℕ := 113334275976414212602663379402158
  let w90 : ℕ := 1370466764736458647586240545885
  let w91 : ℕ := 1503240231133277821430485997402
  let w92 : ℕ := 1087112880071568587191467219472
  let w93 : ℕ := 545379270841687164914495725475
  let w94 : ℕ := 221666125817820365908860545009
  let w95 : ℕ := 13105640029685002674061714642456
  let w96 : ℕ := 2150136284164898012929273297705
  let w97 : ℕ := 553256073182389933984796999287
  let w98 : ℕ := 23861658691888028703128299483648
  let w99 : ℕ := 649116964274299081661562579689115
  let w100 : ℕ := 28578679714236897824151521331422
  let w101 : ℕ := 216372355820277175233723693021821
  let w102 : ℕ := 28150009430364469973611378572909
  let w103 : ℕ := 178263875684510432881925356082
  let w104 : ℕ := 1056880520509782541616150173167
  let w105 : ℕ := 32882992752943251717024682649561
  let w106 : ℕ := 12598126625579952526828110754777
  let w107 : ℕ := 16601545454229768438562017361188
  let w108 : ℕ := 30868358580547840925225586998130
  let w109 : ℕ := 17202366856977022703593123045876
  let w110 : ℕ := 19359755520835186802924834737706
  let w111 : ℕ := 2847149473737720635854732211
  let w112 : ℕ := 12683687640643021494573830982531
  let w113 : ℕ := 32462681667206638820584315374626
  let w114 : ℕ := 1046108084120242043290944564246
  let w115 : ℕ := 1398358043367234513817880753369
  let w116 : ℕ := 11652484727354915270981294581835
  let w117 : ℕ := 28620756828287290200022154894830
  let w118 : ℕ := 10474703079138603677841727728868
  let w119 : ℕ := 93221515965550795122655530986
  let w120 : ℕ := 27442977318203009074222874687669
  let w121 : ℕ := 5289357981841662479961606992894
  let w122 : ℕ := 942475812065621328807630587149
  let w123 : ℕ := 27507972795818701672856037872
  let w124 : ℕ := 39462174122551819658072010826831
  let w125 : ℕ := 45886895019581703958354149011
  let w126 : ℕ := 5922056029311127357862478564075
  let w127 : ℕ := 357577755375117933571658006956
  let w128 : ℕ := 11779049610626107048356771438952
  let w129 : ℕ := 42101901522216456864487347207279
  let w130 : ℕ := 18142158772904780691273639006702
  let w131 : ℕ := 6190001207884772322093177378060
  let w132 : ℕ := 3003041647726624358298241822878
  let w133 : ℕ := 7115640055106691167861557545891
  let w134 : ℕ := 3954080738046770409436004661475
  let w135 : ℕ := 1330004224695883030661975390998
  let w136 : ℕ := 17308580132842401202567377822612
  let w137 : ℕ := 84961257212359460784746281486954
  let w138 : ℕ := 25976499318500804308612846124
  let w139 : ℕ := 24855941705820072151765885059
  let w140 : ℕ := 178385596782914605701055191135
  let w141 : ℕ := 9725215471511507649940652031944
  let w142 : ℕ := 16382066283789086815122032856039
  let w143 : ℕ := 432692367722428817632618386793450
  let w144 : ℕ := 2389902951644732535552558830824
  let w145 : ℕ := 12805176018845847034145172042
  let w146 : ℕ := 2947835911632454124489529686628
  let w147 : ℕ := 845106860923600946693433633216
  let w148 : ℕ := 2860438143656633869283548175434
  let w149 : ℕ := 1574506587876759613686171479084
  let w150 : ℕ := 377205166901469879488360786
  let w151 : ℕ := 19468748917359515425785214382846
  let w152 : ℕ := 59241498377640418107419752367414
  let w153 : ℕ := 8647662490315531981570060729833
  let w154 : ℕ := 18769828701658281189843107519
  let w155 : ℕ := 18718470150369607917029071787335
  let w156 : ℕ := 32194946949944383347620563923458
  let w157 : ℕ := 4579330521296638396213207552067
  let w158 : ℕ := 2386184057595990701493385155652
  let w159 : ℕ := 320451694485330930970722844915791
  let w160 : ℕ := 11651289435805976207116960402
  let w161 : ℕ := 42559818300424450090894797586353
  let w162 : ℕ := 76703314760447725202475147318743
  let w163 : ℕ := 68486996340583871022697804424528
  let w164 : ℕ := 518567466668643813127630017933
  let w165 : ℕ := 3821750571636414844223496788969
  let w166 : ℕ := 12894488895464133148423454529627
  let w167 : ℕ := 3400138121116492589709153145344
  (branch 1077685 (branch 503692 (branch 304052 (branch 194341 (branch 155050 (branch 32886 (branch 9716 (offerAt 910 ⟨2147483647,38778834544,w4,w58,[(13183,w3),(40063,w3),(4194271,w58),(16777183,w58),(142606327,w58),(1023279391,w58)]⟩) (offerAt 9716 ⟨169716399,7128088822,2147483646,w59,[(131071,w59),(524221,w59),(5128063,w59),(6433303,w59),(142606063,397695067402057361335141729196)]⟩)) (branch 83979 (offerAt 32886 ⟨7995391,148616644,2147483646,w157,[(17,24468950527653877085498014501224),(61,15370437958706263115549911987294),(13183,5186622357062486778582922569643),(40063,7836342831674158063245435529894),(131071,w2),(524221,w157),(524287,w5)]⟩) (offerAt 83979 ⟨2123767,53649820,2147483646,w60,[(8191,w60),(13183,w60),(40063,w1),(131071,w0),(1048573,w60),(2123767,w60)]⟩))) (branch 185311 (branch 171066 (offerAt 155050 ⟨15990781,626029501,2147483646,w92,[(40063,w92),(131071,w2),(262111,w92),(896443,w134),(1048573,w92),(7995391,w26)]⟩) (offerAt 171066 ⟨67108351,1247874223,2147483646,w93,[(17,2908884553028508772937638568872),(13183,w93),(131071,1863483562163472630049131742432),(524221,w93),(524287,w9),(5128063,w93),(7995391,w26)]⟩)) (branch 189553 (offerAt 185311 ⟨327972313,17710504969,2147483646,w27,[(13183,w27),(131071,w27),(262111,w27),(524287,w27),(5128063,w27),(17825791,w28),(63963007,w94)]⟩) (offerAt 189553 ⟨4194271,51929149,2147483646,w95,[(61,w6),(13183,w95),(40063,w1),(131071,w95),(524221,w95),(2228221,w10)]⟩)))) (branch 215964 (branch 197610 (branch 196756 (offerAt 194341 ⟨15990781,542106862,2147483646,w29,[(13183,w29),(131071,w2),(262111,w29),(1048573,w29),(1114111,w29),(5128063,w29),(7995391,w26)]⟩) (offerAt 196756 ⟨63963007,1721580640,2147483646,w30,[(17,w9),(13183,w30),(40063,w30),(262111,w30),(499711,w30),(524287,w9),(4194271,w30)]⟩)) (branch 204449 (offerAt 197610 ⟨6594200,316521673,2147483646,w96,[(499711,w8),(896443,w134),(1048573,w96),(2096893,w96),(4194271,w7),(5128063,w96)]⟩) (offerAt 204449 ⟨4194271,67246405,2147483646,w61,[(13183,w61),(40063,w1),(131071,w61),(499711,w8),(1048573,w61),(1114111,w11),(2096893,w61)]⟩))) (branch 263935 (branch 228725 (offerAt 215964 ⟨67108351,1230108022,2147483646,w97,[(61,w135),(131071,w135),(524221,w97),(5128063,w97),(14343103,w13),(16777183,w97)]⟩) (offerAt 228725 ⟨2147483647,24771006415,w4,w62,[(13183,w3),(40063,w3),(262111,w62),(524287,w62),(4194271,w62),(33980347,w62)]⟩)) (branch 277102 (offerAt 263935 ⟨16777183,307266982,2147483646,w63,[(17,w98),(13183,w63),(40063,4793539445658558102523181070113),(131071,w2),(524221,w63),(524287,w63),(15990781,w63)]⟩) (offerAt 277102 ⟨2228221,39319501,2147483646,w136,[(61,w6),(13183,w136),(40063,w1),(131071,w0),(262111,w136),(524287,w5),(1114111,w11)]⟩))))) (branch 409311 (branch 350511 (branch 309134 (branch 304955 (offerAt 304052 ⟨4225204231,211588263247,w4,w14,[(13183,4103264683709483883156522476),(40063,w14),(524221,4103264683709483883156522476),(524287,w14),(31981567,w14),(33554167,w14),(142606327,w14),(2147483647,w14)]⟩) (offerAt 304955 ⟨255850591,7121270938,2147483646,w64,[(61,457116714969967258609101952141),(131071,w64),(262111,w64),(896443,w64),(1048573,302882072399380995372045063374),(5128063,w64)]⟩)) (branch 320838 (offerAt 309134 ⟨142606327,5852167519,2147483646,w31,[(61,440643891945039054791971752463),(13183,w31),(40063,w31),(524221,224438137291174623214859881039),(4194271,w31),(16777183,w31),(17825791,w31)]⟩) (offerAt 320838 ⟨33554167,826625437,2147483646,w32,[(17,w33),(61,w32),(13183,w32),(40063,w33),(524221,w32),(4194271,w32),(16777183,w32)]⟩))) (branch 374024 (branch 355376 (offerAt 350511 ⟨524287,8010295,2147483646,w137,[(17,w34),(8191,w99),(13183,w137),(40063,w1),(131071,w0),(499711,w137)]⟩) (offerAt 355376 ⟨1048573,23813722,2147483646,w100,[(40063,w1),(131071,w0),(499711,w100),(524287,w100),(896443,w100),(1048447,w101)]⟩)) (branch 393736 (offerAt 374024 ⟨4225204231,123433244344,w4,w35,[(13183,w35),(40063,w35),(262111,w35),(4194271,w35),(127926013,w138),(142606063,w139),(2147483647,w35)]⟩) (offerAt 393736 ⟨1114111,24176359,2147483646,w102,[(13183,w102),(40063,w1),(131071,w0),(499711,w102),(524287,w102),(1048447,w101),(1114111,190893459616931975925385233364590)]⟩)))) (branch 431291 (branch 412664 (branch 411299 (offerAt 409311 ⟨154889212,8364017530,2147483646,w36,[(13183,w36),(40063,w36),(1048573,w103),(2096893,w36),(17825767,w36),(33554167,w37),(127926013,w36)]⟩) (offerAt 411299 ⟨33980347,643937248,2147483646,w104,[(17,w158),(13183,w104),(131071,w2),(499711,w8),(524221,w104),(5128063,w104)]⟩)) (branch 415310 (offerAt 412664 ⟨79481931,3815132758,2147483646,w140,[(61,409597475354197884212379343608),(13183,w140),(524221,255484553882015793794452289894),(16777183,w140),(33554167,w37),(43588543,1301115476017850735840715370302)]⟩) (offerAt 415310 ⟨4194271,69979399,2147483646,w141,[(61,w6),(13183,w141),(40063,w1),(524221,w141),(2228221,w10),(4194271,w7)]⟩))) (branch 443982 (branch 433328 (offerAt 431291 ⟨2147483647,28588398202,w4,w38,[(13183,w38),(499711,w38),(524221,w38),(5128063,w38),(17825791,w28),(536866807,w38)]⟩) (offerAt 433328 ⟨1048573,20696557,2147483646,w105,[(8191,w105),(13183,w105),(40063,w1),(131071,w0),(265471,w159),(524287,w105)]⟩)) (branch 474558 (offerAt 443982 ⟨1048573,41543278,2147483646,w142,[(61,w6),(40063,w1),(131071,w0),(262111,w142),(524287,w5),(896443,w142)]⟩) (offerAt 474558 ⟨127926013,3783302044,2147483646,w39,[(13183,w39),(40063,w39),(1048573,w39),(2096893,w39),(17825767,w39),(33554167,w37),(63963007,w94)]⟩)))))) (branch 797713 (branch 700021 (branch 628061 (branch 505722 (branch 503895 (offerAt 503692 ⟨5579332543,195985922866,w4,w40,[(17,w160),(13183,w40),(262111,w40),(499711,w40),(5128063,w40),(16777183,w40),(67108351,w160)]⟩) (offerAt 503895 ⟨8912887,297900871,2147483646,w65,[(61,16667762322141747672004362471535),(13183,w65),(40063,6539018468238673506790985045653),(262111,w65),(1048573,w65),(1114111,w65),(4194271,w7)]⟩)) (branch 620711 (offerAt 505722 ⟨8912887,296020750,2147483646,w41,[(13183,w41),(40063,w41),(131071,w2),(262111,w41),(1048573,w41),(7995391,w161),(8912887,w41)]⟩) (offerAt 620711 ⟨33554167,1437542797,2147483646,w15,[(13183,w15),(40063,w15),(524221,w15),(524287,w15),(4194271,w15),(17825791,w16),(31981567,w15)]⟩))) (branch 638834 (branch 632135 (offerAt 628061 ⟨4194271,82040902,2147483646,w66,[(40063,w1),(131071,w66),(499711,w8),(896443,w66),(1048573,w66),(2096893,w66)]⟩) (offerAt 632135 ⟨142606327,6957379993,2147483646,w17,[(13183,w17),(40063,w17),(524221,w17),(524287,w17),(17825791,w17),(31981567,w17),(33554167,w37)]⟩)) (branch 651427 (offerAt 638834 ⟨2123767,54021106,2147483646,w106,[(13183,w106),(40063,w1),(131071,w0),(265471,w106),(524287,w5),(2096893,w106)]⟩) (offerAt 651427 ⟨5578480,267767101,2147483646,w67,[(13183,w67),(40063,w67),(524287,w5),(2096893,w67),(2123767,w67),(4194271,w7)]⟩)))) (branch 761845 (branch 742609 (branch 721546 (offerAt 700021 ⟨524287,8872690,2147483646,w162,[(17,w34),(61,w6),(8191,w99),(13183,w162),(40063,89157669286673703770635501957253),(131071,w0),(524287,w143)]⟩) (offerAt 721546 ⟨7995391,240338200,2147483646,w68,[(61,w69),(13183,w68),(131071,w2),(262111,w68),(1048573,w68),(1114111,w11),(5128063,w68)]⟩)) (branch 742763 (offerAt 742609 ⟨31981567,784517596,2147483646,w42,[(61,w42),(13183,w42),(40063,w42),(524221,w42),(524287,w42),(4194271,w7),(17825791,w16)]⟩) (offerAt 742763 ⟨33554167,904373584,2147483646,w18,[(13183,w18),(40063,w18),(499711,w8),(1048573,w18),(2096893,w18),(4194271,w18),(17825767,w18)]⟩))) (branch 778827 (branch 778050 (offerAt 761845 ⟨33554167,960917026,2147483646,w19,[(13183,w19),(40063,w19),(262111,w19),(1048573,w19),(1114111,w19),(4194271,w19),(7995391,w26)]⟩) (offerAt 778050 ⟨15990781,284766682,2147483646,w144,[(40063,w144),(131071,w2),(524221,w144),(524287,w5),(7995391,w26),(14343103,w13)]⟩)) (branch 794654 (offerAt 778827 ⟨1114111,40994059,2147483646,w107,[(17,50964300006908535097340021588110),(61,w6),(13183,w107),(40063,115578497320953552020308925874801),(131071,w0),(262111,w107),(1048573,w107)]⟩) (offerAt 794654 ⟨4194271,116572393,2147483646,w70,[(13183,w70),(40063,w1),(131071,w2),(265471,w70),(1048447,w70),(1048573,w70)]⟩))))) (branch 940429 (branch 820330 (branch 815276 (branch 808066 (offerAt 797713 ⟨1114111,22047325,2147483646,w108,[(17,54467649951238441208388665345351),(13183,w108),(40063,112075147376623645909260282117560),(131071,w0),(262111,w108),(499711,w108)]⟩) (offerAt 808066 ⟨2147483647,53147628181,w4,w145,[(13183,w3),(40063,w3),(262111,w145),(4194271,w145),(127926013,w138),(142606063,w139)]⟩)) (branch 818902 (offerAt 815276 ⟨6433303,230869273,2147483646,w146,[(17,w98),(40063,w33),(131071,w2),(524221,w146),(524287,w5),(6433303,w146)]⟩) (offerAt 818902 ⟨4194271,102088120,2147483646,w71,[(13183,w71),(40063,w1),(131071,w71),(262111,w71),(265471,w71)]⟩))) (branch 909671 (branch 828583 (offerAt 820330 ⟨524287,9937138,2147483646,w163,[(8191,w99),(13183,w163),(40063,w1),(131071,w0),(265471,w159)]⟩) (offerAt 828583 ⟨142606063,3719630683,2147483646,w72,[(17,w164),(131071,w72),(524221,w72),(524287,w72),(5128063,w72),(6433303,w164)]⟩)) (branch 919352 (offerAt 909671 ⟨941957,39562273,2147483646,w109,[(40063,w1),(131071,w0),(262111,w109),(499711,w109),(896443,w109)]⟩) (offerAt 919352 ⟨1048573,17245369,2147483646,w73,[(17,w34),(8191,w73),(13183,w73),(40063,107777515366081766868633996914872),(131071,w0),(499711,w73),(1048573,w73)]⟩)))) (branch 979370 (branch 961079 (branch 940674 (offerAt 940429 ⟨2123767,35153581,2147483646,w110,[(13183,w110),(40063,w1),(131071,w0),(265471,w110),(524287,w5),(1048447,w110)]⟩) (offerAt 940674 ⟨4979869192,239033721313,w4,w111,[(262111,w111),(4194271,3301199411322362149003242587),(127926013,w138),(142606063,w139),(2147483647,w111),(4225204231,w111)]⟩)) (branch 978866 (offerAt 961079 ⟨2123767,53656693,2147483646,w112,[(13183,w112),(40063,w1),(131071,w0),(524287,w5),(1048447,w112),(2123767,w112)]⟩) (offerAt 978866 ⟨67108351,1990075426,2147483646,w74,[(61,w74),(524221,w74),(5128063,w74),(14343103,w13),(16777183,w74),(67108351,w147)]⟩))) (branch 1013831 (branch 987196 (offerAt 979370 ⟨2147483647,85357003570,w4,w43,[(17,w43),(13183,w3),(40063,w3),(262111,w43),(499711,w43),(524287,w43),(1073733343,w43)]⟩) (offerAt 987196 ⟨7995391,237923248,2147483646,w148,[(61,16379810360102909880790049552375),(40063,6826970430277511298005297964813),(131071,w2),(262111,w148),(896443,w134),(1048573,w148)]⟩)) (branch 1054340 (offerAt 1013831 ⟨2123767,35150632,2147483646,w75,[(8191,w75),(13183,w75),(40063,w1),(131071,w0),(265471,w75),(1048573,w75)]⟩) (branch 1065078 (offerAt 1054340 ⟨556987,20964526,2147483646,w113,[(13183,w113),(40063,w1),(131071,w0),(499711,w113),(524287,w143),(556987,w113)]⟩) (offerAt 1065078 ⟨67108351,2526389041,2147483646,w20,[(13183,w20),(131071,w20),(524221,w20),(5128063,w20),(16777183,w20),(17825791,w16),(31981567,w20)]⟩)))))))) (branch 1593417 (branch 1366190 (branch 1190021 (branch 1146460 (branch 1107183 (branch 1086652 (offerAt 1077685 ⟨19550743,432240004,2147483646,w149,[(17,4887319783364909246822238842011),(61,w69),(13183,w149),(40063,4871046109534945552705407769180),(524221,w149),(524287,w9),(4194271,w7)]⟩) (offerAt 1086652 ⟨348708343,8637769570,2147483646,w44,[(13183,w44),(262111,w44),(499711,w44),(524287,w44),(4194271,w44),(348708343,162639434832601793234649881779)]⟩)) (branch 1112811 (offerAt 1107183 ⟨536866807,14278916878,2147483646,w21,[(13183,w21),(262111,w21),(499711,w21),(524287,w21),(5128063,w21),(17825791,w28),(67108351,w21)]⟩) (offerAt 1112811 ⟨2228221,42190390,2147483646,w76,[(13183,w76),(40063,w1),(131071,w0),(499711,w76),(1048447,w76),(1048573,w76),(1114111,w11)]⟩))) (branch 1178506 (branch 1165766 (offerAt 1146460 ⟨19550743,650568277,2147483646,w114,[(17,w9),(13183,w114),(524221,w114),(524287,w9),(4194271,w7),(19550743,w114)]⟩) (offerAt 1165766 ⟨16777183,486688468,2147483646,w115,[(61,w69),(131071,w2),(524221,w115),(524287,w115),(5128063,w115),(14343103,w13)]⟩)) (branch 1179304 (offerAt 1178506 ⟨31981567,1025789296,2147483646,w77,[(61,w135),(13183,w77),(131071,w2),(524221,w77),(5128063,w77),(16777183,w77),(17825791,w16)]⟩) (offerAt 1179304 ⟨16777183,320768653,2147483646,w78,[(17,w98),(61,w69),(13183,w78),(131071,w2),(524221,w78),(524287,w78),(5128063,w78)]⟩)))) (branch 1298122 (branch 1208711 (branch 1201053 (offerAt 1190021 ⟨2147483647,31277582116,w4,w45,[(13183,w3),(40063,w3),(524221,w45),(4194271,w45),(16777183,w45),(142606327,w45),(2046820351,w45)]⟩) (offerAt 1201053 ⟨67108351,2890316617,2147483646,w22,[(13183,w22),(131071,w22),(262111,w22),(499711,w22),(524287,w22),(5128063,w22),(17825791,w16)]⟩)) (branch 1276513 (offerAt 1208711 ⟨2096893,45199036,2147483646,w79,[(40063,w1),(131071,w0),(499711,w79),(896443,w79),(1048447,w79),(1048573,w79)]⟩) (offerAt 1276513 ⟨31981567,781801036,2147483646,w23,[(61,w23),(13183,w23),(40063,w23),(262111,w23),(1048573,w23),(4194271,w7),(8912887,w23)]⟩))) (branch 1328425 (branch 1309980 (offerAt 1298122 ⟨4194271,58405117,2147483646,w116,[(61,w6),(13183,w116),(40063,w1),(131071,w116),(262111,w116),(524287,w5),(2228221,w10)]⟩) (offerAt 1309980 ⟨1048573,13219261,2147483646,w80,[(17,w34),(8191,w80),(13183,w80),(40063,101767920477781664699050774322190),(131071,w0),(499711,w80),(524287,w80)]⟩)) (branch 1339380 (offerAt 1328425 ⟨8912887,183289000,2147483646,w46,[(13183,w46),(40063,w46),(131071,w2),(262111,w46),(1048573,w46),(1114111,w46),(7995391,w161)]⟩) (offerAt 1339380 ⟨2147483647,34527583960,w4,w47,[(17,w47),(13183,w3),(40063,w3),(262111,w47),(499711,w47),(524287,w47),(33554167,w47)]⟩))))) (branch 1460277 (branch 1400875 (branch 1388135 (branch 1382871 (offerAt 1366190 ⟨1114111,23778712,2147483646,w117,[(17,53343849075108165845786949293701),(61,w6),(13183,w117),(40063,113198948252753921271861998169210),(131071,w0),(262111,w117),(524287,w117)]⟩) (offerAt 1382871 ⟨2228221,64972222,2147483646,w118,[(13183,w118),(40063,w1),(131071,w0),(499711,w8),(1048447,w118),(1048573,w118),(2228221,w10)]⟩)) (branch 1394512 (offerAt 1388135 ⟨235002548,12690137671,2147483646,w81,[(17,w119),(13183,w81),(40063,w81),(524221,w119),(16777183,w81),(31981567,w81),(33554167,w37)]⟩) (offerAt 1394512 ⟨2281409791,62924714923,w4,w48,[(17,w48),(13183,w3),(40063,w3),(499711,w48),(524221,w48),(33554167,w48),(2147483647,w48)]⟩))) (branch 1418431 (branch 1404396 (offerAt 1400875 ⟨1114111,24799231,2147483646,w120,[(17,52754959320066025282887309190120),(13183,w120),(40063,113787838007796061834761638272790),(131071,w0),(499711,w120),(1048447,w101),(1048573,w120)]⟩) (offerAt 1404396 ⟨7995391,128666794,2147483646,w121,[(61,15165350441010395575451020143645),(13183,w121),(40063,8041430349370025603344327373543),(131071,w2),(262111,w121),(1048573,w121),(1114111,w11)]⟩)) (branch 1457001 (offerAt 1418431 ⟨33980347,722103130,2147483646,w122,[(17,2710336282416541690991071138035),(13183,w122),(131071,w2),(262111,w122),(499711,w8),(524287,w9),(5128063,w122)]⟩) (offerAt 1457001 ⟨184410782,8851717603,2147483646,w49,[(40063,w49),(131071,w49),(262111,w49),(1048573,w103),(15990781,w49),(114744703,w49)]⟩)))) (branch 1501619 (branch 1482166 (branch 1461698 (offerAt 1460277 ⟨37588117019,1804229617087,w4,w150,[(13183,1258379877330229294629416576),(40063,1258379877330229294629416576),(262111,722222606583240132562387631),(4194271,3301199411322362149003242587),(127926013,w150),(1140848503,w150)]⟩) (offerAt 1461698 ⟨2046820351,24378805183,2147483646,w50,[(61,w50),(13183,w3),(40063,w3),(524221,w50),(4194271,w50),(16777183,w50),(142606327,w50)]⟩)) (branch 1499477 (offerAt 1482166 ⟨2147483647,24740635702,w4,w123,[(13183,w3),(40063,w3),(524221,w123),(4194271,w123),(33980347,w123)]⟩) (offerAt 1499477 ⟨154485354,8342209183,2147483646,w24,[(13183,w24),(524221,w24),(5128063,w24),(16777183,w24),(17825791,w24),(31981567,w24),(67108351,w147)]⟩))) (branch 1566712 (branch 1536801 (offerAt 1501619 ⟨5128063,138466711,2147483646,w82,[(40063,w82),(499711,w8),(896443,w82),(1048573,w82),(2096893,w82),(4194271,w7)]⟩) (offerAt 1536801 ⟨1114111,17246002,2147483646,w124,[(17,58764557722240430574811877259701),(13183,w124),(40063,107778239605621656542837070203209),(131071,w0),(499711,w124),(524287,w124),(1048447,w101)]⟩)) (branch 1591044 (offerAt 1566712 ⟨511701181,14831352907,2147483646,w125,[(262111,w125),(896443,w125),(1048573,w103),(5128063,w125),(255850591,51953290028769344556399350117)]⟩) (offerAt 1591044 ⟨127926013,3432387910,2147483646,w83,[(17,w9),(13183,w83),(40063,w83),(262111,w83),(524287,w9),(4194271,w83),(63963007,w94)]⟩)))))) (branch 1812622 (branch 1701238 (branch 1644398 (branch 1603294 (branch 1602587 (offerAt 1593417 ⟨2228221,34956778,2147483646,w151,[(61,w6),(13183,w151),(40063,w1),(131071,w0),(524221,w151),(1114111,w11)]⟩) (offerAt 1602587 ⟨4194271,114920347,2147483646,w126,[(13183,w126),(40063,w1),(131071,w2),(524287,w5),(2096893,w126),(2123767,w126)]⟩)) (branch 1643089 (offerAt 1603294 ⟨67108351,1903263622,2147483646,w127,[(17,w9),(13183,w127),(524221,w127),(524287,w9),(5128063,w127),(7995391,w26),(67108351,w147)]⟩) (offerAt 1643089 ⟨142606063,6822084499,2147483646,w12,[(17,w12),(13183,w12),(40063,w12),(262111,w12),(524287,w12),(4194271,w12),(127926013,w12)]⟩))) (branch 1673665 (branch 1646085 (offerAt 1644398 ⟨2147483647,72073910251,w4,w51,[(13183,w3),(40063,w3),(524221,w51),(524287,w51),(31981567,w51),(33554167,w51),(142606327,w51)]⟩) (offerAt 1646085 ⟨2228221,57777559,2147483646,w128,[(13183,w128),(40063,w1),(131071,w0),(262111,w128),(499711,w128),(2228221,w10)]⟩)) (branch 1692586 (offerAt 1673665 ⟨524287,11487973,2147483646,w152,[(17,w34),(61,w6),(13183,w152),(40063,97888577478077357318163199432918),(131071,w0),(262111,w152)]⟩) (offerAt 1692586 ⟨6280481,339146059,2147483646,w84,[(13183,w84),(131071,w2),(499711,w8),(1048573,w84),(2096893,w84),(2228221,w10),(5128063,w84)]⟩)))) (branch 1788325 (branch 1764364 (branch 1727180 (offerAt 1701238 ⟨5128063,78699271,2147483646,w153,[(61,w6),(13183,w153),(40063,9720582603606960354148554242012),(262111,w153),(524287,w5),(2228221,w10),(4194271,w7)]⟩) (offerAt 1727180 ⟨1048447,16164703,2147483646,w129,[(8191,w129),(40063,w1),(131071,w0),(499711,w129),(524287,w143),(896443,w129)]⟩)) (branch 1765680 (offerAt 1764364 ⟨2147483647,36258441388,w4,w154,[(17,w119),(13183,w3),(40063,w3),(499711,w154),(524221,w119),(33554167,w154)]⟩) (offerAt 1765680 ⟨896443,36357925,2147483646,w155,[(61,w6),(40063,w1),(131071,w0),(524221,w155),(896443,w155)]⟩))) (branch 1790229 (branch 1788759 (offerAt 1788325 ⟨21543241,1034075620,2147483646,w85,[(40063,w85),(131071,w2),(524221,w85),(14343103,w13),(15990781,w85),(16777183,w85)]⟩) (offerAt 1788759 ⟨2228221,37512886,2147483646,w130,[(13183,w130),(40063,w1),(131071,w0),(262111,w130),(499711,w130),(1114111,w11)]⟩)) (branch 1802871 (offerAt 1790229 ⟨17825791,464963371,2147483646,w86,[(17,5340427289721446163899192026189),(13183,w86),(40063,4417938603178408635628454585003),(131071,w2),(524221,w86),(15990781,w86),(16777183,w86)]⟩) (offerAt 1802871 ⟨5128063,178076701,2147483646,w165,[(17,24847740502483988861492869882773),(13183,4807832382232375002588067188094),(40063,w33),(131071,w2),(499711,w166),(524221,w165)]⟩))))) (branch 1960616 (branch 1892387 (branch 1853789 (branch 1832103 (offerAt 1812622 ⟨356011177,17088536578,2147483646,w87,[(13183,w87),(131071,w87),(524221,w87),(5128063,w87),(17825791,w28),(63963007,w94)]⟩) (offerAt 1832103 ⟨5128063,152443861,2147483646,w88,[(13183,w88),(40063,w88),(131071,w2),(499711,w8),(1048573,w88),(2096893,w88),(2228221,w10)]⟩)) (branch 1862840 (offerAt 1853789 ⟨5128063,109945816,2147483646,w131,[(61,w6),(13183,w131),(262111,w131),(524287,w5),(2228221,w10),(4194271,w7),(5128063,w131)]⟩) (offerAt 1862840 ⟨524287,6004933,2147483646,w89,[(17,w34),(61,w89),(8191,w99),(13183,w89),(40063,w89),(131071,w89)]⟩))) (branch 1925035 (branch 1909915 (offerAt 1892387 ⟨17825791,899404966,2147483646,w52,[(13183,w52),(40063,w52),(131071,w2),(524221,w52),(15990781,w52),(16777183,w52),(17825791,w16)]⟩) (offerAt 1909915 ⟨33554167,869396980,2147483646,w53,[(61,w53),(40063,w53),(524221,w53),(524287,w53),(4194271,w53),(14343103,w13)]⟩)) (branch 1927499 (offerAt 1925035 ⟨17825767,466287424,2147483646,w54,[(13183,w54),(40063,w54),(499711,w8),(1048573,w54),(2096893,w54),(2228221,w54),(4194271,w7)]⟩) (offerAt 1927499 ⟨15990781,226625140,2147483646,w132,[(17,w98),(13183,w132),(40063,w33),(131071,w2),(524221,w132),(524287,w5),(7995391,w132)]⟩)))) (branch 2031771 (branch 2023154 (branch 1974665 (offerAt 1960616 ⟨2147483647,28137602326,w4,w25,[(13183,w25),(262111,w25),(499711,w25),(524287,w25),(5128063,w25),(17825791,w28),(536866807,w25)]⟩) (offerAt 1974665 ⟨17825791,496593388,2147483646,w90,[(17,w158),(61,w69),(13183,w90),(131071,w2),(524221,w90),(5128063,w90),(16777183,w90)]⟩)) (branch 2025618 (offerAt 2023154 ⟨5128063,200157967,2147483646,w167,[(17,25058546727743949988750041704585),(13183,4597026156972413875330895366281),(40063,w33),(131071,w2),(262111,w167),(499711,w166),(524287,w5)]⟩) (offerAt 2025618 ⟨16777183,452731852,2147483646,w91,[(40063,w91),(131071,w2),(524221,w91),(524287,w91),(14343103,w13),(15990781,w91)]⟩))) (branch 2050685 (branch 2036167 (offerAt 2031771 ⟨124988801,6749395327,2147483646,w55,[(13183,w55),(40063,w55),(262111,w55),(1048573,w103),(8912887,w55),(31981567,w55),(33554167,w37)]⟩) (offerAt 2036167 ⟨67108351,2602622353,2147483646,w56,[(13183,w56),(131071,w56),(499711,w56),(524221,w56),(5128063,w56),(17825791,w16)]⟩)) (branch 2053303 (offerAt 2050685 ⟨4194271,95643502,2147483646,w133,[(13183,w133),(40063,w1),(499711,w8),(1048573,w133),(1114111,w11),(2096893,w133),(4194271,w7)]⟩) (branch 2070341 (offerAt 2053303 ⟨1114111,21138868,2147483646,w156,[(17,55130944135936712419586153808015),(61,w6),(13183,w156),(40063,111411853191925374698062793654896),(131071,w0),(524221,w156)]⟩) (offerAt 2070341 ⟨536866807,13552958413,2147483646,w57,[(13183,w57),(499711,w57),(524221,w57),(5128063,w57),(17825791,w28),(67108351,w57)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    13 start (by decide +kernel)
end OMA.Closed257Single.R0001

namespace OMA.Closed257Single.R0002
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨103,[17,61,79,103],0,49366380621222924779520,24937112035458883925665⟩
def frontier : List State := [⟨8191,[17,79,127,823,1951,8191],0,83260348749520328107773798603816960,41652771890849608453497370041269065⟩,⟨131071,[17,61,8191,13183,40063,131071],0,1389054845746078784499176932888072100260085760,694850547950597204197581529753296570117355285⟩]
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 63832063 (branch 998847 (branch 69567 (branch 15615 (branch 3901 (branch 1263 (branch 627 (branch 255 (branch 205 (branch 135 11 3) (branch 243 5 3)) (branch 411 (branch 315 3 3) (branch 511 3 (branch 543 7 3)))) (branch 1023 (branch 975 (branch 973 3 7) (branch 1015 3 5)) (branch 1083 (branch 1081 3 23) (branch 1255 3 (branch 1261 5 13))))) (branch 2173 (branch 2031 (branch 1647 (branch 1645 3 5) (branch 1947 3 3)) (branch 2073 (branch 2047 3 23) (branch 2163 3 (branch 2167 3 11)))) (branch 2685 (branch 2511 (branch 2175 41 3) (branch 2523 3 (branch 2527 3 7))) (branch 3295 (branch 3291 3 3) (branch 3501 5 (branch 3895 3 5)))))) (branch 7807 (branch 5007 (branch 4147 (branch 4063 (branch 3903 47 3) (branch 4095 17 3)) (branch 4335 (branch 4317 11 3) (branch 4347 3 (branch 4351 3 19)))) (branch 6583 (branch 5055 (branch 5047 3 7) (branch 5371 3 41)) (branch 7003 (branch 6591 29 3) (branch 7791 47 (branch 7803 3 3))))) (branch 10015 (branch 8653 (branch 8295 (branch 8127 37 3) (branch 8635 3 5)) (branch 8671 (branch 8655 17 3) (branch 8695 13 (branch 8703 5 3)))) (branch 10675 (branch 10047 (branch 10045 5 5) (branch 10095 3 (branch 10641 3 3))) (branch 12565 (branch 10743 5 3) (branch 13167 5 (branch 14007 3 3))))))) (branch 34615 (branch 21453 (branch 17407 (branch 16591 (branch 16383 (branch 16255 3 5) (branch 16557 3 3)) (branch 17307 (branch 17271 47 3) (branch 17311 3 (branch 17391 7 3)))) (branch 20095 (branch 20065 (branch 20031 13 3) (branch 20091 5 3)) (branch 20221 (branch 20191 5 61) (branch 20223 73 (branch 21351 3 3))))) (branch 31165 (branch 26367 (branch 26335 (branch 25131 3 3) (branch 26365 5 5)) (branch 28015 (branch 27981 3 3) (branch 30985 5 (branch 30987 5 3)))) (branch 32761 (branch 31213 (branch 31167 5 3) (branch 31215 7 (branch 32511 3 3))) (branch 32767 (branch 32763 181 3) (branch 33115 7 (branch 33183 5 3)))))) (branch 55963 (branch 40443 (branch 38185 (branch 34783 (branch 34623 5 3) (branch 34815 7 3)) (branch 40183 (branch 40131 5 3) (branch 40191 11 (branch 40383 3 3)))) (branch 42907 (branch 42565 (branch 40447 3 11) (branch 42567 5 3)) (branch 52671 (branch 52323 107 3) (branch 52731 3 (branch 52735 3 5))))) (branch 64477 (branch 62335 (branch 61971 (branch 56031 191 3) (branch 62331 3 3)) (branch 62431 (branch 62427 5 3) (branch 62461 149 (branch 62463 7 3)))) (branch 66231 (branch 65523 (branch 65023 7 7) (branch 65527 3 (branch 65535 7 3))) (branch 69085 (branch 66367 3 7) (branch 69087 5 (branch 69231 3 3)))))))) (branch 262095 (branch 131055 (branch 100527 (branch 80887 (branch 80125 (branch 76371 (branch 69631 3 179) (branch 76981 3 23)) (branch 80367 (branch 80127 5 3) (branch 80383 3 (branch 80767 31 17)))) (branch 85405 (branch 85131 (branch 80895 47 3) (branch 85135 3 5)) (branch 85815 (branch 85407 5 3) (branch 100321 3 (branch 100525 13 5))))) (branch 124663 (branch 105463 (branch 104643 (branch 104641 3 269) (branch 105343 3 7)) (branch 111927 (branch 105471 263 3) (branch 112063 3 (branch 123943 7 41)))) (branch 124927 (branch 124855 (branch 124671 7 3) (branch 124863 5 (branch 124923 3 3))) (branch 129985 (branch 128955 11 3) (branch 130047 5 (branch 131047 3 7)))))) (branch 170271 (branch 152917 (branch 138175 (branch 132735 (branch 132463 3 31) (branch 138171 3 3)) (branch 139135 (branch 138463 5 13) (branch 139263 5 (branch 152743 3 23)))) (branch 160273 (branch 160251 (branch 153963 29 3) (branch 160255 3 5)) (branch 160767 (branch 160735 83 5) (branch 161535 3 (branch 161775 3 3))))) (branch 223855 (branch 201051 (branch 170815 (branch 170811 3 3) (branch 171631 5 59)) (branch 209041 (branch 201055 3 5) (branch 210687 7 (branch 210927 3 3)))) (branch 249711 (branch 247887 (branch 224127 5 3) (branch 249327 3 (branch 249343 3 23))) (branch 249855 (branch 249847 3 13) (branch 257911 3 (branch 260095 349 5))))))) (branch 515823 (branch 340527 (branch 305835 (branch 276351 (branch 262143 (branch 262141 3 11) (branch 264927 3 3)) (branch 278271 (branch 276927 3 3) (branch 278493 3 (branch 278527 3 223)))) (branch 321471 (branch 320511 (branch 320503 3 79) (branch 320547 3 3)) (branch 323071 (branch 321535 3 5) (branch 323551 7 (branch 340525 19 5))))) (branch 421885 (branch 343773 (branch 341631 (branch 340543 3 7) (branch 343263 3 3)) (branch 402111 (branch 402103 3 13) (branch 421375 3 (branch 421855 5 5)))) (branch 448255 (branch 447711 (branch 421887 5 3) (branch 447843 3 (branch 448221 3 3))) (branch 498655 (branch 495775 5 5) (branch 498687 5 (branch 499695 3 3)))))) (branch 681051 (branch 552687 (branch 524283 (branch 524191 (branch 520191 3 3) (branch 524223 19 3)) (branch 530941 (branch 526761 3 3) (branch 530943 59 (branch 552685 3 5)))) (branch 641023 (branch 556953 (branch 556543 3 13) (branch 557055 3 (branch 641007 3 3))) (branch 643071 (branch 642943 137 7) (branch 646143 3 (branch 647103 3 3))))) (branch 842751 (branch 683247 (branch 681087 (branch 681055 3 5) (branch 683245 3 5)) (branch 801601 (branch 686527 3 19) (branch 804207 17 (branch 804223 3 7)))) (branch 895687 (branch 843771 (branch 843711 3 3) (branch 843775 3 (branch 895683 5 3))) (branch 997311 (branch 991551 13 3) (branch 997375 3 (branch 998845 5 5))))))))) (branch 8387071 (branch 3216831 (branch 1791363 (branch 1282015 (branch 1048567 (branch 1031647 (branch 999421 (branch 999391 3 97) (branch 999423 53 3)) (branch 1048383 (branch 1034737 157 11) (branch 1048441 3 (branch 1048443 17 3)))) (branch 1105371 (branch 1061853 (branch 1048575 13 3) (branch 1061883 3 3)) (branch 1113087 (branch 1105375 3 5) (branch 1113907 3 (branch 1113975 73 3))))) (branch 1366495 (branch 1294207 (branch 1285887 (branch 1282047 5 3) (branch 1292287 3 653)) (branch 1362141 (branch 1362111 53 3) (branch 1362175 3 (branch 1366491 5 3)))) (branch 1687423 (branch 1608325 (branch 1603203 5 3) (branch 1608415 5 (branch 1608447 5 3))) (branch 1687551 (branch 1687543 29 11) (branch 1708941 3 (branch 1791361 3 11)))))) (branch 2097145 (branch 1998783 (branch 1792887 (branch 1791375 (branch 1791367 3 317) (branch 1792885 3 5)) (branch 1997691 (branch 1994751 3 3) (branch 1997695 3 (branch 1998481 5 37)))) (branch 2096767 (branch 1998847 (branch 1998843 3 3) (branch 2069475 991 3)) (branch 2096887 (branch 2096883 233 3) (branch 2096895 13 (branch 2097135 3 3))))) (branch 2564095 (branch 2226175 (branch 2097151 (branch 2097147 5 3) (branch 2210751 7 3)) (branch 2227951 (branch 2227815 5 3) (branch 2228223 11 (branch 2564031 3 3)))) (branch 2724351 (branch 2588415 (branch 2571775 5 5) (branch 2596525 3 (branch 2724207 5 3))) (branch 2732991 (branch 2732983 3 11) (branch 3206407 3 (branch 3210097 23 11))))))) (branch 4456413 (branch 3996963 (branch 3582723 (branch 3374485 (branch 3371005 (branch 3216895 3 5) (branch 3371007 5 3)) (branch 3375087 (branch 3374847 5 3) (branch 3375103 3 (branch 3417883 19 7)))) (branch 3585775 (branch 3582751 (branch 3582735 3 3) (branch 3585771 1579 3)) (branch 3989503 (branch 3989247 5 3) (branch 3995383 7 (branch 3995391 7 3))))) (branch 4194295 (branch 4193535 (branch 3997687 (branch 3997567 3 7) (branch 3997695 317 3)) (branch 4193775 (branch 4193767 3 41) (branch 4193791 3 (branch 4194291 7 3)))) (branch 4421485 (branch 4247413 (branch 4194303 5 3) (branch 4247415 131 (branch 4384297 3 797))) (branch 4421503 (branch 4421487 5 3) (branch 4452351 1279 (branch 4455903 3 3)))))) (branch 6748971 (branch 5448447 (branch 5143551 (branch 5127565 (branch 4456447 3 59) (branch 5128191 5 3)) (branch 5193051 (branch 5176831 3 11) (branch 5448415 3 (branch 5448445 5 5)))) (branch 6420195 (branch 5448703 (branch 5448565 3 5) (branch 5465967 13 (branch 6412815 3 3))) (branch 6433791 (branch 6433663 3 811) (branch 6742011 3 (branch 6742015 3 5))))) (branch 7978491 (branch 6835767 (branch 6750175 (branch 6749695 3 5) (branch 6750207 5 3)) (branch 7165503 (branch 7165447 3 41) (branch 7171543 3 (branch 7171551 1871 3)))) (branch 7993927 (branch 7979007 (branch 7978495 3 5) (branch 7990767 3 (branch 7990783 3 59))) (branch 7995375 (branch 7995135 17 3) (branch 8277901 3 (branch 8277903 19 3)))))))) (branch 20512255 (branch 13499391 (branch 8911807 (branch 8494827 (branch 8388541 (branch 8387551 (branch 8387535 7 3) (branch 8387583 137 3)) (branch 8388583 (branch 8388543 7 3) (branch 8388591 7 (branch 8388607 3 47)))) (branch 8842975 (branch 8768595 (branch 8494831 3 41) (branch 8842971 3 3)) (branch 8904703 (branch 8843007 5 3) (branch 8911261 23 (branch 8911263 53 3))))) (branch 10896895 (branch 10256383 (branch 10255131 (branch 8912895 937 3) (branch 10256127 3 3)) (branch 10353663 (branch 10287103 59 83) (branch 10896831 3 (branch 10896891 3 3)))) (branch 12825631 (branch 10920001 (branch 10897131 5 3) (branch 10931935 17 (branch 10931967 5 3))) (branch 13484023 (branch 12867327 7 3) (branch 13484031 7 (branch 13497943 3 101)))))) (branch 16555807 (branch 15981535 (branch 14331007 (branch 13500415 (branch 13500351 3 3) (branch 14330895 5 3)) (branch 15956983 (branch 14343087 131 3) (branch 15956991 7 (branch 15958015 3 5)))) (branch 15990751 (branch 15987855 (branch 15981567 5 3) (branch 15990271 3 11)) (branch 16505113 (branch 15990783 7 3) (branch 16505115 17 (branch 16555803 3 3))))) (branch 16777215 (branch 16775103 (branch 16774143 (branch 16642705 17 5) (branch 16775071 3 1447)) (branch 16777083 (branch 16775167 3 1531) (branch 16777087 3 (branch 16777167 71 3)))) (branch 17809407 (branch 17537191 (branch 16989655 3 5) (branch 17685943 7 (branch 17685951 11 3))) (branch 17823615 (branch 17822523 3 3) (branch 17825775 3 (branch 20510263 3 239))))))) (branch 33550335 (branch 27000703 (branch 21863935 (branch 21793783 (branch 20574207 (branch 20512767 5 3) (branch 21793663 3 71)) (branch 21794263 (branch 21793791 11 3) (branch 21840003 61 (branch 21863871 3 3)))) (branch 26968047 (branch 25735165 (branch 25734655 5 5) (branch 25735167 5 3)) (branch 26995887 (branch 26968063 3 643) (branch 26998783 3 (branch 27000625 7 5))))) (branch 31963135 (branch 28662015 (branch 27343071 (branch 27000831 157 3) (branch 28661791 3 37)) (branch 31913983 (branch 31913967 3 3) (branch 31916031 139 (branch 31963071 3 3)))) (branch 33111607 (branch 31981563 (branch 31980543 5 3) (branch 33010227 3 (branch 33010231 3 2243))) (branch 33285411 (branch 33111615 139 3) (branch 33550143 3 (branch 33550207 3 761)))))) (branch 41025535 (branch 35371903 (branch 33554367 (branch 33554335 (branch 33554175 3 3) (branch 33554365 5 5)) (branch 33877441 (branch 33554431 3 31) (branch 33979311 13 (branch 35371887 3 3)))) (branch 35651551 (branch 35645055 (branch 35618815 7 5) (branch 35651311 3 (branch 35651481 23 3))) (branch 39101211 (branch 35651583 13 3) (branch 41020527 3 (branch 41024511 3 3))))) (branch 43727871 (branch 41592721 (branch 41414653 (branch 41148415 5 5) (branch 41414655 7 3)) (branch 43587567 (branch 43587327 2969 3) (branch 43588527 3 (branch 43680007 3 7)))) (branch 53991775 (branch 51470331 (branch 51469311 3 3) (branch 53936095 3 (branch 53936127 5 3))) (branch 54001407 (branch 53997567 5 3) (branch 63827935 3 (branch 63827967 5 3)))))))))) (branch 8169475647 (branch 511626241 (branch 135509767 (branch 87177085 (branch 67108863 (branch 67096575 (branch 66020455 (branch 63961087 (branch 63926271 47 3) (branch 63963127 19 619)) (branch 66223215 (branch 66020463 5 3) (branch 66570823 3 (branch 67096573 11 397)))) (branch 67108333 (branch 67100415 (branch 67100287 3 29) (branch 67100671 3 11)) (branch 67108671 (branch 67108335 17 3) (branch 67108731 3 (branch 67108735 3 5))))) (branch 71303167 (branch 71237631 (branch 70743775 (branch 67754883 3 3) (branch 70743807 5 3)) (branch 71302623 (branch 71290111 3 31) (branch 71302963 3 (branch 71303103 157 3)))) (branch 82296831 (branch 82041055 (branch 78202423 13 13) (branch 82049023 5 (branch 82051071 7 3))) (branch 82829311 (branch 82829307 3 3) (branch 83185443 463 (branch 87175135 3 5)))))) (branch 127852287 (branch 107983551 (branch 87455743 (branch 87360015 (branch 87177087 5 3) (branch 87455487 3 3)) (branch 102940663 (branch 102938623 31 971) (branch 107872191 7 (branch 107872255 3 5)))) (branch 109372287 (branch 108003327 (branch 107995135 3 5) (branch 109372285 3 5)) (branch 127655935 (branch 127655871 3 3) (branch 127664127 5 (branch 127852285 3 5))))) (branch 134200831 (branch 132446431 (branch 127926255 (branch 127922175 3 3) (branch 132040911 3 3)) (branch 134193147 (branch 133141647 13 3) (branch 134193151 3 (branch 134200575 1381 3)))) (branch 134216703 (branch 134216667 (branch 134201343 41 3) (branch 134216671 3 (branch 134216701 229 31))) (branch 134217463 (branch 134217343 3 13) (branch 134217471 19 (branch 134217727 3 7))))))) (branch 268402687 (branch 215744383 (branch 165658623 (branch 142605927 (branch 142475263 (branch 141487551 19 3) (branch 142580223 7 3)) (branch 142606335 (branch 142606207 3 131) (branch 164098047 3 (branch 165658615 3 5)))) (branch 174910971 (branch 174354171 (branch 174350271 3 3) (branch 174354175 3 5)) (branch 205877247 (branch 174910975 3 5) (branch 205881327 3 (branch 215742865 3 5))))) (branch 255311871 (branch 215990271 (branch 215963905 (branch 215744511 101 3) (branch 215967103 5 11)) (branch 218744571 (branch 216006655 3 5) (branch 218744575 3 (branch 255296113 5 23)))) (branch 266283295 (branch 255704571 (branch 255328255 3 5) (branch 255704575 3 (branch 255844351 5 7))) (branch 268386303 (branch 268386295 5 5) (branch 268401151 3 (branch 268401663 17 3)))))) (branch 332740801 (branch 282975103 (branch 268433407 (branch 268433343 (branch 268433335 7 5) (branch 268433403 3 3)) (branch 268434927 (branch 268434687 11 3) (branch 268434943 3 (branch 268435455 7 3)))) (branch 285212415 (branch 285210493 (branch 284950527 67 3) (branch 285210495 83 (branch 285211855 3 5))) (branch 328196095 (branch 285212671 3 149) (branch 331317231 5 (branch 331317247 3 9067))))) (branch 431927811 (branch 349821951 (branch 348708351 (branch 348700543 4721 37) (branch 349821943 3 4691)) (branch 431485731 (branch 411754495 3 5) (branch 431488767 3 (branch 431489023 3 7)))) (branch 437489151 (branch 431980543 (branch 431934207 3 3) (branch 432013311 71 (branch 437489143 3 7))) (branch 510656511 (branch 510592227 3 3) (branch 511409143 3 (branch 511409151 7 3)))))))) (branch 1399287775 (branch 862978047 (branch 570420987 (branch 536866671 (branch 536772591 (branch 511705023 (branch 511688703 7 3) (branch 532566591 3 3)) (branch 536802303 (branch 536772607 3 7) (branch 536803327 3 (branch 536805375 5197 3)))) (branch 536869855 (branch 536866815 (branch 536866687 3 7) (branch 536869375 3 5)) (branch 536870911 (branch 536869887 5 3) (branch 561189937 233 (branch 565950207 7 3))))) (branch 697416685 (branch 570425343 (branch 570423711 (branch 570420991 3 7) (branch 570424831 3 31)) (branch 662634463 (branch 656392191 3 3) (branch 662634495 2003 (branch 697401087 3 3)))) (branch 822050257 (branch 697416703 (branch 697416687 5 3) (branch 699643887 31 (branch 699643903 3 7))) (branch 862971463 (branch 823508991 7 3) (branch 862976401 3257 (branch 862977535 7 5)))))) (branch 1073733631 (branch 1023377407 (branch 874978287 (branch 864019825 (branch 863868415 3 5) (branch 864026623 5 6091)) (branch 1021313023 (branch 1021184455 3 5) (branch 1022818287 19 (branch 1022818303 3 13)))) (branch 1073606655 (branch 1073545183 (branch 1023410043 13 3) (branch 1073545215 1483 3)) (branch 1073733375 (branch 1073610751 3 19) (branch 1073733613 3 (branch 1073733615 29 3))))) (branch 1140849663 (branch 1073741823 (branch 1073739711 (branch 1073738751 8941 3) (branch 1073739775 3 5)) (branch 1131900415 (branch 1122379875 3 3) (branch 1140641757 5 (branch 1140841975 3 5)))) (branch 1330963207 (branch 1312544005 (branch 1140850687 3 19) (branch 1312784383 5 (branch 1325268927 29 3))) (branch 1394833371 (branch 1394802175 7 5) (branch 1394833375 3 (branch 1394833407 5 3))))))) (branch 3451912191 (branch 2147467227 (branch 2042368911 (branch 1646716405 (branch 1641679921 (branch 1399287807 5 3) (branch 1644100515 7 3)) (branch 1725955071 (branch 1647017983 5 13) (branch 1725956095 3 (branch 1728053247 5 3)))) (branch 2147090367 (branch 2045636607 (branch 2042626047 3 3) (branch 2130266367 3 3)) (branch 2147213311 (branch 2147090431 3 7247) (branch 2147466685 71 (branch 2147466687 5 3))))) (branch 2650537983 (branch 2281283515 (branch 2147479423 (branch 2147467231 3 7) (branch 2263800831 17 3)) (branch 2281694847 (branch 2281683933 5 3) (branch 2281701375 3 (branch 2625568767 3 3)))) (branch 3283359843 (branch 2789666751 (branch 2661926415 3 3) (branch 2789666815 3 (branch 2798575615 5 5))) (branch 3293432811 (branch 3288201031 3 31) (branch 3294035967 3 (branch 3451910143 3 11)))))) (branch 4562567031 (branch 4294933371 (branch 4091273215 (branch 4084737823 (branch 3499913215 3 5) (branch 4085252095 23789 5)) (branch 4294180735 (branch 4260532735 5 5) (branch 4294180863 5 (branch 4294426623 3 3)))) (branch 4294955007 (branch 4294934455 (branch 4294933375 3 5) (branch 4294934463 5 (branch 4294955005 3 5))) (branch 4294967293 (branch 4294958847 3 3) (branch 4294967295 9241 (branch 4527601663 3 13))))) (branch 5579333631 (branch 5251137535 (branch 4563389695 (branch 4563367867 3 1031) (branch 4563402751 5 191)) (branch 5323852831 (branch 5301075967 5 11) (branch 5579333485 11 (branch 5579333487 5 3)))) (branch 6588071935 (branch 6566719687 (branch 5597151231 3 3) (branch 6576402063 11 (branch 6586865623 3 13))) (branch 6903824383 (branch 6903820287 5 3) (branch 6999826431 113 (branch 7277765955 3 3))))))))) (branch 178538676223 (branch 36507117567 (branch 17177706495 (branch 9126735735 (branch 8589868911 (branch 8588361471 (branch 8182546431 (branch 8170504191 3 3) (branch 8521065471 3 3)) (branch 8588853247 (branch 8588361727 3 11) (branch 8589866743 13 (branch 8589866751 17 3)))) (branch 8589917695 (branch 8589910011 (branch 8589868927 3 761) (branch 8589910015 3 5)) (branch 8589934591 (branch 8589934587 5 3) (branch 9055203327 7 (branch 9125134063 3 229))))) (branch 13152804127 (branch 10602151935 (branch 9126805503 (branch 9126779391 3 3) (branch 10099331905 3 5)) (branch 11158666971 (branch 10647705663 3 3) (branch 11194302463 3 (branch 13133439375 24151 3)))) (branch 16340976241 (branch 13807648767 (branch 13807640575 23 5) (branch 14555531911 3 (branch 16338951295 3541 5))) (branch 16365092863 (branch 16341008383 59 7) (branch 17042130943 7 (branch 17176722943 59 23)))))) (branch 27615281151 (branch 18250268127 (branch 17179820031 (branch 17179733503 (branch 17179733487 3 3) (branch 17179737855 17 3)) (branch 17179869175 (branch 17179835391 3 3) (branch 17179869183 5 (branch 18110406655 3 5)))) (branch 21295411327 (branch 20198663811 (branch 18253611007 3 1109) (branch 21204303871 3 331)) (branch 26266878751 (branch 22388604927 23 3) (branch 26305608255 109 (branch 27615243217 3 146647))))) (branch 34355412991 (branch 32681952483 (branch 29111063823 (branch 27615297535 3 5) (branch 32677902591 3 3)) (branch 32730185727 (branch 32682016767 3 3) (branch 34084261887 3 (branch 34353445887 3 3)))) (branch 34359738351 (branch 34359475711 (branch 34359466975 131 5) (branch 34359640063 11 (branch 34359670783 7 33773))) (branch 36220813311 (branch 34359738367 3 31) (branch 36500536255 3 (branch 36506942943 5 3))))))) (branch 73014444031 (branch 65364033535 (branch 52533757503 (branch 42408607743 (branch 40397327623 (branch 36507222015 3 3) (branch 42009100287 47 3)) (branch 44634669055 (branch 42590822655 3 3) (branch 44705644945 5 (branch 44777209855 5 5)))) (branch 55230595071 (branch 52704575487 (branch 52611216511 3 7) (branch 55230562303 3 7)) (branch 64437970207 (branch 55998611455 3 5) (branch 65355805183 13 (branch 65363904967 5743 1171))))) (branch 68719280127 (branch 68706891775 (branch 68168523775 (branch 65460371455 5 5) (branch 68465343345 5 3)) (branch 68718933951 (branch 68710825983 5 3) (branch 68718951423 3 (branch 68719280095 3 5)))) (branch 73001072511 (branch 68719476703 (branch 68719341567 3 3) (branch 68719476735 17 (branch 72441626623 3 281))) (branch 73014235101 (branch 73013885887 3 29) (branch 73014235135 3 (branch 73014443997 5 3)))))) (branch 137437867903 (branch 105409150975 (branch 85181645311 (branch 84018200575 (branch 84017960197 38197 37) (branch 84817215487 5 19)) (branch 89554419711 (branch 89269338111 7 3) (branch 105067515007 3 (branch 105408849397 7 32261)))) (branch 130727809935 (branch 111997222911 (branch 110461124607 5 3) (branch 128875940415 3 (branch 130711610367 3 3))) (branch 136930686691 (branch 130728067071 3 3) (branch 137413783551 23 (branch 137421651967 3 28627))))) (branch 146028470203 (branch 137438683135 (branch 137438560191 (branch 137437902847 7 7) (branch 137438560255 3 5)) (branch 137438953471 (branch 137438953407 5 3) (branch 146002145023 223 (branch 146027771775 7 3)))) (branch 168035920395 (branch 146028887995 (branch 146028470271 7 3) (branch 146028888063 5 (branch 161589310495 3 5))) (branch 169633136767 (branch 168036401151 3 3) (branch 169634430975 43 (branch 170363290623 3 3)))))))) (branch 883682779135 (branch 339268861951 (branch 274843303935 (branch 220922380287 (branch 210817698795 (branch 210135030015 (branch 179086292305 302213 5) (branch 210444862755 3 3)) (branch 220920694783 (branch 210818301951 3 3) (branch 220921945743 55823 (branch 220922249215 3 5)))) (branch 261841481727 (branch 232888510591 (branch 232888510527 3 3) (branch 257751880831 11 17)) (branch 272674095103 (branch 261841485823 3 41) (branch 273861373383 107 (branch 274827567103 3 677))))) (branch 289766506495 (branch 274877120383 (branch 274875805695 (branch 274875735807 3 3) (branch 274875809791 3 11)) (branch 274877366271 (branch 274877120511 1511 3) (branch 274877906815 3 (branch 274877906943 5 3)))) (branch 323178620991 (branch 292055543551 (branch 292004290047 5 3) (branch 292056940407 389 (branch 292057776127 3 13))) (branch 336072802303 (branch 336071840791 3 401) (branch 339266273535 7 (branch 339268194625 3 5)))))) (branch 549655134207 (branch 447988891645 (branch 421635397591 (branch 357645159567 (branch 357077352447 439 3) (branch 358217678845 3 5)) (branch 441841389567 (branch 421636603903 1021 59) (branch 441844498431 3 (branch 441844760575 3 5)))) (branch 515503761663 (branch 465777021055 (branch 447988891647 5 3) (branch 465777021183 5 3)) (branch 523682971647 (branch 523682963455 3 5) (branch 545348190207 3 (branch 547722746767 3 7))))) (branch 579528591505 (branch 549754240767 (branch 549751611391 (branch 549751471615 3 5) (branch 549751619583 18583 3)) (branch 549754732543 (branch 549754241023 3 13) (branch 549755813631 17 (branch 549755813887 3 7)))) (branch 678537723903 (branch 646357241983 (branch 579533012991 5 3) (branch 672145604607 149 (branch 678536389251 3 3))) (branch 841779451021 (branch 715290319135 3 5) (branch 841779451023 788107 (branch 843273207807 3 3))))))) (branch 3534751131903 (branch 1357072778503 (branch 1099503222783 (branch 931554042367 (branch 883689521151 (branch 883687782975 5 3) (branch 931554042111 3 3)) (branch 1047365943295 (branch 1047365926911 13 3) (branch 1090696380415 5 (branch 1099310268415 5 5)))) (branch 1159066025983 (branch 1099511627263 (branch 1099509465087 3 3) (branch 1099511627775 7 3)) (branch 1292714483967 (branch 1292714463745 191 5) (branch 1344291209215 3 (branch 1357065073921 5 604559))))) (branch 2094731853823 (branch 1683558902047 (branch 1430580638271 (branch 1357075447807 13 1327) (branch 1683558902043 3 3)) (branch 1767379042303 (branch 1767375565951 11 19) (branch 1863108084223 7 (branch 1863108084735 73 3)))) (branch 2318132051967 (branch 2181392760831 (branch 2094731886591 7 3) (branch 2199018930175 3 (branch 2199023255551 5 13367))) (branch 2861161276527 (branch 2714150895615 3 3) (branch 3367117804095 3 (branch 3534731116543 3 11)))))) (branch 9272528207871 (branch 5722322553055 (branch 4398004305985 (branch 3726216169471 (branch 3534758084607 3 3) (branch 4189463707647 3163 3)) (branch 4398037860351 (branch 4398012956671 5 311) (branch 4398046511103 3 (branch 4636264103935 3 5)))) (branch 8378927415295 (branch 7069462233087 (branch 6734235608191 5 7) (branch 7069502263807 3 (branch 7069516169215 317 5))) (branch 8796025913343 (branch 8796008611971 5 3) (branch 8796075720703 3 (branch 8796093022207 47 431))))) (branch 17592051826687 (branch 14139004527615 (branch 13468471216383 (branch 11444645106111 3 3) (branch 14138924466175 3 5)) (branch 16757726978305 (branch 14139032338431 3 3) (branch 16757854830591 5 (branch 17592017223943 3 211)))) (branch 28277848932351 (branch 17592186044415 (branch 17592151441407 13 3) (branch 22889290212223 3 (branch 26936942432767 29 164531))) (branch 28278064676863 (branch 28278009055231 3 13) (branch 33515453956611 29669 (branch 33515709661183 3 338777)))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%4194303
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 101412827781409042953011470934421
  let w1 : ℕ := 269183527472582094454891287325066
  let w2 : ℕ := 610859002238040212952859739358691
  let w3 : ℕ := 20286124708599206022385489104170
  let w4 : ℕ := 27043264923104703563791791050683
  let w5 : ℕ := 2596475286622014875841085487422540
  let w6 : ℕ := 27489042845096154953639741140359
  let w7 : ℕ := 32263427269404441911881550996559720
  let w8 : ℕ := 432692367722428817632618386793450
  let w9 : ℕ := 6338301382155062435152289454735
  let w10 : ℕ := 2150857760909232080929456473400531
  let w11 : ℕ := 227466378817970489945199418149300
  let w12 : ℕ := 13521712923070810754975254200588
  let w13 : ℕ := 6567192577819314473883873938479300
  let w14 : ℕ := 649116964274299081661562579689115
  let w15 : ℕ := 2305843009213693950
  let w16 : ℕ := 41545982319645128315389038509163586
  let w17 : ℕ := 29114446098524106863973748427329772
  let w18 : ℕ := 160230374020999088810500023368121
  let w19 : ℕ := 85119631277805872535081278242694
  let w20 : ℕ := 848321074681148779153042527773219
  let w21 : ℕ := 67309340371765187449099866964627399
  let w22 : ℕ := 24916561594105595320153024783583668
  let w23 : ℕ := 821823456666462332027202575
  let w24 : ℕ := 348828760961933029748341666193453018
  let w25 : ℕ := 382274977296080476657962898578
  let w26 : ℕ := 591222287276249612795357181520
  let w27 : ℕ := 329720751799303183877413304463203
  let w28 : ℕ := 3555478226153805113664717547
  let w29 : ℕ := 13007238538975500017103124897022611
  let w30 : ℕ := 2914249705998702209252555195750167
  let w31 : ℕ := 223206306590987169047935829900352
  let w32 : ℕ := 5623053554807720947834446765795
  let w33 : ℕ := 1288466360877290087771198528926
  let w34 : ℕ := 88475856005933045626097203770339
  let w35 : ℕ := 42610484144314207646651603436
  let w36 : ℕ := 98285012842646122708115785314532287
  let w37 : ℕ := 12711264515657513805696415685655863
  let w38 : ℕ := 959414810999693984846422540598258
  let w39 : ℕ := 13080873623176836645726238587347
  let w40 : ℕ := 1066980966656705038582436931994
  let w41 : ℕ := 85022158329881928634125269
  let w42 : ℕ := 723234099228138651062111679745141
  let w43 : ℕ := 10602259878336703182383546144
  let w44 : ℕ := 5603704224309220607585565898832
  let w45 : ℕ := 77818189388356055491931678190130
  let w46 : ℕ := 14945678315131944433075494538803
  let w47 : ℕ := 357820466004004990090217331
  let w48 : ℕ := 218281606644995542721221453853
  let w49 : ℕ := 13936368271127826933338180015514
  let w50 : ℕ := 4205196113680119915018933723413618
  let w51 : ℕ := 103510982731793789068903348016685
  let w52 : ℕ := 7522951179208281296357979079205
  let w53 : ℕ := 640909183739035407750190133324
  let w54 : ℕ := 180326616841162842876596842309248
  let w55 : ℕ := 1431610516638921223530344342391702
  let w56 : ℕ := 127993764699663961705717046689591
  let w57 : ℕ := 3081249106236963897473884154530144
  let w58 : ℕ := 360720378858813772207605095193
  let w59 : ℕ := 35064923287533987625361240204
  let w60 : ℕ := 40291996168206483258136608481611
  let w61 : ℕ := 2977046481434607123789387827262587
  let w62 : ℕ := 1436324260064471480261292898247
  let w63 : ℕ := 158903897116157372725940599379280
  let w64 : ℕ := 130537131517868541362188767099321
  let w65 : ℕ := 4316085855885470836224714549397432
  let w66 : ℕ := 4205897793994740358729570210265842
  let w67 : ℕ := 2242626828509048703424805092791
  let w68 : ℕ := 14015684166445696293232969605428
  let w69 : ℕ := 63529056139676784726131726180577
  let w70 : ℕ := 500446155381565425310643609504953
  let w71 : ℕ := 155992900383281289514938988593669
  let w72 : ℕ := 22348343276449274592743032679678
  let w73 : ℕ := 1724746070799961007787921488957
  let w74 : ℕ := 158919147583637561253184026948895
  let w75 : ℕ := 166546465370233916091133979686850
  let w76 : ℕ := 27383604950785696975284642291213795
  let w77 : ℕ := 2097957218203409825479969465722352
  let w78 : ℕ := 550841819908286957385323012061858268
  let w79 : ℕ := 14044192008660984195724958680130
  let w80 : ℕ := 16434791930496907194560473674560165
  let w81 : ℕ := 98092153437839261628291498815589
  let w82 : ℕ := 752430625108999526677981802134
  let w83 : ℕ := 24452598945166604158046465035338331
  let w84 : ℕ := 90314477185584263334060256620611389
  let w85 : ℕ := 93287928914626145896770065670037
  let w86 : ℕ := 155108176543920708613245824981582
  let w87 : ℕ := 22783466107917571901420254635787
  let w88 : ℕ := 519194519646310246883889279893
  let w89 : ℕ := 467225407670745496510559261176841
  let w90 : ℕ := 58787541633633479203563681830412
  let w91 : ℕ := 27537301050974198766120502727190
  let w92 : ℕ := 76245208810427618970059289139988397
  let w93 : ℕ := 528944561937284538199136712819
  let w94 : ℕ := 152007861630807002758607498057598
  let w95 : ℕ := 14776575413984343898359624266963468
  let w96 : ℕ := 3989405977044057651408611225920973
  let w97 : ℕ := 51384140761145534822453263117852
  let w98 : ℕ := 11016474316361703011262269369887441
  let w99 : ℕ := 72792871916514286905723680046
  let w100 : ℕ := 25421325729271522378789507719748
  let w101 : ℕ := 206179262406416485389344108679
  let w102 : ℕ := 13040835582659544465848250477489
  let w103 : ℕ := 76954429314426347925854106116401
  let w104 : ℕ := 378716822354396774522572388890734
  let w105 : ℕ := 7480401386228640423057295533017
  let w106 : ℕ := 1302264507419382907661388353377695
  let w107 : ℕ := 199170888124567251146184320424660
  let w108 : ℕ := 1773106833143113333442799256173
  let w109 : ℕ := 72883816345741743914030467020725
  let w110 : ℕ := 323283935927882440785645000483829
  let w111 : ℕ := 108676638284914726403922975611248
  let w112 : ℕ := 1468641814697529104863406287678
  let w113 : ℕ := 28494115314529072743842850992068
  let w114 : ℕ := 84951489741616869015483943369339
  let w115 : ℕ := 8043254456172917031312693404451
  let w116 : ℕ := 205229502362605688292733988598164
  let w117 : ℕ := 191330027338018039518121690309174
  let w118 : ℕ := 40874594308952446072844584641224
  let w119 : ℕ := 7092750975052388369798860532757
  let w120 : ℕ := 107676439082825908889675802898482
  let w121 : ℕ := 45856062975635728408801048077819
  let w122 : ℕ := 7518745624427579336562914401612
  let w123 : ℕ := 482910109098123909068798895666241
  let w124 : ℕ := 35869948719647748281252322160009
  let w125 : ℕ := 46044107198473911706881069598168
  let w126 : ℕ := 4668893398130611075088506320100
  let w127 : ℕ := 3655401003750562333989475191352
  let w128 : ℕ := 387742869652094083468028194494254
  let w129 : ℕ := 119261281491768102579853591114
  let w130 : ℕ := 9727301757963973042677093302978
  let w131 : ℕ := 14162540404493560494968546020311
  let w132 : ℕ := 162639434832601793234649881779
  let w133 : ℕ := 8401774903859313874083861870757
  let w134 : ℕ := 493089601792398177753847591382104
  let w135 : ℕ := 906277347767092880029638145362789
  let w136 : ℕ := 1657335001045145639862949979573637
  let w137 : ℕ := 2167659035752228533065199449819044
  let w138 : ℕ := 138774701044285193103145413257145
  let w139 : ℕ := 10237807958222839361232818927230
  let w140 : ℕ := 296522470318713657962275827619209
  let w141 : ℕ := 1641831810498877769689312950814064
  let w142 : ℕ := 62377661026466961675322867855118
  let w143 : ℕ := 6642432995346600144221751703311
  let w144 : ℕ := 21910592707315136929252701097067
  let w145 : ℕ := 47888607679650475753341695734635
  let w146 : ℕ := 161206323007763916651289578810323
  let w147 : ℕ := 320451694485330930970722844915791
  let w148 : ℕ := 41798595617361314760272031375969563
  let w149 : ℕ := 7507602628563512556280419747518
  let w150 : ℕ := 14188777938952922483618246948056634
  let w151 : ℕ := 83744528525235705433690697300205
  let w152 : ℕ := 11579941362949021233716445438456661
  let w153 : ℕ := 3075442784770558664769077748038938
  let w154 : ℕ := 58668970223925813257713800
  let w155 : ℕ := 4884657918722695004749612170387193
  let w156 : ℕ := 253149743951348141312470229320893
  let w157 : ℕ := 60494770844936877089873855
  let w158 : ℕ := 7213804390853245923626266295642836
  let w159 : ℕ := 1761359712416798038559236656772079
  let w160 : ℕ := 49613444426882674958364699208451
  let w161 : ℕ := 1973881296408342173315054238212
  let w162 : ℕ := 41470034357557548408186534328409995
  let w163 : ℕ := 897527693239413249343567052806715
  let w164 : ℕ := 71900671548813633112487299974406
  let w165 : ℕ := 69300662834384820568756083837531
  let w166 : ℕ := 94384828779167155224316935169343
  let w167 : ℕ := 23861658691888028703128299483648
  let w168 : ℕ := 3242900053091192477600859679236152
  let w169 : ℕ := 13245410864545420001839374447581
  let w170 : ℕ := 1367820847268591804963379281170560
  let w171 : ℕ := 2377576862462582235816244291960106
  let w172 : ℕ := 17710126310031147260506641377733331
  let w173 : ℕ := 658171756181319880628138073199084
  let w174 : ℕ := 67173829417786799483501556089801
  let w175 : ℕ := 10521702088564818296192778978691610
  let w176 : ℕ := 325188110400479410658823974984895
  let w177 : ℕ := 1169437595847605977271163801682828
  let w178 : ℕ := 26770395610004941998997384337168
  let w179 : ℕ := 13255160847458788685986909837985
  let w180 : ℕ := 31310486466777554606493798990777348
  let w181 : ℕ := 77056712857257998351760180976438
  let w182 : ℕ := 657593671701983248103980952239893
  let w183 : ℕ := 50285557399281581714699956765445281
  let w184 : ℕ := 18553097809330923257367352239887041
  let w185 : ℕ := 39455537192242134292641637260268
  let w186 : ℕ := 54583861014707441645276925178423
  let w187 : ℕ := 11662692083522585031475977908344526
  let w188 : ℕ := 68475853750482522904201704827571
  let w189 : ℕ := 1519653658780217242053122193078443
  let w190 : ℕ := 47092247868482854027138968969786
  let w191 : ℕ := 114785753726071331915457786281588198
  let w192 : ℕ := 628324337696179620218770647386468987
  let w193 : ℕ := 908466804527066790070936739707355
  let w194 : ℕ := 49287225339476844516541294150
  let w195 : ℕ := 54549170330488974963463395782
  let w196 : ℕ := 259269184538601661053935444396
  let w197 : ℕ := 12590517233111315336496959644405
  let w198 : ℕ := 5683687438131592842214374602167500
  let w199 : ℕ := 8138487423817334069894038899148996
  let w200 : ℕ := 80094707995984103439655080012185057
  let w201 : ℕ := 253065306890819279818520244177742
  let w202 : ℕ := 1138369365877692527479692721282028
  let w203 : ℕ := 730258848481341800026469581979626
  let w204 : ℕ := 7968582233275020583013647363060843
  let w205 : ℕ := 20062474405588237761271162898299
  let w206 : ℕ := 178263875684510432881925356082
  let w207 : ℕ := 189957184525064272886430622731159
  let w208 : ℕ := 1361916655516092972786171573569539
  let w209 : ℕ := 2664748336794118595269770836596818
  let w210 : ℕ := 26011494184447214757940269640098473
  let w211 : ℕ := 2779088130594039459831729355939
  let w212 : ℕ := 6676265616953533221661394343630
  let w213 : ℕ := 10140871602594751201575245580778
  let w214 : ℕ := 7948572591325456686172191575238977
  let w215 : ℕ := 5391124176887125326183472606216325
  let w216 : ℕ := 10782115283418164802616771121197
  let w217 : ℕ := 11324720386438474210668509060195778
  let w218 : ℕ := 417140622567507341420841075286823402
  let w219 : ℕ := 3363587421932541537597669262372112
  let w220 : ℕ := 822982118673767605825958727869284
  let w221 : ℕ := 64680168584097788151183160507844177
  let w222 : ℕ := 5433867490453726112234015049411445
  let w223 : ℕ := 1886584854539922012664971668889520
  let w224 : ℕ := 707620607780358951434861130175809
  let w225 : ℕ := 8646264023806750265864788277054788
  let w226 : ℕ := 8685691603681103213592277880464
  (branch 2021746 (branch 1064854 (branch 699913 (branch 400729 (branch 223882 (branch 173650 (branch 100579 (offerAt 20608 ⟨4194271,121031167,2147483646,w32,[(1087,w32),(15583,w32),(16381,w3),(131071,w9),(1048573,w32),(4138951,w32)]⟩) (offerAt 100579 ⟨16777183,528197518,2147483646,w33,[(487,w33),(262111,w33),(341623,w130),(524287,w33),(1685503,w33),(4194271,w12)]⟩)) (branch 175306 (offerAt 173650 ⟨4194271,48053860,2147483646,w131,[(17,78159074876196701210354922156351),(16381,74583540892907878529612111776873),(40063,w34),(50263,w131),(131071,w131),(524287,w4)]⟩) (branch 203665 (offerAt 175306 ⟨2147477503,15971767219,2147483646,w35,[(16381,w35),(50263,w35),(1048573,w35),(348708343,w132),(536866807,w35)]⟩) (offerAt 203665 ⟨7307190,394588366,2147483646,w73,[(103,w133),(1087,w73),(5023,3211508615714553250995762724563),(16381,w3),(131071,w9),(1048573,w73),(1994623,w73)]⟩)))) (branch 269491 (branch 253138 (offerAt 223882 ⟨499711,4282459,524286,w74,[(61,w74),(103,w74),(16381,w74),(21283,w75)]⟩) (offerAt 253138 ⟨1951,24853,8190,w76,[(61,w76),(541,w36),(631,w76),(823,w76)]⟩)) (branch 283567 (offerAt 269491 ⟨131071,1380205,524286,w134,[(17,w135),(61,w136),(103,w10),(16381,w134),(40063,w134)]⟩) (branch 351394 (offerAt 283567 ⟨16381,313963,131070,w137,[(17,w13),(61,w37),(127,w13),(631,w137),(8191,w5),(13183,w137)]⟩) (offerAt 351394 ⟨131071,709354,524286,w38,[(103,w10),(487,w38),(1087,w189),(5023,w38),(16381,w38),(131071,w38)]⟩))))) (branch 467935 (branch 426397 (branch 422947 (offerAt 400729 ⟨524287,14451736,2147483646,w190,[(17,w2),(16381,76371307884552289869983516966612),(40063,89323672724621421436881317133319),(50263,w190),(131071,w0)]⟩) (offerAt 422947 ⟨26161,324394,131070,w77,[(17,w77),(61,w37),(631,w77),(16381,w77),(26161,13007487129269054984725862180109205)]⟩)) (branch 434815 (offerAt 426397 ⟨1685503,52027468,2147483646,w39,[(487,w39),(823,w39),(131071,w0),(262111,w39),(341623,w39),(524287,w4)]⟩) (branch 436126 (offerAt 434815 ⟨20707327,637841494,2147483646,w40,[(823,w40),(10111,w40),(131071,w9),(499423,5988436648620795338188618601851),(524287,w40),(2210743,w40)]⟩) (offerAt 436126 ⟨524287,4904098,2147483646,w138,[(17,w2),(313,w138),(8191,w14),(13183,w138),(31231,w18)]⟩)))) (branch 527482 (branch 501883 (offerAt 467935 ⟨541,5929,8190,w191,[(61,w24),(79,w192),(103,w78),(271,w191)]⟩) (branch 508990 (offerAt 501883 ⟨2724283,66475630,2147483646,w139,[(16381,w3),(50263,w139),(131071,w0),(524287,w4),(2724283,w139)]⟩) (offerAt 508990 ⟨441843891487,8004557249668,w15,w41,[(823,w41),(10111,128726365656262661372253547),(131071,456354035356640553965836403),(2210743,w41),(16777183,w41),(63926143,w41)]⟩))) (branch 658306 (offerAt 527482 ⟨34543,941002,131070,w42,[(17,w42),(127,w42),(823,w42),(10111,w42),(15607,w193)]⟩) (branch 665344 (offerAt 658306 ⟨2147483647,97155595273,w15,7004894900077968944613675548,[(17,14362833294782744462172104544),(40063,w194),(50263,w194),(1048573,12427982618031505454723963832),(33548287,7004894900077968944613675548),(67108351,8939745576829207952061816260)]⟩) (offerAt 665344 ⟨63926143,1780301548,2147483646,w25,[(823,w25),(131071,w9),(499423,w25),(524287,w25),(2210743,w25),(20707327,w25)]⟩)))))) (branch 926992 (branch 832048 (branch 738070 (branch 710539 (offerAt 699913 ⟨2147483647,64190535004,w15,w43,[(823,w195),(10111,w43),(499423,w43),(2210743,w195),(16777183,w43),(67108351,w43)]⟩) (offerAt 710539 ⟨1114111,48458803,2147483646,w79,[(313,w6),(13183,w6),(31231,w79),(262111,w79),(1048573,w79),(1114111,190893459616931975925385233364590)]⟩)) (branch 758494 (offerAt 738070 ⟨4194271,121449082,2147483646,w44,[(487,w44),(42703,w45),(131071,w9),(524221,w44),(1048573,w44),(1685503,w44)]⟩) (branch 818524 (offerAt 758494 ⟨131071,2295154,524286,w140,[(823,w140),(10111,w140),(15607,w193),(34543,w141)]⟩) (offerAt 818524 ⟨524287,10910392,2147483646,w142,[(487,w142),(823,w1),(42703,w45),(131071,w0),(524221,w142)]⟩)))) (branch 841294 (branch 839017 (offerAt 832048 ⟨1685503,45535888,2147483646,w46,[(487,w46),(823,w46),(131071,w0),(341623,w46),(524221,w46)]⟩) (offerAt 839017 ⟨34543,802249,131070,w20,[(17,w20),(127,w20),(631,w20),(13183,w20),(16381,w20),(31231,w20)]⟩)) (branch 850126 (offerAt 841294 ⟨1951,41410,8190,w80,[(61,w80),(79,w21),(103,w7),(127,w80),(1087,w80)]⟩) (branch 857716 (offerAt 850126 ⟨35221715421,1901972632930,w15,w47,[(17,1278419363645359031497420442),(40063,w47),(50263,747121139793827105246995295),(1048573,664379137371805461536890960),(33548287,w47),(67108351,w47),(2147483647,w47)]⟩) (offerAt 857716 ⟨524287,6938014,2147483646,w81,[(823,w1),(10111,w81),(34543,w81),(131071,w0),(499423,w81)]⟩))))) (branch 995302 (branch 945691 (branch 930580 (offerAt 926992 ⟨142605247,3117829048,2147483646,w48,[(17,w196),(40063,w48),(50263,w196),(131071,w48),(1048573,w48),(33548287,w48)]⟩) (offerAt 930580 ⟨33554167,904488349,2147483646,w82,[(103,w133),(16381,w82),(2724223,w82),(4194271,w82),(7995391,2659988487827961701432428035957)]⟩)) (branch 980329 (offerAt 945691 ⟨33548287,1151114815,2147483646,w26,[(16381,w26),(40063,w26),(50263,w26),(131071,w9),(1114111,w26),(16777183,w26)]⟩) (branch 993094 (offerAt 980329 ⟨4194271,102457147,2147483646,w143,[(61,w19),(103,15624202659689979411787714628026),(16381,w3),(131071,w143),(2724223,w143)]⟩) (offerAt 993094 ⟨2210743,48833722,2147483646,w49,[(10111,w144),(15607,w49),(131071,w0),(276343,w49),(1048573,w49),(1685503,w49)]⟩)))) (branch 1014829 (branch 996199 (offerAt 995302 ⟨524287,14211412,2147483646,w145,[(61,w19),(103,w145),(16381,w145),(170263,333094927841762019202526623079131)]⟩) (branch 999097 (offerAt 996199 ⟨1951,27832,8190,w83,[(61,w83),(157,w84),(823,w83),(1087,w83)]⟩) (offerAt 999097 ⟨524287,7295314,2147483646,w85,[(487,w85),(823,w1),(42703,w85),(131071,w0),(262111,w85)]⟩))) (branch 1034701 (offerAt 1014829 ⟨15583,161839,131070,w50,[(157,w50),(487,w50),(1087,w50),(8191,w16),(13183,w50)]⟩) (branch 1036150 (offerAt 1034701 ⟨524287,4221700,2147483646,w146,[(8191,w14),(13183,w146),(40063,w146),(265471,w147),(524287,w8)]⟩) (offerAt 1036150 ⟨524287,4387678,2147483646,w86,[(487,w86),(823,w1),(8191,w14),(42703,w86),(131071,w86)]⟩))))))) (branch 1635760 (branch 1257916 (branch 1136614 (branch 1093834 (branch 1073755 (offerAt 1064854 ⟨1048573,29870992,2147483646,w87,[(5023,w87),(15583,w11),(16381,w87),(524287,w4),(895681,w87)]⟩) (offerAt 1073755 ⟨27308515,1310808778,2147483646,w88,[(313,2840868510307288255522182688103),(13183,595261715213605047594693168227),(31231,w88),(524221,w88),(524287,1036802471624283516515668179043),(1114111,w88)]⟩)) (branch 1110187 (offerAt 1093834 ⟨2724223,54053755,2147483646,w197,[(61,w19),(103,17629954244501338700779933574146),(16381,w3),(21283,w197),(131071,w0)]⟩) (branch 1131853 (offerAt 1110187 ⟨131071,2064064,524286,w27,[(631,w27),(13183,w27),(16381,w27),(31231,w27),(34543,w141),(131071,w27)]⟩) (offerAt 1131853 ⟨131071,1456609,524286,w89,[(17,w135),(61,w136),(313,w89),(8191,w5),(13183,w89),(131071,w89)]⟩)))) (branch 1147033 (branch 1139788 (offerAt 1136614 ⟨8191,119740,131070,w198,[(17,w13),(61,14272920115715174143456791079656089),(103,w7),(127,15010646708877021170698249959178737),(631,w198)]⟩) (offerAt 1139788 ⟨3638882977,191412994414,w15,w28,[(823,5844553963813655397303501968),(10111,w28),(499423,w28),(2210743,5844553963813655397303501968),(16777183,w28),(67108351,w28),(2147483647,w28)]⟩)) (branch 1166215 (offerAt 1147033 ⟨524287,6574807,2147483646,w51,[(1087,w51),(5023,w51),(15583,w11),(16381,w51),(210943,w51)]⟩) (branch 1182016 (offerAt 1166215 ⟨1087,16282,8190,w148,[(17,w148),(61,w24),(157,w84),(823,w148)]⟩) (offerAt 1182016 ⟨2158334,90650074,2147483646,w149,[(313,w6),(13183,w6),(524221,w149),(524287,w4),(2123707,w149)]⟩))))) (branch 1485823 (branch 1380943 (branch 1346650 (offerAt 1257916 ⟨2210743,90465127,2147483646,w52,[(10111,w144),(15607,w52),(131071,w0),(1048573,w52),(1685503,w52),(2210743,w52)]⟩) (offerAt 1346650 ⟨524287,11576683,2147483646,w90,[(823,w1),(10111,w90),(34543,w90),(131071,w0),(499423,w90),(524287,w8)]⟩)) (branch 1391983 (offerAt 1380943 ⟨1048573,24714286,2147483646,w91,[(487,w91),(823,w1),(42703,w45),(131071,w0),(524221,w91),(524287,w91)]⟩) (branch 1392121 (offerAt 1391983 ⟨631,8926,8190,w92,[(79,w92),(103,w78),(271,w92),(487,w92)]⟩) (offerAt 1392121 ⟨8191,83623,131070,w199,[(79,w21),(103,w7),(127,w29),(1087,w199),(1951,w22)]⟩)))) (branch 1611334 (branch 1494655 (offerAt 1485823 ⟨26805136,1286646622,2147483646,w93,[(313,2835993489161801109864558971640),(8191,w93),(13183,600136736359092193252316884690),(31231,w93),(131071,w9),(1114111,w93)]⟩) (branch 1499968 (offerAt 1494655 ⟨631,8497,8190,w200,[(61,w24),(79,w200),(103,w78),(541,w36)]⟩) (offerAt 1499968 ⟨524221,4477168,524286,w94,[(13183,w94),(40063,w94),(262111,w94),(265471,w147)]⟩))) (branch 1619614 (offerAt 1611334 ⟨4327,47965,8190,w150,[(79,w21),(487,w17),(823,w150),(4327,w150)]⟩) (branch 1621960 (offerAt 1619614 ⟨54686143,1061873899,2147483646,w53,[(17,2386184057595990701493385155652),(16381,w53),(40063,w53),(50263,w53),(131071,w9),(1048573,w53)]⟩) (offerAt 1621960 ⟨5023,46057,8190,w95,[(157,w95),(823,w95),(1087,w95),(1951,w22)]⟩)))))) (branch 1838896 (branch 1715800 (branch 1653217 (branch 1645213 (offerAt 1635760 ⟨524287,8126677,2147483646,w151,[(5023,w151),(15583,w11),(16381,w151),(447841,434187798404821428924136889593548)]⟩) (offerAt 1645213 ⟨223921,3774067,524286,w54,[(103,w54),(1087,w54),(5023,w54),(15583,w11),(16381,w54)]⟩)) (branch 1674676 (offerAt 1653217 ⟨8191,58771,131070,w152,[(103,w7),(487,w17),(541,w152),(631,w152)]⟩) (branch 1680058 (offerAt 1674676 ⟨262111,2689285,524286,w201,[(487,w201),(823,w1),(42703,w202),(262111,w203)]⟩) (offerAt 1680058 ⟨15607,170593,131070,w96,[(103,w29),(127,w29),(1087,w96),(1951,w96),(8191,w16),(10111,w96)]⟩)))) (branch 1768654 (branch 1727806 (offerAt 1715800 ⟨15583,221290,131070,w153,[(17,w204),(157,w204),(487,w153),(823,w153)]⟩) (branch 1738639 (offerAt 1727806 ⟨420889725511,11600079756715,w15,w154,[(10111,115549771603284603684047812),(131071,469530629409618611654042137),(2210743,w154),(16777183,w154),(420889725511,202120856305000373675139240)]⟩) (offerAt 1738639 ⟨1048573,33922273,2147483646,w205,[(103,w97),(1087,w205),(5023,w97),(15583,w11),(16381,w3),(131071,w0),(524287,w4)]⟩))) (branch 1798117 (offerAt 1768654 ⟨5023,61777,8190,w98,[(823,w98),(1087,w98),(1951,w22),(5023,w98)]⟩) (branch 1814746 (offerAt 1798117 ⟨536866807,9349332097,2147483646,w99,[(16381,w99),(50263,w99),(1048573,w206),(67108351,w99),(348708343,w132)]⟩) (offerAt 1814746 ⟨8191,139327,131070,w155,[(103,w7),(487,w17),(1087,w155),(5023,w155)]⟩))))) (branch 1888576 (branch 1868290 (branch 1848211 (offerAt 1838896 ⟨1048573,26771410,2147483646,w100,[(5023,w100),(15583,w11),(16381,w100),(447841,w207),(1048573,w100)]⟩) (offerAt 1848211 ⟨255852511,3300839890,2147483646,w101,[(103,w101),(16381,w101),(2724223,w101),(33554167,422553537372592262416700314020),(255852511,1329994246513123289298135837059)]⟩)) (branch 1869049 (offerAt 1868290 ⟨16381,475384,131070,w55,[(17,w55),(631,w55),(8191,w5),(13183,w55),(15493,w55)]⟩) (branch 1888024 (offerAt 1869049 ⟨2724223,52187203,2147483646,w102,[(61,w19),(16381,w3),(21283,w102),(210943,w102),(1048573,w102)]⟩) (offerAt 1888024 ⟨524287,8843737,2147483646,w103,[(17,w2),(313,w103),(13183,w103),(31231,w18),(262111,w103)]⟩)))) (branch 1997941 (branch 1890922 (offerAt 1888576 ⟨524287,5317171,2147483646,w56,[(17,w2),(13183,w56),(40063,w56),(499711,w56),(524221,w56)]⟩) (branch 1961578 (offerAt 1890922 ⟨131071,1797028,524286,w104,[(17,w2),(103,w10),(313,w104),(16381,w104),(31231,w104)]⟩) (offerAt 1961578 ⟨2210743,90979708,2147483646,w105,[(823,w105),(10111,w144),(131071,w0),(276343,w105),(499423,w105),(524287,w4)]⟩))) (branch 2017399 (offerAt 1997941 ⟨265471,2688388,524286,w156,[(17,w2),(61,w208),(8191,w14),(13183,w156),(40063,w156)]⟩) (branch 2017606 (offerAt 2017399 ⟨441843891487,11249976226645,w15,w157,[(10111,116462671913790135600127840),(131071,468617729099113079737962110),(2210743,w157),(63926143,w157),(441843891487,513427741452403386316906485)]⟩) (offerAt 2017606 ⟨31231,522601,131070,w106,[(17,w13),(61,w208),(127,w13),(631,w106),(13183,w106),(16381,w106)]⟩)))))))) (branch 3154726 (branch 2370748 (branch 2222605 (branch 2183344 (branch 2042032 (branch 2036098 (offerAt 2021746 ⟨131071,3416989,524286,w107,[(17,w2),(16381,w107),(40063,w107),(50263,w107)]⟩) (offerAt 2036098 ⟨31231,518371,131070,1312891218532435122579675975051723,[(61,4118827548195861521782378360617382),(103,4907768653589000629925663260448374),(8191,w5),(21283,w209)]⟩)) (branch 2077153 (offerAt 2042032 ⟨33548287,383826130,2147483646,w108,[(16381,w108),(2724223,w108),(4194271,w12),(12867583,w108)]⟩) (branch 2137459 (offerAt 2077153 ⟨16381,220873,131070,w57,[(103,w29),(127,w29),(1087,w57),(8191,w57),(10111,w57),(15607,w57)]⟩) (offerAt 2137459 ⟨1087,26164,8190,w210,[(17,w210),(103,w7),(157,w84),(487,w17)]⟩)))) (branch 2200249 (branch 2183896 (offerAt 2183344 ⟨8191,94342,131070,w158,[(103,w7),(487,w17),(631,w158),(4327,w158)]⟩) (offerAt 2183896 ⟨12867583,244887784,2147483646,w211,[(61,12413278073482032452068299762996),(103,w133),(16381,w3),(2724223,w211),(4194271,w12)]⟩)) (branch 2207287 (offerAt 2200249 ⟨15607,386386,131070,w159,[(17,6955116056843002743105509254187618),(127,6179269098795626204662238622770981),(823,w159),(1951,2592665369157918384742767687505009),(10111,w159)]⟩) (branch 2211358 (offerAt 2207287 ⟨524287,13717345,2147483646,w160,[(103,w97),(1087,w160),(5023,w97),(15583,w11),(16381,w160),(131071,w0)]⟩) (offerAt 2211358 ⟨67108351,1886682244,2147483646,w58,[(16381,w58),(50263,w58),(131071,w58),(1048573,w58),(43588543,1301115476017850735840715370302)]⟩))))) (branch 2282566 (branch 2239096 (branch 2229298 (offerAt 2222605 ⟨524287,9337666,2147483646,w109,[(103,w109),(16381,w109),(21283,w75),(499711,w109),(524287,w8)]⟩) (offerAt 2229298 ⟨131071,2105161,524286,w110,[(17,w135),(61,w136),(103,w10),(16381,w110),(40063,w110),(131071,w110)]⟩)) (branch 2261866 (offerAt 2239096 ⟨524287,6262291,2147483646,w111,[(487,w111),(823,w1),(8191,w14),(42703,w111),(131071,w111),(524287,w8)]⟩) (branch 2274838 (offerAt 2261866 ⟨9577361,344785036,2147483646,w161,[(8191,w161),(2123707,w212),(4194271,w12),(8252557,w161)]⟩) (offerAt 2274838 ⟨1597881,67111069,2147483646,w213,[(61,w19),(103,16493751009057698075533406483037),(16381,w3),(170263,w213),(524287,w4)]⟩)))) (branch 2294434 (branch 2284774 (offerAt 2282566 ⟨823,16411,8190,w162,[(79,w21),(103,w162),(487,w162),(541,w36)]⟩) (branch 2290363 (offerAt 2284774 ⟨15607,233530,131070,w30,[(127,w30),(1087,w30),(1951,w30),(8191,w16),(10111,w30),(13183,w30)]⟩) (offerAt 2290363 ⟨8191,85621,131070,w214,[(103,w7),(487,w17),(541,9828075353211037895857686889430880),(631,w214),(8191,w16)]⟩))) (branch 2344390 (offerAt 2294434 ⟨11033269,463397356,2147483646,w112,[(487,w112),(341623,w130),(524221,w112),(1685503,w112),(4194271,w12)]⟩) (branch 2356810 (offerAt 2344390 ⟨50263,758266,131070,w163,[(17,1049611693267779398224991802086801),(61,1514000655544459121667596322849625),(103,w10),(313,w163),(16381,w163)]⟩) (offerAt 2356810 ⟨2147483647,19408704484,w15,w59,[(16381,w59),(50263,w59),(348708343,w132),(536866807,w59),(2147477503,w59)]⟩)))))) (branch 2786956 (branch 2612386 (branch 2542282 (branch 2541799 (offerAt 2370748 ⟨1048573,23884396,2147483646,w113,[(61,w19),(16381,w113),(21283,w75),(210943,w113),(524287,w113)]⟩) (offerAt 2541799 ⟨524287,8011216,2147483646,w114,[(17,w2),(13183,w114),(40063,w34),(499711,w114),(524221,w114),(524287,w8)]⟩)) (branch 2558773 (offerAt 2542282 ⟨1048573,16890817,2147483646,w60,[(17,w2),(313,w60),(13183,w60),(31231,w18),(262111,w60),(524287,w60)]⟩) (branch 2589547 (offerAt 2558773 ⟨4138951,84613105,2147483646,w115,[(103,15638137954914590908455321212608),(1087,w115),(5023,w115),(15583,15279617507228194065684152746302),(16381,w3),(131071,w0),(1048573,w115)]⟩) (offerAt 2589547 ⟨524287,9465346,2147483646,w164,[(823,w1),(10111,w164),(15607,w164),(131071,w0),(276343,w116)]⟩)))) (branch 2747557 (branch 2683249 (offerAt 2612386 ⟨499711,3557020,524286,w117,[(17,w2),(61,w117),(13183,w117),(40063,w117),(262111,w203)]⟩) (branch 2726650 (offerAt 2683249 ⟨524287,9820465,2147483646,w165,[(61,w19),(16381,w165),(21283,w75),(210943,w165)]⟩) (offerAt 2726650 ⟨15583,228604,131070,w61,[(487,w61),(631,w61),(4327,w61),(8191,w16),(13183,w61)]⟩))) (branch 2763013 (offerAt 2747557 ⟨13183,126238,131070,w215,[(79,10131942710365464401888020105098609),(103,17748057072453839092807672395904895),(127,w29),(1087,w215),(1951,w22),(8191,w16)]⟩) (branch 2764117 (offerAt 2763013 ⟨1048573,16650067,2147483646,w118,[(5023,w118),(15583,w11),(16381,w118),(447841,w207),(524287,w118)]⟩) (offerAt 2764117 ⟨524287,7210531,2147483646,w166,[(17,w2),(313,w166),(8191,w14),(13183,w166),(31231,w18),(524287,w8)]⟩))))) (branch 3032734 (branch 2846917 (branch 2831806 (offerAt 2786956 ⟨2724223,95952154,2147483646,w119,[(61,w19),(16381,w3),(210943,w119),(1048573,w119),(2724223,w119)]⟩) (offerAt 2831806 ⟨4455631,63119779,2147483646,w216,[(17,w167),(16381,w3),(40063,w34),(50263,w216),(524287,w4),(4194271,w12)]⟩)) (branch 2858371 (offerAt 2846917 ⟨16381,209863,131070,w168,[(17,w13),(61,w37),(103,11980291300512058318088198333049400),(127,14034185777438941716118051460995822),(631,w168),(8191,w168)]⟩) (branch 2999890 (offerAt 2858371 ⟨524287,6320461,2147483646,w120,[(487,w120),(823,w1),(8191,w14),(131071,w120),(341623,w120)]⟩) (offerAt 2999890 ⟨2123707,51381172,2147483646,w169,[(17,w167),(313,w6),(13183,w6),(31231,w169),(524221,w169),(524287,w4)]⟩)))) (branch 3107806 (branch 3066199 (offerAt 3032734 ⟨31231,497554,131070,w170,[(17,w170),(103,w10),(313,w217),(8191,w5),(31231,w170)]⟩) (branch 3086623 (offerAt 3066199 ⟨271,3703,8190,183787397742877917074466436636115697,[(17,w218),(61,872072591136937405311783964712794375),(79,w192),(103,w78)]⟩) (offerAt 3086623 ⟨26161,286243,131070,w171,[(17,w13),(61,w37),(103,4513298100892431075854020810532878),(127,w13),(631,w171),(16381,w171)]⟩))) (branch 3138787 (offerAt 3107806 ⟨524287,14841325,2147483646,w121,[(487,w121),(823,w1),(131071,w0),(262111,w121),(341623,w121)]⟩) (branch 3149275 (offerAt 3138787 ⟨1951,38428,8190,w172,[(541,w36),(631,w172),(823,w172),(1951,w22)]⟩) (offerAt 3149275 ⟨16777183,473823880,2147483646,w62,[(16381,w3),(40063,w62),(50263,w62),(131071,w9),(524287,w62),(1114111,w62)]⟩))))))) (branch 3561550 (branch 3395329 (branch 3242701 (branch 3197368 (branch 3172390 (offerAt 3154726 ⟨524221,4282870,524286,w63,[(17,w2),(13183,w63),(40063,w63),(262111,w63),(499711,w63)]⟩) (offerAt 3172390 ⟨10111,202333,131070,w219,[(17,10839497433584212669798696851371171),(79,7635892277697439733512492175263983),(127,w13),(823,w219),(1951,w22)]⟩)) (branch 3202750 (offerAt 3197368 ⟨499423,5213572,524286,w64,[(823,w1),(10111,w64),(15607,w64),(34543,w64),(131071,w64)]⟩) (branch 3237526 (offerAt 3202750 ⟨42703,1034023,131070,w173,[(17,w173),(157,w220),(487,w173),(823,w220),(8191,w5)]⟩) (offerAt 3237526 ⟨13183,157681,131070,w65,[(79,w65),(127,w65),(1087,w65),(1951,w22),(8191,w16),(13183,w65)]⟩)))) (branch 3297487 (branch 3266092 (offerAt 3242701 ⟨823,10522,8190,w221,[(17,w218),(61,w24),(103,w221),(157,w84)]⟩) (offerAt 3266092 ⟨524287,10131397,2147483646,w174,[(487,w174),(823,w1),(8191,w14),(131071,w0),(341623,w174),(524287,w8)]⟩)) (branch 3298522 (offerAt 3297487 ⟨13183,125245,131070,w222,[(103,w175),(157,w175),(487,w17),(1087,w222),(8191,w16)]⟩) (branch 3389947 (offerAt 3298522 ⟨179108839423,828115489186,w15,w23,[(487,1735319096823881647290544574),(262111,w23),(1685503,w23),(16777183,w23),(1073733343,w23),(2147483647,w23),(179108839423,w23)]⟩) (offerAt 3389947 ⟨31231,360739,131070,w223,[(17,w223),(61,4381161647707776041721778408277372),(103,4645434554077086109986263212788383),(313,w217),(8191,w5)]⟩))))) (branch 3494482 (branch 3451702 (branch 3416581 (offerAt 3395329 ⟨262111,2092834,524286,w176,[(487,w176),(823,w176),(8191,w14),(42703,w202)]⟩) (offerAt 3416581 ⟨4194271,90515728,2147483646,w122,[(313,w6),(8191,w122),(13183,w6),(131071,w122),(2123707,w122)]⟩)) (branch 3457015 (offerAt 3451702 ⟨170263,1409299,524286,w123,[(103,w10),(8191,w5),(21283,w123),(31231,w123),(131071,w123)]⟩) (branch 3492067 (offerAt 3457015 ⟨15583,161812,131070,w66,[(103,w66),(487,w66),(631,w66),(4327,w66),(8191,w16)]⟩) (offerAt 3492067 ⟨16381,581959,131070,w177,[(103,w10),(1087,w189),(5023,w177),(8191,w5),(15583,w177)]⟩)))) (branch 3531397 (branch 3501313 (offerAt 3494482 ⟨1114111,25422289,2147483646,w178,[(17,w18),(313,w6),(13183,w6),(31231,w18),(262111,w178),(1048573,w178)]⟩) (branch 3509662 (offerAt 3501313 ⟨1048573,18973117,2147483646,w124,[(823,w1),(10111,w124),(15607,w124),(131071,w0),(276343,w116),(524287,w124)]⟩) (offerAt 3509662 ⟨2123707,51343378,2147483646,w179,[(17,w167),(313,w6),(8191,w179),(13183,w6),(31231,w179),(131071,w0)]⟩))) (branch 3534847 (offerAt 3531397 ⟨1087,21736,8190,w180,[(17,w180),(61,w24),(79,w21),(103,w7),(127,w180)]⟩) (branch 3542437 (offerAt 3534847 ⟨6322242,303467668,2147483646,w67,[(1087,w67),(15583,w67),(16381,w3),(1048573,w67),(4138951,w67),(4194271,w12)]⟩) (offerAt 3542437 ⟨1685503,48557368,2147483646,w68,[(487,w68),(823,w68),(42703,w45),(131071,w0),(524221,w68),(1048573,w68)]⟩)))))) (branch 3797944 (branch 3714937 (branch 3603433 (branch 3567139 (offerAt 3561550 ⟨524287,8831998,2147483646,w181,[(5023,w181),(15583,w11),(16381,w181),(223921,94978366926876151188604727647248),(524287,w8)]⟩) (offerAt 3567139 ⟨131071,1034932,524286,w182,[(17,929644682499064397605198751803390),(61,1633967666313174122287389373133036),(313,w182),(8191,w5),(13183,w182)]⟩)) (branch 3673192 (offerAt 3603433 ⟨823,13534,8190,w183,[(61,w24),(103,w183),(541,w36),(631,w183)]⟩) (branch 3698377 (offerAt 3673192 ⟨210943,3049039,524286,w31,[(17,w2),(103,w31),(313,w31),(16381,w31),(31231,w31),(131071,w31)]⟩) (offerAt 3698377 ⟨4327,36682,8190,w184,[(79,w21),(487,w17),(541,w184),(823,w184)]⟩)))) (branch 3750058 (branch 3724804 (offerAt 3714937 ⟨524287,10712653,2147483646,w69,[(1087,w69),(5023,w69),(15583,w11),(16381,w69),(210943,w69),(524287,w8)]⟩) (branch 3743158 (offerAt 3724804 ⟨131071,1359916,524286,w70,[(631,w70),(13183,w70),(16381,w70),(31231,w70),(34543,w141)]⟩) (offerAt 3743158 ⟨131071,961765,524286,w224,[(103,w10),(8191,w5),(21283,w209),(31231,w224)]⟩))) (branch 3761788 (offerAt 3750058 ⟨524287,17248903,2147483646,w185,[(823,w1),(10111,w185),(131071,w0),(276343,w116),(499423,w185)]⟩) (branch 3769654 (offerAt 3761788 ⟨524287,14780713,2147483646,w125,[(17,w2),(313,w125),(13183,w125),(31231,w18),(524221,w125)]⟩) (offerAt 3769654 ⟨210943,4362793,524286,w71,[(17,w2),(313,w71),(16381,w71),(31231,w18),(131071,w71),(210943,w71)]⟩))))) (branch 3968374 (branch 3882055 (branch 3844381 (offerAt 3797944 ⟨4194271,145765747,2147483646,w126,[(487,w126),(131071,w9),(262111,w126),(341623,w130),(524287,w4),(1685503,w126)]⟩) (offerAt 3844381 ⟨524287,12468241,2147483646,w186,[(487,w186),(823,w1),(42703,w45),(131071,w0),(262111,w186),(524287,w8)]⟩)) (branch 3885505 (offerAt 3882055 ⟨1951,58354,8190,w187,[(17,w187),(61,15166069628363562044187739408073082),(79,w21),(127,14117497196228633269967301630761745),(823,w187)]⟩) (branch 3915589 (offerAt 3885505 ⟨524287,9938755,2147483646,w188,[(13183,w188),(40063,w34),(265471,w147),(524221,w188),(524287,w8)]⟩) (offerAt 3915589 ⟨8252557,186180595,2147483646,w127,[(313,w127),(8191,w127),(13183,w127),(2123707,w212),(4194271,w12)]⟩)))) (branch 4056763 (branch 3984175 (offerAt 3968374 ⟨8191,78712,131070,w225,[(103,w7),(157,w175),(487,w17),(1087,w225)]⟩) (branch 4002874 (offerAt 3984175 ⟨170263,1755196,524286,w128,[(103,w10),(8191,w5),(31231,w128),(131071,w128),(170263,w128)]⟩) (offerAt 4002874 ⟨1685503,30452581,2147483646,w72,[(823,w72),(10111,w72),(15607,w72),(131071,w0),(276343,w116),(1048573,w72)]⟩))) (branch 4138390 (offerAt 4056763 ⟨348708343,5706501937,2147483646,w129,[(16381,w129),(50263,w129),(1048573,w206),(43588543,w129),(67108351,845106860923600946693433633216)]⟩) (branch 4154260 (offerAt 4138390 ⟨8191,150955,131070,4508394778853810254226419892441698,[(17,7250475813342594640704777449219870),(61,w37),(103,w7),(313,14066801420927258597146866616973950)]⟩) (offerAt 4154260 ⟨4455631,78354697,2147483646,w226,[(40063,w34),(50263,w226),(524287,w4),(4194271,w12),(4455631,12728551433121983209441507709343)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    17 start (by decide +kernel)
end OMA.Closed257Single.R0002

namespace OMA.Closed257Single.R0003
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨313,[13,17,61,127,313],0,3014356769698599069737287680,1510972787008539775765729885⟩
def frontier : List State := []
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 19543423 (branch 904191 (branch 124855 (branch 16255 (branch 4317 (branch 2047 (branch 1015 (branch 625 (branch 511 3 (branch 543 7 3)) (branch 831 5 (branch 975 3 3))) (branch 1585 (branch 1023 5 (branch 1251 3 3)) (branch 1767 (branch 1765 5 5) (branch 2031 3 3)))) (branch 3531 (branch 2175 (branch 2073 23 (branch 2173 3 41)) (branch 3325 (branch 3171 3 3) (branch 3327 5 3))) (branch 3903 (branch 3535 3 (branch 3901 5 47)) (branch 4095 (branch 4063 3 17) (branch 4147 3 11))))) (branch 8137 (branch 6651 (branch 5005 (branch 4347 3 (branch 4351 3 19)) (branch 6601 (branch 5007 5 3) (branch 6603 7 3))) (branch 7071 (branch 6655 3 (branch 7063 5 7)) (branch 7807 (branch 7803 3 3) (branch 8127 37 3)))) (branch 10641 (branch 8695 (branch 8295 79 (branch 8635 3 5)) (branch 10011 (branch 8703 5 3) (branch 10015 3 5))) (branch 13303 (branch 13203 3 (branch 13207 3 47)) (branch 14127 (branch 13311 53 3) (branch 15615 3 3)))))) (branch 53215 (branch 30987 (branch 20031 (branch 17271 (branch 16275 5 (branch 16383 3 3)) (branch 17391 3 (branch 17407 3 13))) (branch 26623 (branch 26415 3 (branch 26607 3 3)) (branch 28261 (branch 28255 79 5) (branch 30985 59 5)))) (branch 34783 (branch 32511 (branch 31213 3 (branch 31215 7 3)) (branch 32763 (branch 32761 3 181) (branch 32767 3 7))) (branch 40047 (branch 34815 7 (branch 40045 3 5)) (branch 52815 (branch 50725 3 5) (branch 52831 3 23))))) (branch 79501 (branch 65023 (branch 56523 (branch 53247 5 (branch 56511 3 3)) (branch 62427 (branch 61971 3 3) (branch 62431 3 149))) (branch 65527 (branch 65077 7 (branch 65523 59 3)) (branch 69567 (branch 65535 7 3) (branch 69631 3 179)))) (branch 105631 (branch 80127 (branch 80091 107 (branch 80095 3 5)) (branch 105625 (branch 101451 3 3) (branch 105627 5 3))) (branch 106495 (branch 105663 73 (branch 106431 3 3)) (branch 123943 (branch 113047 5 11) (branch 123951 41 3))))))) (branch 405183 (branch 226303 (branch 170271 (branch 131055 (branch 130047 (branch 124863 5 (branch 124927 3 11)) (branch 130155 3 (branch 131047 3 7))) (branch 159003 (branch 132613 3 (branch 139135 13 5)) (branch 160251 (branch 160191 3 3) (branch 160255 3 5)))) (branch 212991 (branch 211255 (branch 202885 3 (branch 211251 5 3)) (branch 211327 (branch 211263 5 3) (branch 212863 17 7))) (branch 224535 (branch 215253 3 (branch 224281 3 17)) (branch 226047 (branch 226045 3 5) (branch 226095 3 3))))) (branch 265227 (branch 260095 (branch 247903 (branch 247395 7 (branch 247887 3 3)) (branch 249711 (branch 249343 157 23) (branch 249855 3 3))) (branch 262095 (branch 260311 5 (branch 260415 163 3)) (branch 262143 (branch 262141 3 11) (branch 264927 3 3)))) (branch 305365 (branch 276691 (branch 276097 3 (branch 276351 17 3)) (branch 278527 (branch 278271 271 3) (branch 304861 223 17))) (branch 320383 (branch 320365 5 (branch 320367 5 3)) (branch 320511 (branch 320503 7 79) (branch 340543 3 7)))))) (branch 530455 (branch 452607 (branch 425727 (branch 422503 (branch 405771 3 (branch 422401 3 7)) (branch 422511 19 (branch 422655 3 3))) (branch 448563 (branch 425983 3 (branch 430507 23 7)) (branch 452091 (branch 449071 3 7) (branch 452095 3 5)))) (branch 499455 (branch 495775 (branch 494791 3 (branch 495553 11 277)) (branch 498687 (branch 495807 5 3) (branch 499453 3 19))) (branch 524191 (branch 520191 3 (branch 520831 3 31)) (branch 524283 (branch 524223 19 3) (branch 529855 3 5))))) (branch 641023 (branch 635761 (branch 556543 (branch 552195 5 (branch 553383 3 3)) (branch 609723 (branch 557055 13 3) (branch 610731 3 3))) (branch 640731 (branch 636013 7 (branch 636015 7 3)) (branch 640767 (branch 640735 3 5) (branch 641007 3 3)))) (branch 845311 (branch 811543 (branch 680461 137 (branch 681087 251 3)) (branch 845007 (branch 844803 173 3) (branch 845023 3 83))) (branch 861015 (branch 851455 887 (branch 851967 5 3)) (branch 898143 (branch 897127 3 7) (branch 904183 3 7)))))))) (branch 3989503 (branch 1983231 (branch 1113087 (branch 999423 (branch 997375 (branch 991107 (branch 905215 3 (branch 989583 5 3)) (branch 991551 3 (branch 991615 3 5))) (branch 998907 (branch 998845 5 (branch 998847 5 3)) (branch 999301 (branch 998911 3 967) (branch 999421 181 53)))) (branch 1048567 (branch 1041663 (branch 1033525 3 (branch 1040383 5 17)) (branch 1048441 (branch 1048383 3 3) (branch 1048443 17 3))) (branch 1060911 (branch 1048575 13 (branch 1059711 3 3)) (branch 1105405 (branch 1104391 3 23) (branch 1105407 5 3))))) (branch 1620735 (branch 1282015 (branch 1272027 (branch 1219447 3 (branch 1271523 31 3)) (branch 1281471 (branch 1272031 3 19) (branch 1281535 3 5))) (branch 1360923 (branch 1282047 5 (branch 1351533 3 3)) (branch 1608073 (branch 1362175 3 5) (branch 1620727 53 277)))) (branch 1794255 (branch 1690047 (branch 1623087 3 (branch 1690015 3 5)) (branch 1702911 (branch 1690623 3 3) (branch 1703935 3 5))) (branch 1808383 (branch 1796287 3 (branch 1808367 89 3)) (branch 1979167 (branch 1810431 271 3) (branch 1982215 37 5)))))) (branch 2228223 (branch 2096883 (branch 1998843 (branch 1997695 (branch 1994751 3 (branch 1997691 3 3)) (branch 1997815 5 (branch 1997823 5 3))) (branch 2080513 (branch 1998847 3 (branch 2067051 991 3)) (branch 2083327 (branch 2080767 71 3) (branch 2096767 101 233)))) (branch 2119423 (branch 2097135 (branch 2096887 3 (branch 2096895 13 3)) (branch 2097147 (branch 2097145 3 5) (branch 2097151 3 7))) (branch 2210811 (branch 2121823 173 (branch 2208783 11 3)) (branch 2213533 (branch 2210815 3 5) (branch 2226175 7 5))))) (branch 3246175 (branch 2563071 (branch 2442927 (branch 2438895 3 (branch 2442925 3 5)) (branch 2544055 (branch 2543047 3 13) (branch 2544063 5 3))) (branch 2724351 (branch 2564031 3 (branch 2564095 3 5)) (branch 3241465 (branch 3241455 3 3) (branch 3241467 5 3)))) (branch 3615361 (branch 3380095 (branch 3379213 5 (branch 3379215 251 3)) (branch 3407871 (branch 3381247 5 1069) (branch 3588511 3 19))) (branch 3620863 (branch 3616735 1021 (branch 3616767 5 3)) (branch 3963205 (branch 3958335 709 3) (branch 3966463 5 41))))))) (branch 8324977 (branch 4885855 (branch 4193791 (branch 4161535 (branch 3995631 (branch 3995383 7 (branch 3995391 7 3)) (branch 3997687 3 (branch 3997695 317 3))) (branch 4193767 (branch 4166655 5 (branch 4193535 3 3)) (branch 4193785 (branch 4193775 41 3) (branch 4193787 5 3)))) (branch 4420297 (branch 4194303 (branch 4194291 7 (branch 4194295 3 5)) (branch 4243647 (branch 4238847 3 3) (branch 4417567 3 7))) (branch 4452351 (branch 4421623 7 (branch 4427067 19 3)) (branch 4456447 (branch 4456443 3 3) (branch 4885851 59 3))))) (branch 6811647 (branch 6482911 (branch 5088127 (branch 5086095 5 (branch 5088111 3 3)) (branch 5128191 (branch 5126143 11 11) (branch 5441521 3 43))) (branch 6492351 (branch 6482931 73 (branch 6482935 3 5)) (branch 6760191 (branch 6758427 3 3) (branch 6811645 3 5)))) (branch 7932927 (branch 7177023 (branch 6815743 3 (branch 6888123 11 3)) (branch 7233471 (branch 7230723 3 3) (branch 7233535 3 5))) (branch 7990783 (branch 7979007 3 (branch 7990767 3 3)) (branch 7995375 (branch 7991263 59 7) (branch 8323071 3 3)))))) (branch 13623291 (branch 8843247 (branch 8388541 (branch 8387551 (branch 8387071 127 (branch 8387535 7 3)) (branch 8387575 (branch 8387571 137 3) (branch 8387583 5 3))) (branch 8388591 (branch 8388543 7 (branch 8388583 3 7)) (branch 8487295 (branch 8388607 3 47) (branch 8835135 5 3)))) (branch 10256383 (branch 9771711 (branch 8904703 3 (branch 8912895 23 3)) (branch 10176255 (branch 10176223 3 137) (branch 10252287 3 3))) (branch 12965871 (branch 10883043 59 (branch 12965823 3 3)) (branch 13516861 (branch 13516855 3 5) (branch 13516863 2113 3))))) (branch 16775071 (branch 15982527 (branch 14461447 (branch 13623295 3 (branch 13776247 5 29)) (branch 15865855 (branch 14466943 7 61) (branch 15981535 5 5))) (branch 15990783 (branch 15990661 3 (branch 15990751 223 7)) (branch 16649955 (branch 16646143 3 113) (branch 16774143 3 3)))) (branch 16777215 (branch 16775151 (branch 16775103 1447 (branch 16775143 3 7)) (branch 16777087 (branch 16777083 3 3) (branch 16777167 71 3))) (branch 17809407 (branch 16974591 3 (branch 17686495 3 5)) (branch 19543405 (branch 17825775 3 3) (branch 19543407 5 3))))))))) (branch 865078783 (branch 134216701 (branch 55104975 (branch 33554175 (branch 27246591 (branch 20512767 (branch 20352447 (branch 20344381 31 (branch 20344383 151 3)) (branch 20352511 3 (branch 20504575 283 5))) (branch 25931727 (branch 21766087 3 (branch 25931647 7 7)) (branch 27033723 (branch 27033711 3 3) (branch 27246583 3 7)))) (branch 31981503 (branch 28922895 (branch 27552487 3 (branch 27552495 193 3)) (branch 31963071 (branch 31731711 3 3) (branch 31977541 3 79))) (branch 33292287 (branch 31981561 3 (branch 31981563 467 3)) (branch 33550207 (branch 33550143 3 3) (branch 33550287 761 3))))) (branch 40688767 (branch 35340543 (branch 33554367 (branch 33554335 3 (branch 33554365 5 5)) (branch 33683953 (branch 33554431 3 31) (branch 35340541 17 73))) (branch 35651551 (branch 35372991 3 (branch 35618815 3 5)) (branch 39086815 (branch 39086811 13 3) (branch 40688763 5 3)))) (branch 51863295 (branch 41009151 (branch 40704895 7 (branch 40705023 5 3)) (branch 43532175 (branch 41025535 3 5) (branch 51458113 3 7))) (branch 51863487 (branch 51863455 3 (branch 51863485 5 5)) (branch 54067447 (branch 54067423 3 59) (branch 54493167 7 3)))))) (branch 81409791 (branch 67108731 (branch 66584575 (branch 63963133 (branch 63963123 3 (branch 63963127 3 619)) (branch 63963135 13 (branch 66576193 3 61))) (branch 67100575 (branch 67100287 5 (branch 67100415 29 3)) (branch 67108335 (branch 67108333 5 17) (branch 67108671 3 3)))) (branch 71237631 (branch 67367907 (branch 67108735 3 (branch 67108863 5 3)) (branch 70681087 (branch 70681083 3 3) (branch 70745983 17 7))) (branch 78173623 (branch 71303095 3 (branch 71303103 5 3)) (branch 81377527 (branch 78173631 11 3) (branch 81377535 7 3))))) (branch 110209951 (branch 103726971 (branch 87064351 (branch 81410047 3 (branch 82051071 29 3)) (branch 103726591 (branch 102916227 11 3) (branch 103726911 29 3))) (branch 108134847 (branch 103726975 3 (branch 103727103 5 3)) (branch 108986335 (branch 108134895 3 3) (branch 109051695 5 3)))) (branch 132290911 (branch 127664127 (branch 115867543 23 (branch 126821965 11 5)) (branch 127926255 (branch 127926247 3 43) (branch 127926267 3 3))) (branch 134200575 (branch 133152387 101 (branch 133169151 3 3)) (branch 134216667 (branch 134200831 3 41) (branch 134216671 3 229))))))) (branch 309738817 (branch 218103805 (branch 162755055 (branch 134735815 (branch 134217463 (branch 134216703 31 (branch 134217343 3 13)) (branch 134217471 19 (branch 134217727 3 7))) (branch 142475263 (branch 141362175 5 (branch 141491967 3 3)) (branch 142606207 (branch 142606191 7 3) (branch 156347247 131 3)))) (branch 207453943 (branch 164036607 (branch 162755071 3 (branch 164036605 3539 5)) (branch 205832455 (branch 174128703 3 3) (branch 207453183 5 3))) (branch 216269695 (branch 207453951 7069 (branch 207454207 3 59)) (branch 217972671 (branch 216269791 5 29) (branch 218103391 3 11))))) (branch 268433403 (branch 266304775 (branch 231735087 (branch 218103807 5 (branch 220419903 3 3)) (branch 255852495 (branch 255328255 3 5) (branch 255852535 3 5))) (branch 268401151 (branch 266337541 5 (branch 266338303 131 7)) (branch 268433335 (branch 268401663 17 3) (branch 268433343 5 3)))) (branch 282724335 (branch 268434943 (branch 268433407 3 (branch 268434687 11 3)) (branch 269471631 (branch 268435455 7 3) (branch 282724333 3 239))) (branch 284948353 (branch 282724351 3 (branch 282983935 7 5)) (branch 285212383 (branch 284950527 10271 3) (branch 285212415 17 3)))))) (branch 536803327 (branch 432539391 (branch 328073211 (branch 325510111 (branch 312694525 19 (branch 312694527 5 3)) (branch 325510143 41 (branch 325639167 3 3))) (branch 411664911 (branch 328073215 3 (branch 348257407 5 7829)) (branch 414907887 (branch 414906367 3 3823) (branch 414908415 3 3)))) (branch 510656511 (branch 436207611 (branch 435945343 3 (branch 436206783 31 3)) (branch 463470175 (branch 436207615 3 5) (branch 510655537 5 7))) (branch 532609551 (branch 511704991 3 (branch 511705023 7 3)) (branch 532676607 (branch 532675083 3 3) (branch 536802303 3 3))))) (branch 570424767 (branch 565448667 (branch 536866815 (branch 536866671 5197 (branch 536866687 3 7)) (branch 536869887 (branch 536869375 3 5) (branch 536870911 3 233))) (branch 565967871 (branch 565448671 3 (branch 565448703 41 3)) (branch 569896707 (branch 569829313 3 73) (branch 569901055 3 5)))) (branch 656141425 (branch 625389051 (branch 570424831 3 (branch 619477635 31 3)) (branch 651020287 (branch 625389055 3 5) (branch 651278335 17 5))) (branch 696514815 (branch 656146431 5 (branch 691073293 3 13759)) (branch 829815775 (branch 829812735 3 3) (branch 829816831 5 71)))))))) (branch 8588853247 (branch 2147213311 (branch 1139656453 (branch 1065350167 (branch 1021311075 (branch 872415223 (branch 865079041 23 (branch 871890687 487 3)) (branch 872415231 547 (branch 926940351 3 3))) (branch 1023410043 (branch 1021313023 3 (branch 1023409983 19 3)) (branch 1065219103 (branch 1023410047 3 11) (branch 1065344833 13 7)))) (branch 1073733631 (branch 1073606655 (branch 1065353215 7 (branch 1073604607 5 43)) (branch 1073733613 (branch 1073733375 3 3) (branch 1073733615 29 3))) (branch 1073741823 (branch 1073738751 8941 (branch 1073739775 3 5)) (branch 1130897335 (branch 1085144113 3 13499) (branch 1130897343 5 3))))) (branch 1393029631 (branch 1238955271 (branch 1139799937 (branch 1139658627 13 (branch 1139793415 3 5)) (branch 1140849535 (branch 1139802111 23 3) (branch 1140849663 5 3))) (branch 1312127665 (branch 1250778103 30071 (branch 1302556671 41 3)) (branch 1312292847 (branch 1312292845 5 5) (branch 1312292863 3 7)))) (branch 2046819967 (branch 1743781375 (branch 1730157567 7 (branch 1730158083 3 3)) (branch 2042622151 (branch 1744830447 5 3) (branch 2042626047 19 3))) (branch 2046820087 (branch 2046820081 47 (branch 2046820083 41 3)) (branch 2130689667 (branch 2046820095 13 3) (branch 2130706431 3 3)))))) (branch 4093640175 (branch 2281699327 (branch 2170288227 (branch 2147467231 (branch 2147466751 71 (branch 2147467227 31 3)) (branch 2147467263 7 (branch 2147479551 3 3))) (branch 2279317255 (branch 2261794671 3 (branch 2261794687 3 97)) (branch 2279597701 (branch 2279586831 5 3) (branch 2279604223 9059 13)))) (branch 2786059263 (branch 2624255331 (branch 2477910543 61 (branch 2605113343 3 7)) (branch 2624585695 (branch 2624585691 3 3) (branch 2624585727 5 3))) (branch 3673205617 (branch 3460315135 3 (branch 3487562751 5 3)) (branch 4093640163 (branch 4093639935 47 3) (branch 4093640167 3 3833))))) (branch 4559195403 (branch 4294955005 (branch 4294933503 (branch 4093640191 3 (branch 4294426623 101 3)) (branch 4294934463 (branch 4294934455 3 5) (branch 4294934527 3 13))) (branch 4294967295 (branch 4294955007 5 (branch 4294967293 3 9241)) (branch 4558634511 (branch 4523589343 3 7) (branch 4559173663 3 11)))) (branch 6920630271 (branch 5249156437 (branch 4559208447 3 (branch 5248510663 3 11)) (branch 5249171391 (branch 5249171383 7 1613) (branch 5249171455 3 5))) (branch 8187280327 (branch 6975125503 3 (branch 7346411235 43 3)) (branch 8187280351 (branch 8187280335 31 3) (branch 8458172641 14303 857))))))) (branch 34359738367 (branch 17179734015 (branch 10497021327 (branch 8589910015 (branch 8589868927 (branch 8589867007 13 (branch 8589868911 43 3)) (branch 8589869055 761 (branch 8589910011 3 3))) (branch 9047178687 (branch 8589934587 5 (branch 8589934591 3 7)) (branch 9118390807 (branch 9117269023 3 23) (branch 9118416895 313 5)))) (branch 13950251007 (branch 10498342783 (branch 10498312875 3 (branch 10498342767 3 3)) (branch 11144237055 (branch 10498342911 19 3) (branch 13841260543 3 11))) (branch 16374560671 (branch 14692822471 3 (branch 16374560655 1013 3)) (branch 16916345283 (branch 16374560703 7 3) (branch 17177706495 3 3))))) (branch 20996685567 (branch 18094357375 (branch 17179820023 (branch 17179737823 3 (branch 17179737855 59 3)) (branch 17179869175 (branch 17179820031 29 3) (branch 17179869183 5 3))) (branch 18236833791 (branch 18234538047 5 (branch 18236781615 3 3)) (branch 20996625751 (branch 20994042655 3 5) (branch 20996685535 193 5)))) (branch 34355412991 (branch 27900502015 (branch 20996685823 3 (branch 27682521087 421 3)) (branch 32749121343 (branch 29385644943 5 3) (branch 33832690567 3 13))) (branch 34359475711 (branch 34359468031 131 (branch 34359475647 7 3)) (branch 34359640063 (branch 34359640047 11 3) (branch 34359738351 7 3)))))) (branch 221460168703 (branch 68719476703 (branch 65498242687 (branch 41993251503 (branch 36188714751 31 (branch 41988085311 3 3)) (branch 41993371647 (branch 41993371135 3 5) (branch 55365042175 3 5))) (branch 68718951295 (branch 67665381135 2143 (branch 68710825983 3 3)) (branch 68719280095 (branch 68718951423 5 3) (branch 68719280127 5 3)))) (branch 137437902591 (branch 89153896431 (branch 68719476735 17 (branch 83986743295 3 5)) (branch 130996485375 (branch 110730084351 3 3) (branch 137421651967 3 28627))) (branch 137438953407 (branch 137438560191 3 (branch 137438560255 3 5)) (branch 167973486591 (branch 137438953471 3 223) (branch 178307792863 3 19))))) (branch 713231171455 (branch 356615585727 (branch 274877120383 (branch 274843303935 109 (branch 274875805183 3 7)) (branch 274877906815 (branch 274877120511 1511 3) (branch 274877906943 5 3))) (branch 549754240767 (branch 442920337407 3 (branch 549751610367 3 3)) (branch 549755813631 (branch 549754241023 3 13) (branch 549755813887 3 7)))) (branch 1426462342911 (branch 1099508481535 (branch 885840674815 5 (branch 1099503220735 5 5)) (branch 1099511627263 (branch 1099508482047 5 3) (branch 1099511627775 7 3))) (branch 2199016963071 (branch 1771681349631 3 (branch 2199006441471 3 3)) (branch 2199023254527 (branch 2199016964095 3 5) (branch 2199023255551 3 13367))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%8388607
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 19257337191995502122122853920058
  let w1 : ℕ := 101412827781409042953011470934421
  let w2 : ℕ := 13521712923070810754975254200588
  let w3 : ℕ := 61068759623845392668965799554
  let w4 : ℕ := 11324720386438474210668509060195778
  let w5 : ℕ := 27043264923104703563791791050683
  let w6 : ℕ := 21242422569019207310216732955271242
  let w7 : ℕ := 2305843009213693950
  let w8 : ℕ := 24916561594105595320153024783583668
  let w9 : ℕ := 178263875684510432881925356082
  let w10 : ℕ := 46430984610079034168726249343260
  let w11 : ℕ := 83925004922429481169267640362551
  let w12 : ℕ := 5186073586058198565669432401839
  let w13 : ℕ := 334130298715150448532462820540
  let w14 : ℕ := 432692367722428817632618386793450
  let w15 : ℕ := 42055478172626962369982787371
  let w16 : ℕ := 293472412877089274182820607650
  let w17 : ℕ := 12711206516668343158477310830946
  let w18 : ℕ := 27067887467134564359740845013
  let w19 : ℕ := 152581631556098722455357407220704
  let w20 : ℕ := 2596475286622014875841085487422540
  let w21 : ℕ := 25772133707647038132752196586515144
  let w22 : ℕ := 25913555000716097123526159243
  let w23 : ℕ := 636951835894133219321297531445
  let w24 : ℕ := 176575319469196924694412199
  let w25 : ℕ := 1816818411110541846299497056088372
  let w26 : ℕ := 243213360861017384590691448196385
  let w27 : ℕ := 105670893150685184331523842510
  let w28 : ℕ := 13598793473262727833968769166
  let w29 : ℕ := 180468861938639249512174949944
  let w30 : ℕ := 32936657025406276496053103908
  let w31 : ℕ := 6957036628565199284241730872
  let w32 : ℕ := 90551930371838945410967426636
  let w33 : ℕ := 31782324555631618657748876870
  let w34 : ℕ := 91314523878023924352187645783
  let w35 : ℕ := 2813218329773508386062377667857
  let w36 : ℕ := 139810975852780253595116874170
  let w37 : ℕ := 2194543107907808786060356039
  let w38 : ℕ := 65922407492509027622701163797
  let w39 : ℕ := 19467563036351095808916198860
  let w40 : ℕ := 942628452987751538622899930063
  let w41 : ℕ := 65611085250269912101166737241163
  let w42 : ℕ := 605648443922446041390864802280632
  let w43 : ℕ := 8307134008363605856823092718
  let w44 : ℕ := 46714727445250445998783962989
  let w45 : ℕ := 103812862027887374586275188029622
  let w46 : ℕ := 95002915365895138535370831054
  let w47 : ℕ := 691476484815443338565329411582
  let w48 : ℕ := 201397346791921234470399344953120
  let w49 : ℕ := 198628344882728518338922566
  let w50 : ℕ := 2256469479525861312197864813244884
  let w51 : ℕ := 12711264515657513805696415685655863
  let w52 : ℕ := 2283945064676839549057920877760
  let w53 : ℕ := 42559818300424450090894797586353
  let w54 : ℕ := 85119631277805872535081278242694
  let w55 : ℕ := 114185040077256794385994178042621
  let w56 : ℕ := 23575873275431355074193688809489605
  let w57 : ℕ := 3508834905196209959426513109893
  let w58 : ℕ := 38756163029982226077036917577528
  let w59 : ℕ := 39789178562394806332639055205555
  let w60 : ℕ := 12413278073482032452068299762996
  let w61 : ℕ := 2109760198578330875916329539981
  let w62 : ℕ := 17484899258584305601488816762930310
  let w63 : ℕ := 298003428505192747591568428243194
  let w64 : ℕ := 604808802478615467881752432214125
  let w65 : ℕ := 41545982319645128315389038509163586
  let w66 : ℕ := 68239861187142018152257297748323
  let w67 : ℕ := 2883016866899133321860042539215
  let w68 : ℕ := 56411847527730920678444232980
  let w69 : ℕ := 724053789470667748267242597571
  let w70 : ℕ := 15283286185535075834869733098215505
  let w71 : ℕ := 213324519216619275908705544205864
  let w72 : ℕ := 35646679721130516449875464016884
  let w73 : ℕ := 1471093723516621295707644884871195
  let w74 : ℕ := 1372048227478023968595582071854895
  let w75 : ℕ := 234064004601001625369763325457495
  let w76 : ℕ := 1218377096764271248725344693382249
  let w77 : ℕ := 130859261482096757599930858824947
  let w78 : ℕ := 3035146696481371483801476487020
  let w79 : ℕ := 2221773377302775326547582283862210
  let w80 : ℕ := 13888987764850903947851377249671
  let w81 : ℕ := 1384683248213004143322364819450
  let w82 : ℕ := 2438364440307880678402381602
  let w83 : ℕ := 200363220239287453958894622757842
  let w84 : ℕ := 15621706442455564935443136931044
  let w85 : ℕ := 2659988487827961701432428035957
  let w86 : ℕ := 4587399118107887406360907535024
  let w87 : ℕ := 6338301382155062435152289454735
  let w88 : ℕ := 908466804527066790070936739707355
  let w89 : ℕ := 177289357383139373934183116328930
  let w90 : ℕ := 562727836661457700143582589809631
  let w91 : ℕ := 44765331199834671929074597197276
  let w92 : ℕ := 3245451715523643176981894032673352
  let w93 : ℕ := 18547030409382376599082934944773981
  let w94 : ℕ := 88475856005933045626097203770339
  let w95 : ℕ := 185723830738048690011287462791678
  let w96 : ℕ := 5743975143975242597214024445903
  let w97 : ℕ := 255544270229305953306026258990055
  let w98 : ℕ := 15741862221911687252775924140730
  let w99 : ℕ := 190893459616931975925385233364590
  let w100 : ℕ := 4324895882820519968942697503647
  let w101 : ℕ := 56443092598329520249220795726586
  let w102 : ℕ := 2361288670232918664884396543142
  let w103 : ℕ := 7329719102465864522289442718552
  let w104 : ℕ := 3646970100845325451190308535156
  let w105 : ℕ := 4017379032960129194924631633347
  let w106 : ℕ := 8815947949296953598284249580469921
  let w107 : ℕ := 1412622378629558521063297759662283
  let w108 : ℕ := 279941011834748620798383034387650
  let w109 : ℕ := 2207418340885987152220342043876697
  let w110 : ℕ := 1910419514444434851099136836000
  let w111 : ℕ := 10411532700047168353535306445958
  let w112 : ℕ := 713363025675607566591596381010411
  let w113 : ℕ := 5065629907708885381205196903434
  let w114 : ℕ := 8396025203073214591315240053622
  let w115 : ℕ := 18423517429395693744633167700691295
  let w116 : ℕ := 20165918277807620769078646974658
  let w117 : ℕ := 763065036380194405462094484213217
  let w118 : ℕ := 1129984725706537066309963753594
  let w119 : ℕ := 8242529110490154044656078697143
  let w120 : ℕ := 28970604969243079543617778948940
  let w121 : ℕ := 427976992586971951104427279044351
  let w122 : ℕ := 10128657188978999388718139285384219
  let w123 : ℕ := 103084640457208474927280030388586061
  let w124 : ℕ := 3659048543465560509297288716704946
  let w125 : ℕ := 18153318502870496912875672662210
  let w126 : ℕ := 31270395736285143027512032437229
  let w127 : ℕ := 4459305697182572170432757582173
  let w128 : ℕ := 6682190461721334111960602642762
  let w129 : ℕ := 404053049607934791819223030236405
  let w130 : ℕ := 142056149912254371526921664656961
  let w131 : ℕ := 68248524732785751798235155213124
  let w132 : ℕ := 12744017633755909359961356527041
  let w133 : ℕ := 31195136507882264706729629845600
  let w134 : ℕ := 25010647673436364960006953616682093
  let w135 : ℕ := 1869761633567190636301149322206
  let w136 : ℕ := 2764801314739993454811378799769
  let w137 : ℕ := 5075697395209511473689798220979069
  let w138 : ℕ := 7406710566762945401222845490956
  let w139 : ℕ := 4273024995991881503157745861029
  let w140 : ℕ := 1593895606470242134157292848090872
  let w141 : ℕ := 21345109334332948235607934157544
  let w142 : ℕ := 33452219577959335610064829070389
  let w143 : ℕ := 649116964274299081661562579689115
  let w144 : ℕ := 169479483927490954659669982643564
  let w145 : ℕ := 233315209656351514281128707262676
  let w146 : ℕ := 7519255515817461187557575002423
  let w147 : ℕ := 8691981070293965707000807362429902
  let w148 : ℕ := 62487660557984862890666747851294
  let w149 : ℕ := 5875497352538413092580994853394484
  let w150 : ℕ := 236413429080281052568067497677
  let w151 : ℕ := 4712660539580346002595000518402463
  let w152 : ℕ := 2832434991710424800278807384850675
  let w153 : ℕ := 35968007523436143089413945035201
  let w154 : ℕ := 4086862235951820609078211769185026
  let w155 : ℕ := 5691684792395676715813244780733
  let w156 : ℕ := 51669101236135088138627745669740
  let w157 : ℕ := 216372355820277175233723693021821
  let w158 : ℕ := 400971842699923288524874193758
  let w159 : ℕ := 11030157875603338063506810784409
  let w160 : ℕ := 7804999470639443631895376105137122
  let w161 : ℕ := 36417585363389489933502046648258
  let w162 : ℕ := 391125560823507902758796019613347
  let w163 : ℕ := 33295730618487129497394775678255207
  let w164 : ℕ := 40851842500475824788181837627634
  let w165 : ℕ := 1642943579953110980305259610760888
  let w166 : ℕ := 45386501413841901469292347687656
  let w167 : ℕ := 7494624495967013826500949445715
  let w168 : ℕ := 4862103144053220247737843695142
  let w169 : ℕ := 345612197077976314808130375755
  let w170 : ℕ := 170326541319070367064965321395985
  let w171 : ℕ := 2901936445325729775780976985660
  let w172 : ℕ := 96641448157806782480543505654022
  let w173 : ℕ := 419911431390291852777998464152912
  let w174 : ℕ := 20286124708599206022385489104170
  let w175 : ℕ := 33557466544372873833001497758608
  let w176 : ℕ := 57518172183128632368820054451854
  let w177 : ℕ := 125632193697468825007986588773687
  let w178 : ℕ := 610859002238040212952859739358691
  let w179 : ℕ := 7248429750765526212971439241382317
  let w180 : ℕ := 93469003701717747014769886212627
  let w181 : ℕ := 29525041021306885811985267925185
  let w182 : ℕ := 271899657399674182075689813134066496
  let w183 : ℕ := 16402790446792581677562745498875
  let w184 : ℕ := 12405522771445471355396728794595
  let w185 : ℕ := 159232149116463067838317230663800
  let w186 : ℕ := 43996587523992307433956395148329
  let w187 : ℕ := 19213322287741409918945538076380
  let w188 : ℕ := 260031388424374862408216561484
  let w189 : ℕ := 15606076481852121459236636997003
  let w190 : ℕ := 8228523647553766587594298191995169
  let w191 : ℕ := 13859260284764621018669244791
  let w192 : ℕ := 374060881877503974772090893060
  let w193 : ℕ := 11957773726005498241676023735171249
  let w194 : ℕ := 30651236798613894575113679591409430
  let w195 : ℕ := 53301682782153437457403766121426
  let w196 : ℕ := 135839967744227506245274546854062
  let w197 : ℕ := 9939604700480165429045555934913633
  let w198 : ℕ := 6542822171778429746356357276825293
  let w199 : ℕ := 11668690999277774619826301605917572
  let w200 : ℕ := 5984144044051393912904027283197950
  let w201 : ℕ := 6567192577819314473883873938479300
  let w202 : ℕ := 45739354822705915853153686608532
  let w203 : ℕ := 81431941758258693315354802648178
  let w204 : ℕ := 30286094435203687517586368453638
  let w205 : ℕ := 8025335405790131756595322244805
  let w206 : ℕ := 14780661380953584210020435439729
  let w207 : ℕ := 6093445435873835389001049484846505
  (branch 4631108 (branch 2360715 (branch 1218044 (branch 884031 (branch 432734 (branch 68550 (branch 41679 (offerAt 37415 ⟨141362167,2036824366,2147483646,w13,[(2503,w13),(262111,w13),(1048573,w13),(3405823,w13),(4194271,w13),(7995391,w85),(17670271,w13)]⟩) (offerAt 41679 ⟨2147483647,25142883229,w7,w18,[(1087,w3),(2503,w3),(262111,w18),(1689607,w18),(255852511,w18),(536866807,w18),(2147477503,w18)]⟩)) (branch 404282 (offerAt 68550 ⟨524287,6555688,2147483646,w45,[(127,196211257767236524570539849946621),(1087,w45),(1663,206583435816605944370258839959620),(2503,w45),(499711,w45),(524221,w45)]⟩) (offerAt 404282 ⟨4194271,148355248,2147483646,w86,[(1087,w86),(131071,w87),(524221,w86),(1221463,w10),(1689607,w86)]⟩))) (branch 651123 (branch 479489 (offerAt 432734 ⟨131071,4460332,524286,w19,[(313,w19),(1087,w19),(15607,w88),(16381,w19),(52813,w19),(131071,w19)]⟩) (offerAt 479489 ⟨119393656,7163619466,2147483646,w46,[(127,177673714130982995485740121128),(1087,166207287737097623532476334470),(262111,w46),(1048573,w9),(3405823,w46),(4194271,w46),(15990781,w46),(82018303,w47)]⟩)) (branch 839614 (offerAt 651123 ⟨54698809,1969157164,2147483646,w169,[(127,994174536768310064279756821135),(313,w136),(202591,447191678588410968699154304716),(8912887,w169)]⟩) (branch 841931 (offerAt 839614 ⟨249727,3838723,524286,w89,[(127,725417020379998496859704495322506),(313,701309030971216636323488266698316),(1087,w89),(1663,w48),(131071,w89),(249727,w89)]⟩) (offerAt 841931 ⟨71381715240,3426322332010,w7,w49,[(262111,722222606583240132562387631),(1689607,w49),(511705021,1515292924088181236110929797),(536866807,w49),(2147477503,w49),(5572118527,w49)]⟩))))) (branch 1100544 (branch 925672 (branch 894821 (offerAt 884031 ⟨131071,1209403,524286,w90,[(13,665716765603287735300711200284807),(127,w90),(1087,w90),(2503,w90),(8191,w20),(15607,1011455733468896825228065350182531)]⟩) (offerAt 894821 ⟨26407,301606,131070,w50,[(313,w4),(1087,w50),(1951,w50),(3301,w50),(16381,w50)]⟩)) (branch 938962 (offerAt 925672 ⟨524287,15202942,2147483646,w91,[(127,w91),(1951,w170),(2503,w91),(113023,w91),(524287,w14)]⟩) (offerAt 938962 ⟨16381,134083,131070,w137,[(61,w51),(1087,w137),(2503,w6),(3301,w21),(8191,w137)]⟩))) (branch 1129512 (branch 1102351 (offerAt 1100544 ⟨16381,209698,131070,w92,[(313,w4),(1087,w92),(1951,w92),(3301,w21),(8191,w92)]⟩) (offerAt 1102351 ⟨2147483647,26262885730,w7,w22,[(1087,w3),(2503,w3),(262111,w22),(1689607,w22),(67108351,w22),(511705021,w22),(2147477503,w22)]⟩)) (branch 1178833 (offerAt 1129512 ⟨16777183,297977716,2147483646,w52,[(127,w0),(1087,w0),(262111,w52),(3405823,w52),(4194271,w2),(9771703,w52),(16777183,w52)]⟩) (branch 1189998 (offerAt 1178833 ⟨33554167,1068471265,2147483646,w23,[(1087,w23),(262111,w23),(524287,w23),(1221463,w171),(1689607,w23),(4194271,w23)]⟩) (offerAt 1189998 ⟨71374927497,3854246085397,w7,w24,[(262111,722222606583240132562387631),(1048573,w24),(1689607,w24),(511705021,1515292924088181236110929797),(536866807,w24),(2147483647,w24),(5572118527,w24)]⟩)))))) (branch 1769479 (branch 1472338 (branch 1426188 (branch 1274821 (offerAt 1218044 ⟨3301,36694,8190,w93,[(13,w93),(17,w93),(127,w93),(1951,w8),(2503,w6)]⟩) (offerAt 1274821 ⟨524287,7042162,2147483646,w172,[(13,w173),(17,667554599932926389884947441471486),(127,153337045852692959412631207766817),(313,w172),(487,w173)]⟩)) (branch 1426295 (offerAt 1426188 ⟨4194271,91884883,2147483646,w138,[(1087,w138),(16381,w174),(26407,w175),(40063,w94),(499423,w138),(524287,w5),(4194271,w2)]⟩) (offerAt 1426295 ⟨1048573,11832169,2147483646,w176,[(13,w177),(17,w178),(127,w11),(313,w11),(487,w177),(524287,w176)]⟩))) (branch 1561319 (branch 1488329 (offerAt 1472338 ⟨10172191,159270010,2147483646,w139,[(127,w0),(1087,w0),(1663,11788676319246924982282579247789),(2503,8648757697975449595990221861264),(262111,w139),(1048573,w139),(4194271,w2),(7995391,w53)]⟩) (offerAt 1488329 ⟨26407,426982,131070,w140,[(313,w4),(1087,w140),(8191,w20),(15607,w140),(26407,w179)]⟩)) (branch 1604744 (offerAt 1561319 ⟨1689607,31883872,2147483646,w141,[(61,w54),(127,56402869470209428451763900879932),(1087,w141),(1663,w55),(2503,w142),(131071,w1),(524221,w141)]⟩) (branch 1606644 (offerAt 1604744 ⟨524287,7281181,2147483646,w180,[(61,w95),(127,191039328604151710784787199038123),(1087,w180),(1663,211755364979690758156011490868117),(2503,w95),(8191,w143),(131071,w1)]⟩) (offerAt 1606644 ⟨2821028,118483231,2147483646,w96,[(127,w96),(313,w96),(1048573,w96),(1114111,44541803079398008088631404128004),(1620733,w181)]⟩))))) (branch 2085885 (branch 1830497 (branch 1791156 (offerAt 1769479 ⟨1951,28867,8190,w56,[(17,w56),(61,w56),(127,w56),(313,w182),(1663,w56)]⟩) (offerAt 1791156 ⟨131071,2663197,524286,w97,[(127,w97),(883,w97),(1951,w25),(2503,w97)]⟩)) (branch 1855256 (offerAt 1830497 ⟨160183,2798221,524286,w26,[(1087,w26),(1663,w26),(15493,w26),(20023,w26),(131071,w26)]⟩) (branch 1904292 (offerAt 1855256 ⟨10172191,193957468,2147483646,w57,[(1087,w57),(1663,8325992207329673951961789788364),(262111,w57),(1048573,w57),(4194271,w2),(7995391,w53),(10172191,w57)]⟩) (offerAt 1904292 ⟨255852511,6440418109,2147483646,w27,[(1087,w27),(2503,w27),(262111,w27),(1048573,w9),(1689607,w27),(7995391,w27),(67108351,845106860923600946693433633216)]⟩)))) (branch 2188971 (branch 2175389 (offerAt 2085885 ⟨524287,17560168,2147483646,w58,[(1087,w58),(16381,w58),(26407,w58),(40063,w94),(131071,w1),(499423,w58)]⟩) (offerAt 2175389 ⟨1620733,43232797,2147483646,w98,[(127,w98),(313,w98),(810367,w183),(1048573,w98),(1114111,w99)]⟩)) (branch 2308496 (offerAt 2188971 ⟨1048447,17104267,2147483646,w59,[(127,w144),(1087,w59),(1663,w145),(2503,w59),(8191,w59),(131071,w1),(499711,w59),(524287,w14)]⟩) (branch 2349326 (offerAt 2308496 ⟨3405823,54859819,2147483646,w184,[(127,53775221558671250147898515986241),(1087,w0),(1663,46923407138121219381172390860778),(131071,w1),(524221,w184),(1221463,w10)]⟩) (offerAt 2349326 ⟨499711,4274041,524286,w185,[(61,w95),(127,w48),(1087,w185),(1663,w48),(2503,w95),(262111,730258848481341800026469581979626)]⟩))))))) (branch 3239433 (branch 2810958 (branch 2603243 (branch 2432670 (branch 2395147 (offerAt 2360715 ⟨3444061,90509590,2147483646,w146,[(318007,w146),(524287,w5),(1722031,w146)]⟩) (offerAt 2395147 ⟨9771703,157359796,2147483646,w100,[(127,w0),(1087,w0),(262111,w100),(524287,w5),(1221463,w100),(3405823,w100),(4194271,w2)]⟩)) (branch 2446651 (offerAt 2432670 ⟨8191,78298,131070,w147,[(61,16651425134977871706425324681030394),(127,12632141689614323607729716357804433),(313,w4),(1087,w147),(1663,w147)]⟩) (offerAt 2446651 ⟨2147483647,50045964385,w7,w28,[(1087,w3),(2503,w3),(262111,w28),(1689607,w28),(67108351,w28),(1023410041,w28),(2147477503,w28)]⟩))) (branch 2689856 (branch 2666501 (offerAt 2603243 ⟨524287,12057538,2147483646,w101,[(127,w101),(883,w101),(1951,w170),(2503,w101),(131071,w1),(524287,w14)]⟩) (offerAt 2666501 ⟨17670271,288217507,2147483646,w102,[(61,w60),(127,3574577263151629125270527225392),(1087,6075546165261978881767537301637),(2503,w12),(262111,w102),(1048573,w102),(3405823,w102),(4194271,w2)]⟩)) (branch 2740561 (offerAt 2689856 ⟨1048447,10891186,2147483646,w148,[(61,197039816097959194833494727987378),(127,175548657032285268722735629857457),(1087,w148),(1663,227246036551557200218063060048784),(2503,174407845378138185189080197595978),(8191,w148),(131071,w1),(524287,w14)]⟩) (branch 2765524 (offerAt 2740561 ⟨16841977,322579189,2147483646,w61,[(2503,w12),(262111,w61),(1048573,w61),(3405823,w61),(4194271,w2),(16841977,w61)]⟩) (offerAt 2765524 ⟨4194271,92850043,2147483646,w103,[(127,w0),(1087,w0),(131071,w103),(262111,w103),(524287,w5),(1221463,w10),(3405823,w103)]⟩))))) (branch 3032617 (branch 3022362 (branch 2982612 (offerAt 2810958 ⟨2503,38923,8190,w62,[(61,w62),(127,w62),(313,w62),(883,w62)]⟩) (offerAt 2982612 ⟨141362167,3771092290,2147483646,w29,[(262111,w29),(1048573,w29),(3405823,w29),(4194271,w29),(7995391,w85),(17670271,w29),(82018303,w47)]⟩)) (branch 3025407 (offerAt 3022362 ⟨131071,2283748,524286,w63,[(313,w63),(1087,w63),(15607,w88),(16381,w63),(52813,w63)]⟩) (offerAt 3025407 ⟨52813,1125256,131070,w64,[(313,w64),(1087,w64),(15607,w88),(16381,w64),(26407,w64)]⟩))) (branch 3058345 (branch 3034079 (offerAt 3032617 ⟨10172191,186610999,2147483646,w104,[(127,20168064285094550260852649258585),(1087,18346610098896453983393058581530),(2503,w12),(131071,8159755568353158712611880131790),(262111,w104),(1048573,w104),(3405823,w104),(7995391,w53)]⟩) (offerAt 3034079 ⟨2147477503,20662835737,2147483646,w30,[(1087,w3),(2503,w3),(262111,w30),(1048573,w30),(1689607,w30),(255852511,w30),(536866807,w30)]⟩)) (branch 3081462 (offerAt 3058345 ⟨8191,115831,131070,w149,[(61,18059666993855648013635230935548103),(127,11223899830736547300519810103286724),(313,w4),(1087,w149),(1663,w149),(8191,w65)]⟩) (branch 3139087 (offerAt 3081462 ⟨524287,9973126,2147483646,w66,[(127,178424757346863846353530904805971),(1087,w66),(1663,224369936236978622587267785100269),(2503,w66),(499711,w66),(524221,w66),(524287,w14)]⟩) (offerAt 3139087 ⟨2147483647,97823940016,w7,w31,[(1087,63809931467133179912824640181),(2503,58327587780557605425106958928),(262111,w31),(1689607,w31),(67108351,w31),(1023410041,12988225076394994288951387097),(2147477503,w31),(2147483647,w31)]⟩)))))) (branch 3697370 (branch 3450531 (branch 3329173 (branch 3300498 (offerAt 3239433 ⟨1114111,15468580,2147483646,w186,[(13,119555986260990698950953423140525),(17,146155643346529530824099552125316),(127,87239299887781186291285730707912),(313,77296414991726070925231459671828),(487,129498871157045814317007694176609),(1048573,w186)]⟩) (offerAt 3300498 ⟨511705021,7515739654,2147483646,w32,[(1087,w32),(131071,w32),(262111,w32),(1048573,w9),(1689607,w32),(82018303,w47),(255852511,w32)]⟩)) (branch 3398559 (offerAt 3329173 ⟨7995391,236059921,2147483646,w67,[(1087,w67),(2503,w12),(262111,w67),(1048573,w67),(4194271,w2),(6758431,w67),(7995391,w53)]⟩) (offerAt 3398559 ⟨2147477503,21413308918,2147483646,w33,[(1087,w3),(2503,w3),(262111,w33),(1048573,w33),(1689607,w33),(67108351,w33),(511705021,w33)]⟩))) (branch 3593487 (branch 3577282 (offerAt 3450531 ⟨255852511,7452973579,2147483646,w34,[(262111,w34),(1048573,w9),(3405823,w34),(4194271,w34),(7995391,w34),(82018303,w47),(141362167,w34)]⟩) (offerAt 3577282 ⟨4194271,169405159,2147483646,w105,[(1087,w105),(131071,w87),(262111,w105),(524287,w5),(1221463,w10),(1689607,w105)]⟩)) (branch 3627877 (offerAt 3593487 ⟨1689607,35421502,2147483646,w187,[(61,w54),(127,57479766719568720660889427881433),(1087,w0),(1663,w55),(2503,33430212125832289508476171148550),(131071,w1),(262111,w187),(524287,w5)]⟩) (branch 3638049 (offerAt 3627877 ⟨536866807,12064216360,2147483646,w68,[(1087,w3),(2503,w3),(262111,w68),(1048573,w9),(1689607,w68),(67108351,w68),(255852511,w68)]⟩) (offerAt 3638049 ⟨33554167,939936706,2147483646,w69,[(1087,w69),(524221,w69),(1221463,w171),(1689607,w69),(4194271,w69)]⟩))))) (branch 4065148 (branch 3766145 (branch 3712965 (offerAt 3697370 ⟨10172191,241916785,2147483646,w35,[(1087,w35),(131071,w87),(262111,w35),(1048573,w35),(3405823,w35),(7995391,w53),(10172191,w35)]⟩) (offerAt 3712965 ⟨255852511,4867748971,2147483646,w36,[(1087,w36),(131071,w36),(262111,w36),(1048573,w9),(1689607,w36),(7995391,w36),(82018303,w47)]⟩)) (branch 3952885 (offerAt 3766145 ⟨109051903,2878705903,2147483646,w150,[(13,w188),(487,w150),(318007,2786580166487290287011411399164),(524287,w188),(1114111,w150)]⟩) (branch 3956583 (offerAt 3952885 ⟨8191,77197,131070,w106,[(17,w106),(127,w106),(1663,w106),(1951,w8),(2503,w6)]⟩) (offerAt 3956583 ⟨656146423,16182546565,2147483646,w15,[(262111,w15),(1048573,w9),(3405823,w15),(4194271,w15),(82018303,w15),(141362167,w15),(255852511,w15)]⟩)))) (branch 4331727 (branch 4146257 (offerAt 4065148 ⟨8191,144412,131070,w151,[(127,w151),(313,w4),(883,w151),(1951,w8),(8191,w65)]⟩) (offerAt 4146257 ⟨20023,481774,131070,w107,[(61,w51),(127,w107),(1087,w107),(1663,w107),(20023,w152)]⟩)) (branch 4536052 (offerAt 4331727 ⟨82018303,2319007525,2147483646,w16,[(1087,w16),(2503,w16),(131071,w16),(262111,w16),(1048573,w16),(1689607,w16),(7995391,w85)]⟩) (branch 4627951 (offerAt 4536052 ⟨2503,44530,8190,w70,[(17,w70),(127,w70),(313,w70),(1663,w70),(1951,w8)]⟩) (offerAt 4627951 ⟨262111,3190279,524286,w71,[(61,1361916655516092972786171573569539),(127,w71),(1087,w71),(1663,w71),(2503,w71),(8191,w143)]⟩)))))))) (branch 6571583 (branch 5666302 (branch 4873925 (branch 4794218 (branch 4711679 (branch 4634712 (offerAt 4631108 ⟨1114111,18921391,2147483646,w153,[(17,w153),(318007,w153),(810367,w108)]⟩) (offerAt 4634712 ⟨1620733,43608958,2147483646,w189,[(318007,w189),(810367,w183),(1114111,w99)]⟩)) (branch 4772007 (offerAt 4711679 ⟨26407,308308,131070,w109,[(313,w4),(1087,w109),(3301,w109),(8191,w20),(15607,w109)]⟩) (offerAt 4772007 ⟨524287,19091953,2147483646,w72,[(1087,w72),(15607,w72),(16381,w72),(26407,w72),(40063,w94),(131071,w1),(524287,w14)]⟩))) (branch 4819891 (branch 4808980 (offerAt 4794218 ⟨17670271,356238370,2147483646,w110,[(61,w60),(2503,w12),(262111,w110),(1048573,w110),(3405823,w110),(4194271,w2),(17670271,4814334332055598447238627505936)]⟩) (offerAt 4808980 ⟨20023,462625,131070,w73,[(13,w73),(127,w73),(1087,w73),(1951,w25),(2503,w73),(8191,w20)]⟩)) (branch 4849649 (offerAt 4819891 ⟨16381,166525,131070,w154,[(61,w51),(1087,w154),(2503,w6),(3301,w21),(16381,w154)]⟩) (branch 4860226 (offerAt 4849649 ⟨20023,496021,131070,w74,[(1087,w74),(1663,w74),(2503,w74),(15493,w74)]⟩) (offerAt 4860226 ⟨4194271,65366431,2147483646,w111,[(1087,w111),(16381,w174),(26407,w175),(40063,w94),(131071,w111),(499423,w111),(524287,w5)]⟩))))) (branch 5209229 (branch 4940753 (branch 4929801 (offerAt 4873925 ⟨8191,82708,131070,w190,[(61,w51),(1087,w190),(2503,w6),(3301,w21)]⟩) (offerAt 4929801 ⟨249727,2907601,524286,w75,[(127,w112),(313,w112),(1087,w75),(1663,w75),(1951,w75),(131071,w75)]⟩)) (branch 5147408 (offerAt 4940753 ⟨7995391,119571754,2147483646,w155,[(61,15179804687678766620462926475957),(127,38382480106053577986558352539555),(1087,19752590026658330820196532851072),(1663,14302397330274920075605299771303),(2503,28521959049865093233571305601223),(262111,w155),(1048573,w155),(4194271,w2)]⟩) (offerAt 5147408 ⟨5572118527,310116821761,w7,w37,[(1087,w191),(2503,3952461269126896196186688863),(262111,2532581299503048949476856197),(1048573,w37),(1689607,w37),(511705021,w37),(536866807,w37),(2147483647,w37)]⟩))) (branch 5397363 (branch 5362833 (offerAt 5209229 ⟨7995391,134349478,2147483646,w113,[(61,w60),(127,40361742313116454283715725017896),(1087,19509555327618568331274483543264),(2503,26542696842802216936413933122883),(131071,7450425664921378747604435947651),(262111,w113),(1048573,w113),(3405823,w113)]⟩) (offerAt 5362833 ⟨656146423,10323723901,2147483646,w38,[(1087,w38),(131071,w38),(262111,w38),(1048573,w9),(1689607,w38),(82018303,w38),(511705021,w192)]⟩)) (branch 5416842 (offerAt 5397363 ⟨6758431,81057967,2147483646,w114,[(61,w54),(127,37971529669651493026558055753155),(1087,w0),(1663,13643820476541420766568163519395),(2503,28932909486267178193571602387624),(131071,w114),(262111,w114),(1048573,w114)]⟩) (branch 5635903 (offerAt 5416842 ⟨3301,56914,8190,w193,[(13,29120859258055590976407833211665195),(61,32181614339172198173819525971153666),(127,14265038017470089875067324544175106),(1087,w193),(2503,w6)]⟩) (offerAt 5635903 ⟨3301,36940,8190,w115,[(13,w194),(61,w194),(127,w115),(313,w115),(1087,w115)]⟩)))))) (branch 6198174 (branch 5791258 (branch 5737235 (branch 5675654 (offerAt 5666302 ⟨1048573,13171600,2147483646,w156,[(61,202449095758884082209514229078155),(127,170139377371360381346716128766680),(1087,w156),(1663,232655316212482087594082561139561),(2503,168998565717213297813060696505201),(131071,w1),(524287,w156),(1048447,w157)]⟩) (offerAt 5675654 ⟨1689607,33748264,2147483646,w116,[(127,56992464998472092185028544471375),(1087,w116),(1663,w55),(2503,w142),(131071,w1),(262111,w116),(499711,w116)]⟩)) (branch 5775394 (offerAt 5737235 ⟨2096893,53540530,2147483646,w17,[(1087,w17),(2503,w17),(131071,w1),(499711,w17),(1048447,w17),(1048573,w17),(1689607,w17)]⟩) (offerAt 5775394 ⟨20023,891883,131070,w117,[(13,w117),(127,w117),(1087,w117),(1951,w25),(8191,w20),(20023,w152)]⟩))) (branch 6018707 (branch 5814025 (offerAt 5791258 ⟨810367,12768166,2147483646,w195,[(13,w196),(17,w178),(487,w196),(318007,w195)]⟩) (offerAt 5814025 ⟨25931743,602277817,2147483646,w118,[(313,w136),(552703,w118),(810367,w118),(1048573,w118)]⟩)) (branch 6150375 (offerAt 6018707 ⟨47146890,1697288092,2147483646,w158,[(313,w136),(552703,573706914370927464872422613625),(1048573,w158),(25931743,w158)]⟩) (branch 6175208 (offerAt 6150375 ⟨2147483647,34958907418,w7,w39,[(1087,w3),(2503,w3),(262111,w39),(1048573,w39),(1689607,w39),(67108351,w39),(1023410041,w39)]⟩) (offerAt 6175208 ⟨8191,68470,131070,w197,[(61,16027613319884771845402950394788528),(127,13255953504707423468752090644046298),(883,w197),(2503,w6)]⟩))))) (branch 6385075 (branch 6254728 (branch 6217125 (offerAt 6198174 ⟨4194271,82567465,2147483646,w119,[(127,w0),(1087,w0),(131071,w119),(524221,w119),(1221463,w10),(3405823,w119)]⟩) (offerAt 6217125 ⟨8191,104017,131070,w198,[(61,17726004584235639686747549723832698),(127,11557562240356555627407491315002128),(883,w198),(2503,w6),(8191,w65)]⟩)) (branch 6297535 (offerAt 6254728 ⟨1048573,23491561,2147483646,w120,[(127,170599887579670018676281745173927),(1087,w120),(1663,232194806004172450264516944732314),(2503,w142),(131071,w1),(499711,w120),(524287,w120),(1048447,w157)]⟩) (branch 6353159 (offerAt 6297535 ⟨17670271,721986199,2147483646,w40,[(127,w40),(1087,w40),(2503,w12),(262111,w40),(1048573,w40),(3405823,w40),(4194271,w2),(7995391,w85)]⟩) (offerAt 6353159 ⟨4194271,61700362,2147483646,w159,[(127,54462904006592316793843474991334),(1087,w0),(1663,46235724690200152735227431855685),(131071,w159),(262111,w159),(524287,w5),(1221463,w10)]⟩)))) (branch 6418687 (branch 6395902 (offerAt 6385075 ⟨8191,58324,131070,w199,[(17,w199),(1951,w8),(2503,w6),(3301,w21),(8191,w65)]⟩) (offerAt 6395902 ⟨131071,1590190,524286,w121,[(1087,w121),(1663,w121),(15493,w121),(20023,w152)]⟩)) (branch 6446622 (offerAt 6418687 ⟨8191,87196,131070,w160,[(127,w160),(313,w4),(883,w160),(1951,w8)]⟩) (branch 6571167 (offerAt 6446622 ⟨8191,113728,131070,w200,[(17,w201),(127,w201),(1663,w200),(1951,w8),(2503,w6),(8191,w65)]⟩) (offerAt 6571167 ⟨810367,18687805,2147483646,w161,[(13,w41),(313,w161),(487,w41),(524287,w14),(552703,w161)]⟩))))))) (branch 7387317 (branch 6999170 (branch 6778051 (branch 6576215 (branch 6573377 (offerAt 6571583 ⟨3301,67192,8190,w122,[(13,w122),(127,w122),(313,w4),(1087,w122),(1951,w8)]⟩) (offerAt 6573377 ⟨1114111,14879194,2147483646,w202,[(17,w11),(127,w11),(313,w11),(524287,w202),(810367,w108)]⟩)) (branch 6634268 (offerAt 6576215 ⟨131071,1740016,524286,w162,[(127,w112),(313,w112),(1087,w162),(1663,w162),(1951,w25)]⟩) (offerAt 6634268 ⟨1951,20440,8190,w163,[(13,w123),(17,w163),(61,w163),(127,w123),(313,w182)]⟩))) (branch 6881650 (branch 6829299 (offerAt 6778051 ⟨1048573,16659340,2147483646,w164,[(61,207857725126713713884737183099208),(127,w144),(1087,w164),(1663,w145),(2503,163589936349383666137837742484148),(131071,w1),(1048447,w157),(1048573,w164)]⟩) (offerAt 6829299 ⟨26407,558583,131070,w76,[(313,w4),(1087,w76),(3301,w76),(15607,w76),(16381,w76)]⟩)) (branch 6883743 (offerAt 6881650 ⟨23409,1123696,131070,w42,[(13,w42),(127,w42),(1087,w42),(1951,w25),(2503,w42),(16381,w42)]⟩) (branch 6961347 (offerAt 6883743 ⟨524221,5200738,524286,w77,[(127,w48),(1087,w77),(1663,w48),(2503,w77),(262111,w77),(499711,w77)]⟩) (offerAt 6961347 ⟨2147483647,81925334677,w7,w43,[(1087,63134882777233976626533959258),(2503,59002636470456808711397639851),(262111,w43),(1048573,w43),(1689607,w43),(511705021,w43),(536866807,w43)]⟩))))) (branch 7217811 (branch 7183478 (branch 7002529 (offerAt 6999170 ⟨16777183,224227954,2147483646,w78,[(127,w0),(1087,w0),(262111,w78),(524287,w78),(3405823,w78),(4194271,w2),(9771703,w78)]⟩) (offerAt 7002529 ⟨8191,185995,131070,w124,[(13,w124),(127,w124),(1087,w124),(1951,w8),(2503,w6)]⟩)) (branch 7217502 (offerAt 7183478 ⟨2096893,37489825,2147483646,w125,[(127,58274769558221905415441826942061),(1087,w0),(1663,w55),(2503,32900210233396833005441238441465),(131071,w1),(499711,w125),(1048447,w125),(1048573,w125)]⟩) (offerAt 7217502 ⟨1114111,35017594,2147483646,19434937016000497547796950723215,[(17,88911131250771056877093315791296),(127,w203),(313,w203),(202591,22487404832625329954204115105900)]⟩))) (branch 7232935 (branch 7220835 (offerAt 7217811 ⟨1114111,21763867,2147483646,w126,[(13,w41),(127,w126),(313,w126),(487,w41),(1048573,w126),(1114111,w99)]⟩) (offerAt 7220835 ⟨26407,414235,131070,w165,[(313,w4),(1087,w165),(1951,w25),(16381,w165),(26407,w179)]⟩)) (branch 7271308 (offerAt 7232935 ⟨20023,306316,131070,w79,[(61,w51),(127,w79),(1087,w79),(1663,w79),(2503,w79)]⟩) (branch 7315938 (offerAt 7271308 ⟨7995391,152616748,2147483646,w127,[(61,w60),(1087,w128),(2503,w12),(262111,w127),(1048573,w127),(4194271,w2),(6758431,w127)]⟩) (offerAt 7315938 ⟨1114111,22471195,2147483646,w204,[(17,w11),(127,w11),(313,w11),(810367,w108),(1048573,w204)]⟩)))))) (branch 7996672 (branch 7731426 (branch 7520480 (branch 7431811 (offerAt 7387317 ⟨131071,1684345,524286,w129,[(13,599357898492079929520017679020679),(127,w129),(1087,430010102439042088582195547281374),(2503,w129),(8191,w20),(15607,1077814600580104631008758871446660),(131071,w129)]⟩) (offerAt 7431811 ⟨4194271,84802030,2147483646,w205,[(127,55814986840729148849615985489356),(1087,w0),(1663,44883641856063320679454921357662),(262111,w205),(524287,w5),(1221463,w10),(4194271,w2)]⟩)) (branch 7706293 (offerAt 7520480 ⟨160183,4790815,524286,w130,[(1087,w130),(1663,w130),(15493,196103765429734109814963154025869),(131071,w130),(160183,298734650468461244290555849806758)]⟩) (offerAt 7706293 ⟨1689607,49000312,2147483646,w80,[(61,w54),(1087,w80),(2503,w80),(131071,w1),(262111,w80),(524287,w5),(1689607,w80)]⟩))) (branch 7780934 (branch 7740125 (offerAt 7731426 ⟨524287,9971860,2147483646,w131,[(127,178429089119685713176519833538372),(1087,w131),(1663,224365604464156755764278856367869),(2503,w131),(8191,w143),(131071,w1),(499711,w131)]⟩) (offerAt 7740125 ⟨2096893,53402683,2147483646,w132,[(127,62331745210057846080127564043438),(1087,w0),(1663,w55),(2503,30195559798839539228984080373881),(131071,w1),(499711,w132),(1048573,w132),(2096893,w132)]⟩)) (branch 7910997 (offerAt 7780934 ⟨31981567,491494885,2147483646,w81,[(61,w128),(1087,w128),(262111,w81),(1048573,w81),(3405823,w81),(4194271,w2),(10172191,w81)]⟩) (branch 7965311 (offerAt 7910997 ⟨524287,14994871,2147483646,w166,[(61,205590395670030675544181928069197),(127,w144),(1087,w166),(1663,w145),(2503,165857265806066704478392997514159),(131071,w1),(262111,w166)]⟩) (offerAt 7965311 ⟨2522416,90807049,2147483646,w167,[(313,w167),(524287,w5),(552703,w167),(1620733,w181)]⟩))))) (branch 8246388 (branch 8139200 (branch 8138533 (offerAt 7996672 ⟨1114111,21816373,2147483646,w133,[(127,w133),(313,w133),(524287,w133),(810367,w108),(1114111,w99)]⟩) (offerAt 8138533 ⟨5572118527,279107061517,w7,w82,[(1087,w191),(2503,3952461269126896196186688863),(262111,2532581299503048949476856197),(1689607,w82),(511705021,w82),(536866807,w82),(2147477503,w82)]⟩)) (branch 8202182 (offerAt 8139200 ⟨656146423,14568526267,2147483646,w44,[(1087,w44),(131071,w44),(262111,w44),(1048573,w9),(1689607,w44),(511705021,w192),(656146423,w44)]⟩) (branch 8224874 (offerAt 8202182 ⟨1722031,46044268,2147483646,w206,[(13,w41),(17,23861658691888028703128299483648),(487,w41),(318007,w206),(524287,w5)]⟩) (offerAt 8224874 ⟨2503,27211,8190,w134,[(13,w123),(17,w134),(127,w123),(313,w134),(1951,w134)]⟩)))) (branch 8274520 (branch 8253108 (offerAt 8246388 ⟨8191,111688,131070,w207,[(313,w4),(1087,w207),(1951,w8),(3301,w21)]⟩) (offerAt 8253108 ⟨7995391,363984757,2147483646,w135,[(61,w60),(1087,w128),(2503,w12),(131071,w87),(262111,w135),(1048573,w135),(1689607,w135)]⟩)) (branch 8286705 (offerAt 8274520 ⟨4194271,139973323,2147483646,w168,[(127,w0),(1087,w0),(524221,w168),(1221463,w10),(3405823,w168),(4194271,w2)]⟩) (branch 8325308 (offerAt 8286705 ⟨131071,3396655,524286,w83,[(1087,w83),(15607,w88),(16381,w83),(26407,w83),(40063,w83)]⟩) (offerAt 8325308 ⟨1689607,43565326,2147483646,w84,[(61,w54),(1087,w84),(2503,w84),(131071,w1),(524221,w84),(1689607,w84)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    19 start (by decide +kernel)
end OMA.Closed257Single.R0003

namespace OMA.Closed257Single.R0004
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨631,[31,67,103,127,631],0,4380014603515202921960570880,2194947840351362212083902935⟩
def frontier : List State := []
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 134217463 (branch 2194431 (branch 209041 (branch 31743 (branch 10095 (branch 4063 (branch 1983 (branch 1261 (branch 1023 5 (branch 1071 3 3)) (branch 1647 13 (branch 1981 3 7))) (branch 2523 (branch 2031 3 (branch 2047 3 23)) (branch 3295 (branch 3291 3 3) (branch 3963 5 3)))) (branch 6591 (branch 4287 (branch 4095 17 (branch 4285 3 5)) (branch 5047 3 (branch 6583 7 29))) (branch 8305 (branch 7935 3 (branch 8127 3 3)) (branch 8571 (branch 8307 5 3) (branch 8575 3 5))))) (branch 17017 (branch 15865 (branch 15747 (branch 13167 3 (branch 15745 3 5)) (branch 15853 3 (branch 15855 83 3))) (branch 16255 (branch 15867 5 (branch 15871 3 59)) (branch 16611 (branch 16383 5 3) (branch 16615 3 5)))) (branch 26367 (branch 20191 (branch 17143 7 (branch 17151 7 3)) (branch 26335 61 (branch 26365 5 5))) (branch 31707 (branch 31491 3 (branch 31495 3 5)) (branch 31731 (branch 31711 3 19) (branch 31735 3 5)))))) (branch 80767 (branch 52735 (branch 34287 (branch 32763 (branch 32511 3 (branch 32761 3 181)) (branch 32767 3 (branch 34035 7 3))) (branch 51025 (branch 39121 3 (branch 40383 19 3)) (branch 52671 (branch 52323 5 3) (branch 52731 3 3)))) (branch 65523 (branch 63423 (branch 62991 5 (branch 63415 3 5)) (branch 63471 3 (branch 65023 3 7))) (branch 68575 (branch 65527 3 (branch 65535 7 3)) (branch 68607 (branch 68605 5 5) (branch 78243 3 3))))) (branch 126973 (branch 105343 (branch 104641 (branch 84553 17 (branch 102051 7 3)) (branch 104643 269 (branch 104647 3 227))) (branch 126831 (branch 105463 7 (branch 105471 263 3)) (branch 126925 (branch 126847 3 7) (branch 126927 5 3)))) (branch 136143 (branch 131047 (branch 129985 7 (branch 130047 5 3)) (branch 131055 7 (branch 136141 3 109))) (branch 137215 (branch 137151 3 (branch 137211 3 3)) (branch 161535 (branch 160273 5 83) (branch 169107 3 3))))))) (branch 837183 (branch 418575 (branch 259971 (branch 220561 (branch 209295 (branch 209283 7 (branch 209287 3 13)) (branch 210687 3 (branch 210927 3 3))) (branch 253663 (branch 220563 11 (branch 251713 3 7)) (branch 253851 (branch 253695 29 3) (branch 253855 3 5)))) (branch 274303 (branch 262141 (branch 260095 3 (branch 262095 5 3)) (branch 262143 11 (branch 272283 3 3))) (branch 323071 (branch 274431 19 (branch 320547 3 3)) (branch 418083 (branch 338215 7 5) (branch 418567 3 89))))) (branch 524283 (branch 441457 (branch 421885 (branch 418591 3 (branch 421375 17 5)) (branch 421887 5 (branch 441123 3 3))) (branch 507711 (branch 507327 61 (branch 507703 3 7)) (branch 524191 (branch 520191 3 3) (branch 524223 19 3)))) (branch 548863 (branch 544573 (branch 544321 3 (branch 544567 113 131)) (branch 544575 227 (branch 548607 3 3))) (branch 676431 (branch 641095 7 (branch 646143 5 3)) (branch 837135 (branch 836167 3 71) (branch 837151 3 7)))))) (branch 1632961 (branch 1048441 (branch 1014655 (branch 843775 (branch 842751 3 (branch 843771 3 3)) (branch 882255 5 (branch 882915 3 3))) (branch 1039885 (branch 1015407 5 (branch 1038625 3 5)) (branch 1040383 (branch 1039887 5 3) (branch 1048383 17 3)))) (branch 1089135 (branch 1048575 (branch 1048443 17 (branch 1048567 3 13)) (branch 1063021 3 (branch 1088643 31 3))) (branch 1097215 (branch 1089147 3 (branch 1089151 3 7)) (branch 1282191 (branch 1097727 5 3) (branch 1292287 3 653))))) (branch 2077251 (branch 1764495 (branch 1687543 (branch 1672335 11 (branch 1674367 3 547)) (branch 1687551 11 (branch 1764493 3 37))) (branch 2029311 (branch 1764507 3 (branch 2014981 3 97)) (branch 2030845 (branch 2030815 3 5) (branch 2030847 5 3)))) (branch 2097135 (branch 2080767 (branch 2079771 3 (branch 2079775 3 5)) (branch 2096883 (branch 2096767 3 233) (branch 2096887 3 13))) (branch 2097151 (branch 2097145 3 (branch 2097147 5 3)) (branch 2178295 (branch 2177287 7 7) (branch 2178303 5 3)))))))) (branch 16777083 (branch 7063327 (branch 4159543 (branch 3375103 (branch 3265923 (branch 2564383 (branch 2195053 3 (branch 2195455 7 5)) (branch 2584575 29 (branch 2704465 3 5))) (branch 3371005 (branch 3348543 3 (branch 3348735 3 3)) (branch 3374485 (branch 3371007 5 3) (branch 3375087 5 3)))) (branch 4026915 (branch 3531661 (branch 3528987 19 (branch 3529015 3 5)) (branch 3531663 7 (branch 4026913 3 11))) (branch 4061631 (branch 4029963 3 (branch 4058623 3 1367)) (branch 4061695 (branch 4061691 3 3) (branch 4154503 5 73))))) (branch 4390911 (branch 4193775 (branch 4161535 (branch 4159551 17 (branch 4160773 3 113)) (branch 4193535 5 (branch 4193767 3 41))) (branch 4194303 (branch 4194291 3 (branch 4194295 3 5)) (branch 4356591 (branch 4354575 3 3) (branch 4388863 3 223)))) (branch 6748971 (branch 5408931 (branch 5128767 3 (branch 5169151 3 13)) (branch 6742011 3 (branch 6742015 3 5))) (branch 7057975 (branch 6750175 3 (branch 6750207 5 3)) (branch 7058031 (branch 7057983 5 3) (branch 7063323 3 3)))))) (branch 10338303 (branch 8387535 (branch 8123391 (branch 8059927 (branch 8053827 29 (branch 8053831 3 31)) (branch 8117247 151 (branch 8123263 3 17))) (branch 8319103 (branch 8309007 3 (branch 8319087 3 3)) (branch 8323071 (branch 8321547 13 3) (branch 8387071 3 7)))) (branch 8388607 (branch 8388543 (branch 8387551 3 (branch 8388541 137 7)) (branch 8388583 3 (branch 8388591 7 3))) (branch 8777727 (branch 8709151 47 (branch 8713183 11 179)) (branch 10011445 (branch 10003873 3 11) (branch 10257535 5 5))))) (branch 16119601 (branch 14115951 (branch 13394175 (branch 10817863 3 (branch 13394173 7 13)) (branch 13484023 3 (branch 13500415 7 5))) (branch 14126647 (branch 14115967 3 (branch 14116063 17 13)) (branch 16107655 (branch 14126655 131 3) (branch 16107663 5 3)))) (branch 16638175 (branch 16246527 (branch 16119855 41 (branch 16234495 3 5)) (branch 16246767 3 (branch 16246783 3 7))) (branch 16646143 (branch 16638207 5 (branch 16643095 3 5)) (branch 16775071 (branch 16774143 113 3) (branch 16775103 1447 3))))))) (branch 64937983 (branch 33286191 (branch 26788347 (branch 17555455 (branch 16777215 (branch 16777087 3 (branch 16777167 71 3)) (branch 17418303 3 (branch 17426367 3 3))) (branch 20515071 (branch 20007747 5 (branch 20022891 3 3)) (branch 20676607 (branch 20672821 3 13) (branch 21635727 7 3)))) (branch 32215311 (branch 28231903 (branch 27000831 3 (branch 28011373 3 13)) (branch 28231935 7 (branch 28253295 3 3))) (branch 32493531 (branch 32215327 3 (branch 32468991 71 3)) (branch 32493567 (branch 32493535 3 5) (branch 33276351 3 3))))) (branch 41030143 (branch 33554365 (branch 33550207 (branch 33292287 3 (branch 33550143 3 3)) (branch 33554175 761 (branch 33554335 3 5))) (branch 33975121 (branch 33554367 5 (branch 33554431 3 31)) (branch 35110911 (branch 34836607 421 13) (branch 40015495 3 5)))) (branch 53576703 (branch 43271455 (branch 41345643 7 (branch 41353215 3 3)) (branch 53576695 5 (branch 53576701 5 3389))) (branch 56506591 (branch 56022747 3 (branch 56463807 3 3)) (branch 64430655 (branch 64430623 709 197) (branch 64479423 3 3)))))) (branch 107153391 (branch 67108335 (branch 66584065 (branch 64987135 (branch 64987063 11 (branch 64987071 53 3)) (branch 66029101 5 (branch 66552703 31 7))) (branch 67096573 (branch 66584067 5 (branch 66584575 3 5)) (branch 67100287 (branch 67096575 397 3) (branch 67108333 29 17)))) (branch 69673215 (branch 67108735 (branch 67108671 3 (branch 67108731 3 3)) (branch 67108863 5 (branch 67950243 3 3))) (branch 80091567 (branch 70221823 3 (branch 80030991 7 3)) (branch 82691287 (branch 82060287 3 3) (branch 86542911 7 3))))) (branch 133105407 (branch 113013183 (branch 112045495 (branch 107153403 3 (branch 107153407 3 19)) (branch 112927615 5 (branch 112927743 5 3))) (branch 129974127 (branch 128861247 3 (branch 129875967 3 3)) (branch 129974271 (branch 129974143 3 13) (branch 132058203 3 3)))) (branch 134193151 (branch 133168131 (branch 133144765 3 (branch 133144767 5 3)) (branch 133169151 (branch 133168135 3 5) (branch 134193147 3 3))) (branch 134216671 (branch 134200575 1381 (branch 134216667 3 3)) (branch 134216703 (branch 134216701 229 31) (branch 134217343 3 13))))))))) (branch 4294418431 (branch 661651447 (branch 320366271 (branch 259948255 (branch 224090737 (branch 164120575 (branch 139174621 (branch 134217471 19 (branch 134217727 3 7)) (branch 140443647 419 (branch 160183135 3 5))) (branch 165412863 (branch 165382575 5 (branch 165412861 3 3089)) (branch 214306807 (branch 173085823 3 17) (branch 214306815 11 3)))) (branch 225855487 (branch 225855231 (branch 224090991 13 (branch 224247805 3 5)) (branch 225855481 3 (branch 225855483 59 3))) (branch 257917693 (branch 226026367 11 (branch 257722495 7 5)) (branch 259751935 (branch 257917695 11 3) (branch 259900945 5 5))))) (branch 268433343 (branch 266336271 (branch 266289531 (branch 259948543 5 (branch 264116407 67 1033)) (branch 266289535 3 (branch 266336263 5 17))) (branch 268386295 (branch 266337541 3 (branch 266338303 131 7)) (branch 268401151 (branch 268386303 5 3) (branch 268433335 17 5)))) (branch 268435455 (branch 268434687 (branch 268433403 3 (branch 268433407 3 11)) (branch 268434927 3 (branch 268434943 3 7))) (branch 278349243 (branch 271800973 3 (branch 271800975 73 3)) (branch 320123965 (branch 280887295 3 5) (branch 320123967 5 3)))))) (branch 532579071 (branch 451710463 (branch 330825727 (branch 330823201 (branch 328241151 3 (branch 330765151 3 59)) (branch 330823203 11161 (branch 330825723 3 3))) (branch 428613631 (branch 346171647 89 (branch 428613615 3 3)) (branch 448181983 (branch 448181475 41 3) (branch 448495611 599 3)))) (branch 515835391 (branch 451710975 (branch 451710963 4691 (branch 451710967 3 397)) (branch 452052735 3 (branch 515835387 3 3))) (branch 519896511 (branch 519503871 41 (branch 519801891 3 3)) (branch 528232815 (branch 519897087 3 3) (branch 532579063 3 19))))) (branch 536869887 (branch 536772607 (branch 532675083 (branch 532672527 3 (branch 532672543 3 13)) (branch 532676607 3 (branch 536772591 3 3))) (branch 536866687 (branch 536802303 7 (branch 536866671 3 3)) (branch 536869375 (branch 536866815 7 3) (branch 536869855 5 5)))) (branch 640247931 (branch 543601951 (branch 536870911 3 (branch 543601947 233 3)) (branch 556698487 19 (branch 561774591 449 3))) (branch 661530303 (branch 640247935 3 (branch 640732543 5 11)) (branch 661646403 (branch 661566901 3 2459) (branch 661646407 3 9791))))))) (branch 1792727935 (branch 1073733375 (branch 1039007743 (branch 896362951 (branch 829497133 (branch 661651455 2221 (branch 692343295 3 5)) (branch 857227231 17 (branch 857227263 7 3))) (branch 903421927 (branch 896363967 11 (branch 903420927 3 3)) (branch 1031670775 (branch 903421935 277 3) (branch 1031670783 5 3)))) (branch 1065345055 (branch 1056465631 (branch 1039793023 3343 (branch 1039794175 79 5)) (branch 1065158127 13 (branch 1065158143 3 7))) (branch 1065353215 (branch 1065345087 5 (branch 1065350167 3 7)) (branch 1073545215 (branch 1073545183 5 1483) (branch 1073604607 3 43))))) (branch 1281465087 (branch 1073739775 (branch 1073733631 (branch 1073733613 3 (branch 1073733615 29 3)) (branch 1073738751 8941 (branch 1073739711 3 3))) (branch 1113395713 (branch 1073741823 5 (branch 1087203895 3 5)) (branch 1280495863 (branch 1113396975 41 3) (branch 1280495871 71 3)))) (branch 1323292815 (branch 1323060607 (branch 1312964605 3 (branch 1312964607 5 3)) (branch 1323133803 11 (branch 1323292807 3 9649))) (branch 1323302911 (branch 1323299125 3 (branch 1323302895 5 3)) (branch 1714454463 (branch 1658994267 7 3) (branch 1714454527 3 827)))))) (branch 2226793951 (branch 2130690175 (branch 2063341551 (branch 1806843871 (branch 1806841855 5 (branch 1806843855 5 3)) (branch 1806843901 7 (branch 1806843903 1277 3))) (branch 2079588351 (branch 2078015487 3 (branch 2079586047 3 3)) (branch 2130316287 (branch 2130316255 3 5) (branch 2130690111 3 3)))) (branch 2147466751 (branch 2147090367 (branch 2130700335 5 (branch 2130706431 3 3)) (branch 2147090431 3 (branch 2147209215 7247 3))) (branch 2147467263 (branch 2147467227 31 (branch 2147467231 3 7)) (branch 2174407791 (branch 2147479423 3 17) (branch 2226791427 3 3))))) (branch 3613687711 (branch 2646585615 (branch 2625929215 (branch 2560991727 41227 (branch 2625929211 3 3)) (branch 2646121215 5 (branch 2646267607 3 4547))) (branch 2646605791 (branch 2646585631 3 (branch 2646598251 223 3)) (branch 3428909055 (branch 2646605823 23 3) (branch 3613683711 3 3)))) (branch 4159176703 (branch 3613687807 (branch 3613687743 23 (branch 3613687803 3 3)) (branch 4156030975 (branch 4126678561 17 23) (branch 4159172095 5 5))) (branch 4261380223 (branch 4260632511 11 (branch 4260632575 3 5)) (branch 4294180735 (branch 4261400671 23 11) (branch 4294180863 5 3)))))))) (branch 34359475711 (branch 10586342527 (branch 8253357123 (branch 5121983455 (branch 4294955007 (branch 4294934463 (branch 4294933503 37 (branch 4294934455 3 5)) (branch 4294934527 3 (branch 4294955005 13 5))) (branch 4294967295 (branch 4294958847 3 (branch 4294967293 3 9241)) (branch 4453582855 (branch 4348815583 3 7) (branch 4453587903 5 3)))) (branch 5293171263 (branch 5292535215 (branch 5251858423 5 (branch 5292242431 7 7)) (branch 5293170001 3 (branch 5293171231 7 179))) (branch 5293211647 (branch 5293196503 3 (branch 5293211583 7 3)) (branch 7227375607 (branch 7227375423 17 3) (branch 7227375615 1291 3))))) (branch 8589869055 (branch 8522760447 (branch 8318344191 (branch 8253366205 3 (branch 8253366207 5 3)) (branch 8318353407 3 (branch 8521265023 3 191))) (branch 8588836863 (branch 8588361471 3 (branch 8588361727 3 11)) (branch 8589868911 (branch 8589867007 3 43) (branch 8589868927 3 761)))) (branch 8697631167 (branch 8589917695 (branch 8589910011 3 (branch 8589910015 3 5)) (branch 8589934587 5 (branch 8589934591 3 7))) (branch 10251709345 (branch 8907165711 3 (branch 8907175807 3 2833)) (branch 10584484863 (branch 10503716847 5 3) (branch 10586342463 3 3)))))) (branch 17814331423 (branch 16506732415 (branch 14454750847 (branch 10586423295 (branch 10586393007 17 (branch 10586423167 3 1879)) (branch 14454734845 3 (branch 14454734847 5 3))) (branch 14454751215 (branch 14454750973 46663 (branch 14454750975 13 3)) (branch 16506714247 (branch 14454751231 3 107) (branch 16506732411 17 3)))) (branch 17179737823 (branch 17045520895 (branch 16636688383 5 (branch 17042530047 7 3)) (branch 17176722943 5 (branch 17176723455 23 3))) (branch 17179820023 (branch 17179737855 59 (branch 17179738111 3 61)) (branch 17179869175 (branch 17179820031 29 3) (branch 17179869183 5 3))))) (branch 28909501951 (branch 21172786015 (branch 21168969727 (branch 20503418691 7 (branch 21007433695 3 5)) (branch 21172684927 127 (branch 21172685055 36389 3))) (branch 28904176213 (branch 21172846335 5 (branch 21172846591 3 13)) (branch 28909469695 (branch 28909469691 11 3) (branch 28909501947 5 3)))) (branch 33273376767 (branch 33013428495 (branch 28909502431 11 (branch 28909502463 167 3)) (branch 33013464823 3 (branch 33013464831 17 3))) (branch 34353348625 (branch 34085060095 3 (branch 34091041791 5 3)) (branch 34353446911 (branch 34353445887 5 3) (branch 34359475647 7 3))))))) (branch 274875805695 (branch 68718951423 (branch 57818939383 (branch 35628662847 (branch 34359640063 (branch 34359476223 11 (branch 34359640047 3 3)) (branch 34359738351 7 (branch 34359738367 3 31))) (branch 42345370111 (branch 42014867391 3 (branch 42337939455 3 3)) (branch 42345693183 (branch 42345572031 11 3) (branch 57808352427 3 3)))) (branch 66026929647 (branch 57819003903 (branch 57818939391 50147 (branch 57819003895 3 5)) (branch 57819004863 3 (branch 57819004927 3 223))) (branch 68706697251 (branch 66026929663 3 (branch 66546753535 17 5)) (branch 68706893823 (branch 68706891775 3 5) (branch 68718951295 3 5))))) (branch 137413783551 (branch 84675878911 (branch 68719476703 (branch 68719280095 3 (branch 68719280127 5 3)) (branch 68719476735 17 (branch 71257325695 3 5))) (branch 115616704855 (branch 84690738961 13 (branch 84691386367 29 7)) (branch 115638007791 (branch 115637878783 5 7) (branch 133093507071 3 3)))) (branch 231275757535 (branch 137438560255 (branch 137437902591 3 (branch 137438560191 3 3)) (branch 137438953407 5 (branch 137438953471 3 223))) (branch 266187014143 (branch 231276015583 5 (branch 264107718655 47 5)) (branch 274827575295 (branch 274827567103 23 677) (branch 274875805183 3 7)))))) (branch 1099511627263 (branch 549751611391 (branch 338703515647 (branch 274877906815 (branch 274877120383 3 (branch 274877120511 1511 3)) (branch 274877906943 5 (branch 325492129827 3 3))) (branch 462551515071 (branch 338762955847 7 (branch 338765545471 431 823)) (branch 549655150591 (branch 528215437311 3 3) (branch 549751610367 18719 3)))) (branch 677525911695 (branch 549755813887 (branch 549754240767 18583 (branch 549755813631 3 3)) (branch 650984259655 7 (branch 677407031295 5 3))) (branch 1056430874623 (branch 677531090943 3 (branch 925103030143 3 233)) (branch 1099503222783 (branch 1099310301183 297601 3) (branch 1099508481535 3 5))))) (branch 2603937038623 (branch 1850206060287 (branch 1354814062591 (branch 1099511627775 7 (branch 1301968519311 3 3)) (branch 1355051823391 11 (branch 1355062181887 7 17))) (branch 2198620602367 (branch 2112861749247 3 (branch 2198603795461 3 107)) (branch 2199023254527 (branch 2199016963071 7 3) (branch 2199023255551 3 13367)))) (branch 4224949745413 (branch 2710116608785 (branch 2709628125183 79 (branch 2710103646783 3 3)) (branch 2710124363775 (branch 2710124362513 5 47) (branch 3700412120575 3 5))) (branch 4398012891133 (branch 4225723498495 23917 (branch 4397241204735 5 3)) (branch 4398046509055 (branch 4398033926143 4421 11) (branch 4398046511103 5 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%4194303
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 2305843009213693950
  let w1 : ℕ := 53808486120213130279697520050
  let w2 : ℕ := 101412827781409042953011470934421
  let w3 : ℕ := 178263875684510432881925356082
  let w4 : ℕ := 106469341759780510488634617712
  let w5 : ℕ := 112669322547122981490320461838992
  let w6 : ℕ := 8228679748517706276303617625648
  let w7 : ℕ := 20286124708599206022385489104170
  let w8 : ℕ := 2596475286622014875841085487422540
  let w9 : ℕ := 269183527472582094454891287325066
  let w10 : ℕ := 13226277735804004384794444302604634
  let w11 : ℕ := 753318793160336800096857129467
  let w12 : ℕ := 27043264923104703563791791050683
  let w13 : ℕ := 7669441927740458303714968572
  let w14 : ℕ := 345561350265753331318476225418
  let w15 : ℕ := 237115674311221551685308730951250
  let w16 : ℕ := 2057185619773660711379863164908
  let w17 : ℕ := 418892072054919152458390241820766
  let w18 : ℕ := 27609024858056840893674407388
  let w19 : ℕ := 31619566320859845115525748743
  let w20 : ℕ := 21818167160206446809199933693
  let w21 : ℕ := 41355110903361772424946980174
  let w22 : ℕ := 20301557700552642275229152638
  let w23 : ℕ := 41229570183960665957544974936
  let w24 : ℕ := 16842028007022170264138459666
  let w25 : ℕ := 13007238538975500017103124897022611
  let w26 : ℕ := 43303166328243364658236040930
  let w27 : ℕ := 20247735357334977903725108681
  let w28 : ℕ := 384064793181665360383717435821873
  let w29 : ℕ := 15215801402460760885561202750
  let w30 : ℕ := 34214365631309688283906994346
  let w31 : ℕ := 28397417789132569024896187783485
  let w32 : ℕ := 11597237190566143187030571844
  let w33 : ℕ := 1074177141762666098791286719469
  let w34 : ℕ := 31710064723931169145071600615
  let w35 : ℕ := 164921420501593788331010811530931
  let w36 : ℕ := 12955738388937047267500808992
  let w37 : ℕ := 20264017648768412289915684649
  let w38 : ℕ := 16378205842357181477247029277585
  let w39 : ℕ := 397954472944900760946653460535
  let w40 : ℕ := 25107698971749981717329475947
  let w41 : ℕ := 28345596073841850450053840636
  let w42 : ℕ := 129497444636870851915862543087
  let w43 : ℕ := 23444393763454316273831484251
  let w44 : ℕ := 63290280090425655071833861281
  let w45 : ℕ := 7673845780328466809074056352
  let w46 : ℕ := 368277336967889555948343918760248
  let w47 : ℕ := 71978918830447927642965079134
  let w48 : ℕ := 18199602950570918032707881791
  let w49 : ℕ := 10594720508308240690006251222458
  let w50 : ℕ := 57689556118175082468041626572
  let w51 : ℕ := 745881584167417694427790860519204
  let w52 : ℕ := 57769999144630091503778230375
  let w53 : ℕ := 599965000147475025001217504434
  let w54 : ℕ := 522481642978896149992667692488755
  let w55 : ℕ := 58853097360653343431210806454
  let w56 : ℕ := 32263427269404441911881550996559720
  let w57 : ℕ := 101471779936751584766389483195238
  let w58 : ℕ := 14395248085484953754299975990
  let w59 : ℕ := 34294808657079908954402231040
  let w60 : ℕ := 299068957624242242134626141724
  let w61 : ℕ := 5344511373906477410115904906301577
  let w62 : ℕ := 101493606067325998741587243186
  let w63 : ℕ := 93108121642044091072873932229
  let w64 : ℕ := 9426626597621432308254601568833958
  let w65 : ℕ := 43610300679440690821853213095068
  let w66 : ℕ := 2507041256661517794150981165794
  let w67 : ℕ := 2822409307225082536429667169289204
  let w68 : ℕ := 28426039101437722211288315479
  let w69 : ℕ := 252862774836017805689353990509738
  let w70 : ℕ := 8628103279027212254113637567
  let w71 : ℕ := 15958699340389845007504429433652
  let w72 : ℕ := 31943687478321049611818988979352
  let w73 : ℕ := 1496804691582371335413788268204
  let w74 : ℕ := 234721105285842283904411535956
  let w75 : ℕ := 168685386404452208063051156472736
  let w76 : ℕ := 1034160888035382909973117740081109
  let w77 : ℕ := 562553405535459337933694624024852
  let w78 : ℕ := 15230469039815360321910431848
  let w79 : ℕ := 113082986017738453535247582466467
  let w80 : ℕ := 1511845874212767969659461539
  let w81 : ℕ := 153395668599924205839153222594721
  let w82 : ℕ := 14584224011614258249776483253729
  let w83 : ℕ := 274550657156517779650675823940
  let w84 : ℕ := 26431561441782282010430996004711
  let w85 : ℕ := 880699222492228933466812483382
  let w86 : ℕ := 66158858688094679430960510453179
  let w87 : ℕ := 38450764839912681106173239042732
  let w88 : ℕ := 26603436924750586770915738251910
  let w89 : ℕ := 621160033193712937194304097462
  let w90 : ℕ := 831435325055863873725171359396997
  let w91 : ℕ := 1617327003683202613443923456647726
  let w92 : ℕ := 76710243408071807139563590682
  let w93 : ℕ := 146686003206158979931409293926
  let w94 : ℕ := 103119832627790090495864850876
  let w95 : ℕ := 12318296549448910963020320737634
  let w96 : ℕ := 57103742119847536143795822650
  let w97 : ℕ := 43739208171577626227079760802
  let w98 : ℕ := 505096107026054638380004903934
  let w99 : ℕ := 286351689621138243358851364411
  let w100 : ℕ := 210152954699150540413691710197
  let w101 : ℕ := 133465707839658887220878604209651
  let w102 : ℕ := 1199435476777622148263884008
  let w103 : ℕ := 58990229602449471888455120884537
  let w104 : ℕ := 120439832008685760182256966633395
  let w105 : ℕ := 58380515873561539857468089128278
  let w106 : ℕ := 432692367722428817632618386793450
  let w107 : ℕ := 1351166745079913229886164725247
  let w108 : ℕ := 13521712923070810754975254200588
  let w109 : ℕ := 485827364011722797208424098851
  let w110 : ℕ := 6338301382155062435152289454735
  let w111 : ℕ := 4355990737822782386926847283728
  let w112 : ℕ := 33244044586544087200567630925654
  let w113 : ℕ := 2503908370254320588916999750772
  let w114 : ℕ := 188736336661916193764209125723200
  let w115 : ℕ := 3159744523051066118163433161224669
  let w116 : ℕ := 218212856517808962898265800391
  let w117 : ℕ := 845106860923600946693433633216
  let w118 : ℕ := 43152950740470080387652130991
  let w119 : ℕ := 3549747727657112521915842808146882
  let w120 : ℕ := 2418410841939688910888566828
  let w121 : ℕ := 245491076865023952873023567496
  let w122 : ℕ := 76479995370268094696125076654046
  let w123 : ℕ := 5511864878368332561975788108655
  let w124 : ℕ := 70300224561448062054861313573278
  let w125 : ℕ := 224361874303105765211573213133
  let w126 : ℕ := 403818390113180318749057965363
  let w127 : ℕ := 2946040144763763157121982662497453
  let w128 : ℕ := 4877231645943343904871634514197
  let w129 : ℕ := 22285509306472371471907498930
  let w130 : ℕ := 191042900657000691935289415760070
  let w131 : ℕ := 14775080883291048988633427754
  let w132 : ℕ := 9493188275511563855142204120
  let w133 : ℕ := 2018309308969302955312779626916
  let w134 : ℕ := 2080696864245920561709492073508527
  let w135 : ℕ := 6448527865241684766877799606431205
  let w136 : ℕ := 56972019968018081887814489529325
  let w137 : ℕ := 98550169739934962696315837406
  let w138 : ℕ := 5203173854660445319704805997519354
  let w139 : ℕ := 1549985956582056473574267025023322
  let w140 : ℕ := 198478509733214890657442381901
  let w141 : ℕ := 26775988359666069162930386607454
  let w142 : ℕ := 178533332443654033524211472872376
  let w143 : ℕ := 12758037152104771425591429492792750
  let w144 : ℕ := 16416739746098382756283650997
  let w145 : ℕ := 14191839399648599832986993250969
  let w146 : ℕ := 120531015310869349003366179109707
  let w147 : ℕ := 2172613198372723927849290720959
  let w148 : ℕ := 3407642911158275926506604346100
  let w149 : ℕ := 1755839591696029704294683992064
  let w150 : ℕ := 1159171631086140022324065750313035
  let w151 : ℕ := 3302574034395314852292409969687809
  let w152 : ℕ := 4998932981657027322485240073254883
  let w153 : ℕ := 97626955881099085582329095181537
  let w154 : ℕ := 10715698600901842624533533007881099
  let w155 : ℕ := 649116964274299081661562579689115
  let w156 : ℕ := 109945399528768795699681441204
  let w157 : ℕ := 4439902504209532547702274012
  let w158 : ℕ := 44417495568095785877438118207669
  let w159 : ℕ := 53789446624594774149025923878341
  let w160 : ℕ := 1417294138707271208318644338196
  let w161 : ℕ := 29078992216795288280924167444177766
  let w162 : ℕ := 2474120889832739077642577249489
  let w163 : ℕ := 935780018207649053208229701298743
  let w164 : ℕ := 293708052981479779628460867982712
  let w165 : ℕ := 5392405662413451817053984017364482
  let w166 : ℕ := 55852319818771772458590786301879
  let w167 : ℕ := 12053100890689501971844428754684
  let w168 : ℕ := 514262325795316143207551163821271
  let w169 : ℕ := 514265823196410364905293705488082
  let w170 : ℕ := 111267437819659466460191888123
  let w171 : ℕ := 55076355396895345148149714980
  let w172 : ℕ := 79243276877594227969043303929
  let w173 : ℕ := 436306711331366071245997363308899
  let w174 : ℕ := 13656223656778813597145043314458512
  let w175 : ℕ := 41545982319645128315389038509163586
  let w176 : ℕ := 141484176590228605491546986837638
  let w177 : ℕ := 422553537372592262416700314020
  let w178 : ℕ := 3350719973671582464559967883181133
  (branch 2276149 (branch 988540 (branch 547492 (branch 315514 (branch 86710 (branch 16330 (branch 10396 (offerAt 6601 ⟨2147483647,31192571257,w0,w20,[(631,w20),(16381,w20),(1048573,w20),(8123383,w20),(33292033,w20),(56463871,w1)]⟩) (offerAt 10396 ⟨903421951,11797018033,2147483646,w50,[(127,117156425729094285186473322853),(631,w50),(110281,w50),(1048573,w3),(8123383,68376640087488857165880331713),(33548287,w50),(67108351,w50)]⟩)) (branch 49795 (offerAt 16330 ⟨63463,912430,131070,w51,[(127,w51),(631,w51),(823,w51),(7933,w51),(8191,w8),(34303,w139)]⟩) (offerAt 49795 ⟨342845940,16456605217,2147483646,w21,[(631,w21),(524221,w21),(4194271,w21),(16777183,w21),(26788351,w140),(135900487,w21)]⟩))) (branch 182275 (branch 179170 (offerAt 86710 ⟨2147483647,33522784009,w0,w22,[(127,w4),(16381,w22),(8123383,w23),(56463871,w1),(82706431,w22),(536866807,w22),(2147477503,w22),(2147483647,w22)]⟩) (offerAt 179170 ⟨1048573,25416979,2147483646,w141,[(103,w104),(127,w5),(631,w141),(2143,w104),(7927,w5),(16381,w141),(131071,w2),(524287,w12)]⟩)) (branch 191797 (offerAt 182275 ⟨2147483647,40408716430,w0,w24,[(631,w24),(8123383,w24),(56463871,w1),(66572383,w24),(67108351,w24),(2147477503,w24)]⟩) (offerAt 191797 ⟨536866807,11780591032,2147483646,w52,[(127,117116204215866780668605020951),(16381,w52),(1048573,w3),(8123383,68416861600716361683748633614),(56463871,w52),(67108351,w52),(82706431,w52)]⟩)))) (branch 407077 (branch 357949 (branch 347875 (offerAt 315514 ⟨1015423,11657395,2147483646,w105,[(631,w105),(823,w9),(7933,w105),(16381,w105),(68071,w142),(524287,w106)]⟩) (offerAt 347875 ⟨33554167,1134340726,2147483646,w53,[(631,w6),(2143,2095243800974422497258286333891),(7927,2912572939534218680575713167653),(52321,w53),(524221,w53),(4194271,w53),(16777183,w53)]⟩)) (branch 381064 (offerAt 357949 ⟨131071,1302562,524286,w54,[(127,w54),(631,w54),(823,w54),(8191,w8),(34303,w139),(63463,w54)]⟩) (offerAt 381064 ⟨4126683103,88737191083,w0,w13,[(631,w13),(16381,w13),(882247,w55),(1048573,w13),(67108351,w13),(128958847,w13),(2147483647,w13)]⟩))) (branch 535417 (branch 412942 (offerAt 407077 ⟨7927,53344,8190,w143,[(67,w10),(103,w56),(127,w25),(631,w143),(991,w143)]⟩) (offerAt 412942 ⟨524287,6706936,2147483646,w57,[(127,w5),(631,w57),(2143,w57),(7927,w5),(16381,w57),(210943,w57)]⟩)) (branch 540247 (offerAt 535417 ⟨903421951,15716281084,2147483646,w26,[(110281,w26),(1048573,w3),(8123383,w26),(33548287,w26),(67108351,w26),(656482303,w26)]⟩) (offerAt 540247 ⟨2147483647,47277040993,w0,w58,[(127,w4),(631,w27),(8123383,38303326548035653882832408590),(33548287,w58),(536866807,w58),(903421951,w58),(2147477503,w58)]⟩))))) (branch 737725 (branch 612352 (branch 586477 (branch 565294 (offerAt 547492 ⟨131071,1772005,524286,w28,[(631,w28),(2143,w28),(7927,w28),(8191,w8),(26161,w28),(131071,w28)]⟩) (offerAt 565294 ⟨2147483647,44727498463,w0,w29,[(631,w29),(16381,w29),(8123383,w29),(33292033,w29),(56463871,w1),(2147477503,w29)]⟩)) (branch 598138 (offerAt 586477 ⟨2147477503,19844540923,2147483646,w59,[(127,w4),(16381,w59),(1048573,w59),(8123383,w23),(56463871,w1),(82706431,w59),(536866807,w59)]⟩) (offerAt 598138 ⟨2147477503,19891198369,2147483646,w30,[(127,w4),(631,w30),(110281,w30),(1048573,w30),(8123383,w23),(33548287,w30),(536866807,w30)]⟩))) (branch 705916 (branch 654649 (offerAt 612352 ⟨128958847,2275611415,2147483646,w60,[(127,w14),(631,2080431816094416255971788206755),(7933,w60),(16381,w60),(131071,2033939423452905166787938123061),(882247,w60),(1048573,w60)]⟩) (offerAt 654649 ⟨2147483647,41455535287,w0,w144,[(127,w4),(631,w27),(131071,20543050315532283567084867813),(8123383,37250917093625417978423637686),(33548287,w144),(56463871,w1),(2147477503,w144)]⟩)) (branch 711160 (offerAt 705916 ⟨1048573,23965726,2147483646,w31,[(631,w31),(2143,w31),(7927,w31),(52321,w15),(131071,w2),(262111,w31),(524287,w31)]⟩) (offerAt 711160 ⟨26788351,503686711,2147483646,w107,[(631,w6),(2143,2470844673440641599700759944297),(7927,2536972067067999578133239557246),(52321,w107),(524221,w107),(524287,w107),(4194271,w108)]⟩)))) (branch 834187 (branch 767395 (branch 762772 (offerAt 737725 ⟨8191,127339,131070,w61,[(67,w10),(127,w61),(631,w61),(823,w61),(3967,w61)]⟩) (offerAt 762772 ⟨82706431,1400836561,2147483646,w109,[(631,w16),(110281,w11),(131071,w16),(1048573,w109),(8123383,w109),(66572383,w109)]⟩)) (branch 783403 (offerAt 767395 ⟨139697783,6705493678,2147483646,w62,[(16381,w62),(110281,w11),(1048573,w3),(8123383,w62),(33292033,w62),(82706431,w62)]⟩) (offerAt 783403 ⟨135359303,7309402465,2147483646,w63,[(127,w4),(110281,w11),(131071,w63),(1048573,w3),(8123383,w63),(33548287,w63),(82706431,w63)]⟩))) (branch 930856 (branch 851713 (offerAt 834187 ⟨1048573,47954653,2147483646,w145,[(127,w145),(631,w145),(16381,w7),(110281,w146),(131071,w2),(524287,w12),(1015423,w166)]⟩) (offerAt 851713 ⟨33292033,313247077,2147483646,w147,[(127,w148),(631,w6),(16381,w7),(110281,w167),(131071,w110),(1015423,w147),(1048573,w147)]⟩)) (branch 939067 (offerAt 930856 ⟨2147483647,58683350410,w0,w32,[(631,w32),(131071,w32),(33548287,w32),(56463871,w1),(2063339281,w32),(2147477503,w32)]⟩) (offerAt 939067 ⟨7873,72196,8190,w64,[(31,w64),(67,w10),(127,w64),(631,w64),(823,w64)]⟩)))))) (branch 1546750 (branch 1230937 (branch 1114603 (branch 1062853 (branch 1026352 (offerAt 988540 ⟨524287,15605596,2147483646,w65,[(127,w65),(631,w65),(16381,w65),(63463,w65),(441127,w168)]⟩) (offerAt 1026352 ⟨6697087,156236497,2147483646,w111,[(631,w6),(2143,w111),(7927,w111),(52321,25405249238442406376414603003531),(131071,w110),(524221,w111),(524287,w12)]⟩)) (branch 1088383 (offerAt 1062853 ⟨33554167,633568438,2147483646,w33,[(631,w6),(1048573,w33),(1765831,w33),(2013457,w33),(4194271,w33),(33548287,w33)]⟩) (offerAt 1088383 ⟨524287,20471779,2147483646,w112,[(127,w5),(2143,w112),(7927,w5),(16381,w112),(131071,w2),(519943,w112)]⟩))) (branch 1202026 (branch 1187605 (offerAt 1114603 ⟨16777183,271461322,2147483646,w66,[(127,w148),(2143,w66),(7927,w66),(16381,w7),(519943,w66),(524287,w66),(4194271,w108)]⟩) (offerAt 1187605 ⟨16381,241129,131070,w67,[(103,w25),(127,w25),(631,w67),(991,w67),(2143,w67),(8191,w67)]⟩)) (branch 1227280 (offerAt 1202026 ⟨2147477503,21462104848,2147483646,w34,[(16381,w34),(1048573,w34),(56463871,w1),(82706431,w34),(536866807,w34),(2063339281,w34)]⟩) (offerAt 1227280 ⟨441127,4126600,524286,w35,[(67,w35),(127,w35),(631,w35),(823,w9),(7933,w17),(16381,w35),(131071,w35)]⟩)))) (branch 1436971 (branch 1271509 (branch 1254535 (offerAt 1230937 ⟨16777183,387600745,2147483646,w149,[(127,w148),(2143,w113),(7927,w113),(16381,w7),(519943,w149),(4194271,w108),(16777183,w149)]⟩) (offerAt 1254535 ⟨131071,3605902,524286,w114,[(127,w114),(631,w114),(7933,w17),(16381,w114),(110281,w169)]⟩)) (branch 1319740 (offerAt 1271509 ⟨63463,587113,131070,w150,[(67,5360951701494249555546407315732714),(127,4636914261819805089424072830777052),(631,w150),(823,1883209070760584488446400235268697),(7933,w150),(8191,w8)]⟩) (offerAt 1319740 ⟨8191,206071,131070,w151,[(67,w10),(127,w152),(631,w151),(823,w151),(7933,7149127153050323661293143507687354)]⟩))) (branch 1485823 (branch 1480372 (offerAt 1436971 ⟨524287,6971074,2147483646,w153,[(631,w153),(823,w9),(7933,w17),(16381,w153),(68071,w142)]⟩) (offerAt 1480372 ⟨7927,63511,8190,w154,[(67,w10),(103,w56),(127,w25),(631,w154),(7927,w154)]⟩)) (branch 1544128 (offerAt 1485823 ⟨2147483647,23941595641,w0,w68,[(127,w4),(16381,w68),(8123383,w23),(56463871,w1),(82706431,w68),(536866807,w68),(2147477503,w68)]⟩) (offerAt 1544128 ⟨8191,215386,131070,w115,[(103,w56),(127,w25),(631,w115),(2143,w115),(7927,w115)]⟩))))) (branch 1854697 (branch 1620373 (branch 1577800 (branch 1551442 (offerAt 1546750 ⟨262111,2691439,524286,w69,[(631,w69),(2143,w69),(7927,w69),(8191,w155),(52321,w69)]⟩) (offerAt 1551442 ⟨2147477503,24650082259,2147483646,w18,[(1048573,w18),(8123383,w18),(33548287,w18),(67108351,w18),(656482303,w18),(903421951,w18)]⟩)) (branch 1604434 (offerAt 1577800 ⟨2147483647,78877675873,w0,w70,[(631,w70),(16381,w70),(882247,w55),(67108351,w70),(128958847,w156),(2147477503,w70)]⟩) (offerAt 1604434 ⟨1765831,42645376,2147483646,w71,[(103,w71),(127,w5),(631,w71),(2143,w71),(7927,w5),(16381,w7),(131071,w2),(1048573,w71)]⟩))) (branch 1822957 (branch 1711177 (offerAt 1620373 ⟨2147483647,52529984275,w0,w36,[(127,w4),(631,w27),(1048573,w36),(8123383,37583571699761700639432825091),(33548287,w36),(536866807,w36),(903421951,w36),(2147483647,w36)]⟩) (offerAt 1711177 ⟨2838587246,153283711342,w0,w157,[(631,5525941610257328045968179528),(131071,5777097592435897483245596701),(33548287,5190447564998299999578359614),(56463871,w1),(2063339281,6012645654028301648249742012),(2147477503,w157),(2147483647,w157)]⟩)) (branch 1845175 (offerAt 1822957 ⟨524287,21305140,2147483646,w72,[(631,w72),(2143,w72),(7927,w72),(52321,w15),(131071,w2),(524221,w72)]⟩) (offerAt 1845175 ⟨128958847,6116477086,2147483646,w170,[(127,w14),(631,w14),(7933,w116),(16381,w116),(882247,w170),(1048573,w3),(67108351,w117)]⟩)))) (branch 2061214 (branch 1938739 (branch 1886161 (offerAt 1854697 ⟨33548287,454678381,2147483646,w73,[(631,w6),(16381,w73),(1048573,w73),(1765831,w73),(2013457,w73),(4194271,w108)]⟩) (offerAt 1886161 ⟨375499749,15770989519,2147483646,w118,[(7933,w118),(882247,w55),(1048573,w3),(66572383,w118),(165411601,w118)]⟩)) (branch 1964890 (offerAt 1938739 ⟨257432282,12356749624,2147483646,w171,[(16381,w172),(131071,w172),(882247,w55),(1048573,w3),(82706431,w171),(128958847,w156)]⟩) (offerAt 1964890 ⟨2147483647,33584886553,w0,w37,[(127,w4),(631,w37),(1048573,w37),(8123383,w23),(33548287,w37),(536866807,w37),(903421951,w37)]⟩))) (branch 2128903 (branch 2124901 (offerAt 2061214 ⟨112927741,2899461184,2147483646,w74,[(631,w16),(131071,w16),(1048573,w74),(8123383,w74),(56463871,w74),(66572383,w74)]⟩) (offerAt 2124901 ⟨210943,4034521,524286,w75,[(103,w173),(127,w75),(631,w173),(2143,w75),(7927,w75),(16381,w75)]⟩)) (branch 2253034 (offerAt 2128903 ⟨26161,658084,131070,w76,[(103,2150857760909232080929456473400531),(127,w76),(631,w76),(2143,w76),(7927,w76),(8191,w8)]⟩) (offerAt 2253034 ⟨1048573,41553070,2147483646,w38,[(631,w38),(2143,w38),(7927,w38),(52321,w15),(131071,w2),(262111,w38),(1048573,w38)]⟩))))))) (branch 3026662 (branch 2717680 (branch 2532070 (branch 2433745 (branch 2368885 (branch 2315410 (offerAt 2276149 ⟨131071,1209778,524286,w77,[(631,w77),(2143,w77),(7927,w77),(8191,w8),(26161,w77)]⟩) (offerAt 2315410 ⟨2147483647,44684423839,w0,w78,[(631,w78),(16381,w78),(882247,w55),(1048573,w78),(67108351,w78),(128958847,w156)]⟩)) (branch 2369782 (offerAt 2368885 ⟨8191,191722,131070,w119,[(127,w119),(631,w119),(823,w119),(4153,w174),(8191,w175)]⟩) (offerAt 2369782 ⟨2147477503,21523531567,2147483646,w19,[(631,w19),(110281,w19),(1048573,w19),(33548287,w19),(536866807,w19),(2063339281,w19)]⟩))) (branch 2490532 (branch 2434987 (offerAt 2433745 ⟨524287,6018277,2147483646,w79,[(631,w79),(2143,w79),(7927,w79),(8191,w155),(52321,w15),(131071,w79)]⟩) (offerAt 2434987 ⟨9378225780,450154837507,w0,w80,[(131071,5777097592435897483245596701),(1048573,w80),(8123383,w80),(33548287,w80),(656482303,5399396103406974229478366440),(7227375487,w80)]⟩)) (branch 2490670 (offerAt 2490532 ⟨441127,4436662,524286,w81,[(127,w81),(631,w81),(7933,w17),(16381,w81),(131071,w81),(441127,w168)]⟩) (offerAt 2490670 ⟨5211294295,281409892000,w0,w120,[(631,5358194587627814022773269571),(33548287,5358194587627814022773269571),(536866807,w120),(903421951,5885303071616025435563748053),(2063339281,6012645654028301648249742012),(2147477503,w120),(2147483647,w120)]⟩)))) (branch 2583889 (branch 2560153 (branch 2548630 (offerAt 2532070 ⟨1015423,15321997,2147483646,w158,[(631,w158),(823,w9),(16381,w158),(68071,w142),(524287,w106),(1015423,w166)]⟩) (offerAt 2548630 ⟨82706431,2772258538,2147483646,w121,[(127,w14),(631,2107220756474025400602589493869),(110281,w11),(131071,2007150483073296022157136835947),(1048573,w121),(8123383,w121),(33548287,w121)]⟩)) (branch 2583613 (offerAt 2560153 ⟨1048573,46664446,2147483646,w82,[(127,w82),(631,w82),(7933,w82),(16381,w7),(110281,w146),(131071,w2),(1048573,w82)]⟩) (offerAt 2583613 ⟨112927741,1710157267,2147483646,w39,[(127,w39),(631,w16),(16381,w39),(131071,w16),(1048573,w39),(8123383,w39),(56463871,w39)]⟩))) (branch 2642125 (branch 2589064 (offerAt 2583889 ⟨82706431,2478831196,2147483646,w83,[(631,w83),(110281,w11),(1048573,w83),(8123383,w83),(66572383,w83),(67108351,w117)]⟩) (offerAt 2589064 ⟨524287,8898598,2147483646,w122,[(631,w122),(2143,w122),(7927,w122),(8191,w155),(52321,w15),(131071,w2),(524287,w106)]⟩)) (branch 2647162 (offerAt 2642125 ⟨1048573,25748185,2147483646,w84,[(67,152374382052267763352592645942075),(127,w84),(631,130593971128189447630501327733200),(823,w9),(16381,w84),(63463,w84),(1048573,w84)]⟩) (offerAt 2647162 ⟨33554167,772755007,2147483646,w85,[(631,w6),(2143,2235610912146799451491083823365),(7927,2772205828361841726342915678179),(524221,w85),(524287,w85),(4194271,w85),(26788351,w85)]⟩))))) (branch 2893975 (branch 2791165 (branch 2784403 (branch 2732170 (offerAt 2717680 ⟨4194271,123472681,2147483646,w123,[(127,6400871675804925284042638998961),(2143,w123),(7927,w123),(16381,w7),(131071,7227308179591655157219140345041),(519943,w123),(524287,w12)]⟩) (offerAt 2732170 ⟨524287,9680833,2147483646,w124,[(67,w176),(127,w124),(631,w176),(823,w9),(16381,w124),(63463,w124)]⟩)) (branch 2786887 (offerAt 2784403 ⟨524287,10286827,2147483646,w86,[(127,w5),(631,w86),(2143,w86),(7927,w5),(16381,w86),(210943,w86),(524287,w106)]⟩) (offerAt 2786887 ⟨2147483647,27105818602,w0,w40,[(16381,w40),(56463871,w1),(82706431,w40),(536866807,w40),(2063339281,w40),(2147477503,w40)]⟩))) (branch 2870791 (branch 2852230 (offerAt 2791165 ⟨524287,12652384,2147483646,w159,[(103,w104),(127,w5),(631,w159),(2143,w104),(7927,w5),(16381,w159),(131071,w2)]⟩) (offerAt 2852230 ⟨1048573,17699641,2147483646,w87,[(67,146364780353202563804721524423065),(127,w87),(631,136603572827254647178372449252211),(823,w9),(16381,w87),(63463,w87),(524287,w87)]⟩)) (branch 2882038 (offerAt 2870791 ⟨135900487,3033335035,2147483646,w125,[(631,w160),(2143,w126),(7927,w160),(52321,w125),(524221,w125),(16777183,w125),(33554167,w177)]⟩) (offerAt 2882038 ⟨1048573,25581835,2147483646,w88,[(127,w88),(631,w88),(7933,w88),(16381,w88),(110281,w146),(131071,w2),(524287,w12)]⟩)))) (branch 2956696 (branch 2909155 (branch 2908258 (offerAt 2893975 ⟨67108351,1095635098,2147483646,w89,[(127,w89),(631,w6),(16381,w89),(110281,w11),(131071,w16),(1048573,w89),(8123383,w89)]⟩) (offerAt 2908258 ⟨2147477503,24009540391,2147483646,w41,[(127,w4),(631,w41),(110281,w41),(8123383,w23),(33548287,w41),(536866807,w41),(2147477503,w41)]⟩)) (branch 2924059 (offerAt 2909155 ⟨16381,231010,131070,w127,[(67,w10),(127,w152),(631,w127),(823,w127),(3967,w178),(8191,w127)]⟩) (offerAt 2924059 ⟨160061983,5255429833,2147483646,w42,[(631,w42),(2143,w126),(7927,w42),(524221,w42),(4194271,w42),(16777183,w42),(26788351,w140)]⟩))) (branch 3002512 (branch 2984089 (offerAt 2956696 ⟨4194271,139539145,2147483646,w128,[(631,w6),(16381,w7),(131071,w110),(1048573,w128),(1765831,w128),(2013457,w128)]⟩) (offerAt 2984089 ⟨68071,818542,131070,w90,[(631,w90),(823,w90),(8191,w8),(63463,w90),(68071,w90)]⟩)) (branch 3011344 (offerAt 3002512 ⟨26161,420796,131070,w91,[(631,w91),(991,w91),(2143,w91),(16381,w91),(26161,13007487129269054984725862180109205)]⟩) (offerAt 3011344 ⟨536866807,8871888598,2147483646,w92,[(110281,w11),(1048573,w3),(8123383,w92),(66572383,w92),(82706431,w92),(536866807,w92)]⟩)))))) (branch 3437764 (branch 3209029 (branch 3147343 (branch 3073858 (branch 3055573 (offerAt 3026662 ⟨2147483647,30538442020,w0,w129,[(127,w4),(631,w129),(131071,22458548121150581140805596655),(1048573,w129),(8123383,41143050776621561123095926073),(33548287,w129),(56463871,w1)]⟩) (offerAt 3055573 ⟨262111,3562366,524286,w130,[(631,w130),(2143,w130),(7927,w130),(52321,w15),(262111,730258848481341800026469581979626)]⟩)) (branch 3120778 (offerAt 3073858 ⟨128958847,4639602409,2147483646,w93,[(127,w93),(7933,w116),(16381,w116),(131071,w93),(882247,w93),(1048573,w3),(82706431,w93)]⟩) (offerAt 3120778 ⟨2147483647,46061658763,w0,w131,[(127,w4),(631,w27),(131071,19722220884128616683259756192),(1048573,w131),(8123383,36019672946519917652685970253),(33548287,w131),(56463871,w1),(2147483647,w131)]⟩))) (branch 3180877 (branch 3175702 (offerAt 3147343 ⟨536866807,6599746300,2147483646,w94,[(110281,w11),(1048573,w3),(8123383,w94),(66572383,w94),(67108351,w94),(82706431,w94)]⟩) (offerAt 3175702 ⟨2147483647,71689796314,w0,w132,[(127,w4),(631,w27),(131071,17081274580238874116514144375),(8123383,32058253490685303802567552528),(33548287,w132),(56463871,w1),(2147477503,w132),(2147483647,w132)]⟩)) (branch 3193918 (offerAt 3180877 ⟨2147483647,29028890263,w0,w43,[(631,w43),(1048573,w43),(8123383,w43),(56463871,w1),(66572383,w43),(67108351,w43)]⟩) (offerAt 3193918 ⟨224022264,10753068763,2147483646,w44,[(131071,w44),(1048573,w3),(8123383,w44),(56463871,w44),(66572383,w44),(82706431,w44)]⟩)))) (branch 3244633 (branch 3232489 (branch 3220966 (offerAt 3209029 ⟨1048573,55248283,2147483646,w95,[(127,w95),(631,w95),(7933,w95),(16381,w7),(131071,w2),(524287,w12),(882247,w95)]⟩) (offerAt 3220966 ⟨33292033,337195459,2147483646,w133,[(631,w6),(16381,w7),(110281,w167),(1015423,w133),(1048573,w133),(33292033,w133)]⟩)) (branch 3242425 (offerAt 3232489 ⟨248292517,11918040895,2147483646,w96,[(2143,w126),(524221,w96),(4194271,w96),(16777183,w96),(26788351,w140),(160061983,w96)]⟩) (offerAt 3242425 ⟨991,23404,8190,w161,[(31,171556535691401469517004298086383517),(67,211651308730800859347285367575125872),(103,w56),(127,w161),(631,w161)]⟩))) (branch 3391672 (branch 3350755 (offerAt 3244633 ⟨903421951,15559603438,2147483646,w97,[(127,124131599702393013306954255738),(631,w97),(1048573,w3),(8123383,61401466114190129045399398828),(33548287,w97),(67108351,w97),(903421951,w97)]⟩) (offerAt 3350755 ⟨82706431,1347396514,2147483646,w98,[(631,w160),(2143,2047809354413712303947680033641),(7927,2960007386094928873886319467903),(524221,w98),(524287,w98),(26788351,w98),(33554167,w98)]⟩)) (branch 3436522 (offerAt 3391672 ⟨16381,327085,131070,w134,[(67,w10),(127,w152),(631,w134),(823,w134),(3967,w178),(16381,w134)]⟩) (offerAt 3436522 ⟨2147483647,88686266746,w0,w45,[(127,w4),(631,w27),(8123383,34942625395457410410219448771),(33548287,w45),(536866807,w45),(903421951,w45),(2147477503,w45),(2147483647,w45)]⟩))))) (branch 3874534 (branch 3595360 (branch 3537055 (branch 3454324 (offerAt 3437764 ⟨8191,105538,131070,w135,[(127,w135),(631,w135),(823,w135),(4153,w174)]⟩) (offerAt 3454324 ⟨131071,1847968,524286,w46,[(127,w46),(631,w46),(823,w46),(8191,w8),(34303,w139),(63463,w46),(131071,w46)]⟩)) (branch 3586942 (offerAt 3537055 ⟨175093635,9455056354,2147483646,w47,[(2143,w126),(7927,w47),(52321,w47),(524221,w47),(16777183,w47),(33554167,w177),(82706431,w47)]⟩) (offerAt 3586942 ⟨112927741,2376674413,2147483646,w99,[(127,w14),(631,2086790450095968255359675595412),(16381,w99),(131071,2027580789451353167400050734405),(1048573,w99),(8123383,w99),(112927741,w99)]⟩))) (branch 3662497 (branch 3600466 (offerAt 3595360 ⟨112927741,3238425721,2147483646,w100,[(127,w14),(631,w14),(16381,w100),(1048573,w100),(8123383,w100),(56463871,w100),(67108351,w117)]⟩) (offerAt 3600466 ⟨6697087,275073355,2147483646,w162,[(631,w6),(2143,w113),(7927,w113),(131071,w110),(524221,w162),(524287,w12),(6697087,w162)]⟩)) (branch 3774553 (offerAt 3662497 ⟨2147483647,37394482489,w0,w48,[(631,w48),(131071,w48),(1048573,w48),(33548287,w48),(56463871,w1),(2063339281,w48)]⟩) (offerAt 3774553 ⟨68071,727270,131070,w163,[(67,2085452721981168668124129640569223),(127,1249719475867478717443877131106415),(631,w163),(823,1771513264321339003888482210761551),(8191,w8),(63463,w163)]⟩)))) (branch 3986728 (branch 3896476 (branch 3880744 (offerAt 3874534 ⟨131071,2317147,524286,w164,[(67,1488562048001043337211480373273975),(127,1010876903733914097676273888938855),(631,w164),(823,771393197248609019163667352317832),(7933,w17),(16381,w164)]⟩) (offerAt 3880744 ⟨272287,5099173,524286,w101,[(631,w101),(823,w9),(7933,w17),(16381,w101),(131071,w101),(272287,w101)]⟩)) (branch 3929182 (offerAt 3896476 ⟨524287,11945596,2147483646,w136,[(127,w136),(631,w136),(7933,w17),(16381,w136),(110281,w169),(131071,w2)]⟩) (offerAt 3929182 ⟨11820920948,567404205577,w0,w102,[(1048573,w102),(8123383,w102),(33548287,w102),(536866807,w102),(656482303,5399396103406974229478366440),(903421951,5885303071616025435563748053)]⟩))) (branch 4087123 (branch 4062904 (offerAt 3986728 ⟨524287,11536906,2147483646,w103,[(631,w103),(2143,w103),(7927,w103),(52321,w15),(131071,w2),(262111,w103)]⟩) (offerAt 4062904 ⟨127884615,6905769271,2147483646,w137,[(127,349520936275676105214635615571),(631,341601764255830557422316835265),(16381,w137),(1048573,w3),(8123383,w137),(67108351,w117),(112927741,w137)]⟩)) (branch 4145290 (offerAt 4087123 ⟨2013457,64236214,2147483646,w49,[(127,w49),(631,w49),(7927,w49),(16381,w7),(131071,w2),(1048573,w49),(1765831,w49)]⟩) (branch 4146394 (offerAt 4145290 ⟨8191,130798,131070,w138,[(103,w56),(127,w25),(631,w138),(991,w138),(2143,w138)]⟩) (offerAt 4146394 ⟨8191,126208,131070,w165,[(67,w10),(631,w165),(823,w165),(7873,6174504885527453010654131070179267),(8191,w175)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    20 start (by decide +kernel)
end OMA.Closed257Single.R0004

namespace OMA.Closed257Single.R0005
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨823,[31,67,313,823],0,2213413004795135826594512240640,1107732631494656364124991027965⟩
def frontier : List State := []
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 68027391 (branch 4194295 (branch 531583 (branch 131047 (branch 32763 (branch 15867 (branch 8305 (branch 5007 (branch 4095 3 (branch 4287 3 3)) (branch 6583 3 (branch 7935 29 3))) (branch 10015 (branch 8307 5 (branch 8575 3 5)) (branch 13167 5 (branch 15865 3 5)))) (branch 19405 (branch 16611 (branch 15871 3 (branch 16383 59 3)) (branch 16615 3 (branch 17151 5 3))) (branch 31731 (branch 20031 5 (branch 26335 3 5)) (branch 31743 (branch 31735 3 5) (branch 32761 3 181))))) (branch 68605 (branch 63471 (branch 40047 (branch 32767 3 (branch 33231 7 3)) (branch 51025 3 (branch 52671 5 3))) (branch 65535 (branch 65523 3 (branch 65527 3 7)) (branch 66445 3 (branch 66447 5 3)))) (branch 83883 (branch 80095 (branch 68607 5 (branch 80091 3 3)) (branch 80125 5 (branch 80127 5 3))) (branch 126925 (branch 102051 3 (branch 105343 3 7)) (branch 126973 (branch 126927 5 3) (branch 126975 7 3)))))) (branch 265791 (branch 204103 (branch 137215 (branch 132895 (branch 131055 7 (branch 132891 3 3)) (branch 132927 5 (branch 137211 3 3))) (branch 160255 (branch 160191 5 (branch 160251 3 3)) (branch 167763 5 (branch 167767 3 127)))) (branch 253885 (branch 220563 (branch 210687 53 (branch 220561 3 11)) (branch 253851 3 (branch 253855 3 5))) (branch 262095 (branch 253887 5 (branch 253947 3 3)) (branch 262143 (branch 262141 3 11) (branch 265783 3 7))))) (branch 441123 (branch 320383 (branch 274431 (branch 265851 3 (branch 265855 3 5)) (branch 320365 3 (branch 320367 5 3))) (branch 335535 (branch 320503 7 (branch 320511 79 3)) (branch 408207 3 (branch 421375 3 5)))) (branch 507903 (branch 507771 (branch 507703 3 (branch 507711 7 3)) (branch 507775 3 (branch 507895 5 5))) (branch 524283 (branch 515197 3 (branch 524191 677 19)) (branch 531567 (branch 531463 3 97) (branch 531577 3 71))))))) (branch 1764507 (branch 1048383 (branch 671053 (branch 620991 (branch 548607 (branch 531703 13 (branch 531711 197 3)) (branch 548847 3 (branch 548863 3 7))) (branch 640767 (branch 640731 3 (branch 640735 3 5)) (branch 641007 3 (branch 641023 3 137)))) (branch 1015543 (branch 842751 (branch 671055 353 (branch 816415 3 5)) (branch 882255 3 (branch 1015407 3 3))) (branch 1015801 (branch 1015551 211 (branch 1015791 3 3)) (branch 1015807 (branch 1015803 17 3) (branch 1030395 13 3))))) (branch 1097727 (branch 1063167 (branch 1062927 (branch 1048567 3 (branch 1048575 13 3)) (branch 1063135 3 (branch 1063155 5 3))) (branch 1097215 (branch 1063407 3 (branch 1063423 3 373)) (branch 1097691 5 (branch 1097695 3 5)))) (branch 1282047 (branch 1281471 (branch 1241425 3 (branch 1241983 5 29)) (branch 1281535 3 (branch 1282015 5 5))) (branch 1632831 (branch 1341517 3 (branch 1342107 1117 3)) (branch 1764495 (branch 1764493 3 37) (branch 1764505 3 5)))))) (branch 2562925 (branch 2097151 (branch 2031615 (branch 2031583 (branch 1764511 3 (branch 2031087 7 3)) (branch 2031603 1051 (branch 2031607 3 587))) (branch 2097135 (branch 2060791 3 (branch 2096767 17 233)) (branch 2097145 3 (branch 2097147 5 3)))) (branch 2194431 (branch 2126311 (branch 2125855 7 (branch 2126271 5 3)) (branch 2126815 11 (branch 2126847 5 3))) (branch 2195455 (branch 2195053 3 (branch 2195391 7 3)) (branch 2483341 (branch 2482851 5 3) (branch 2483967 7 3))))) (branch 3529011 (branch 2684215 (branch 2564095 (branch 2562927 5 (branch 2564031 3 3)) (branch 2683035 5 (branch 2683081 3 31))) (branch 3371005 (branch 2684221 5 (branch 2684223 67 3)) (branch 3371007 5 (branch 3528987 3 3)))) (branch 4063167 (branch 4062175 (branch 3529015 3 (branch 3529023 5 3)) (branch 4062205 5 (branch 4062207 5 3))) (branch 4063231 (branch 4063207 3 (branch 4063215 19 3)) (branch 4193535 (branch 4121583 1567 3) (branch 4194291 3 3)))))))) (branch 20503551 (branch 9931345 (branch 6742015 (branch 4966683 (branch 4388863 (branch 4252543 (branch 4194303 5 (branch 4251711 3 3)) (branch 4252623 59 (branch 4253631 3 3))) (branch 4390783 (branch 4390107 223 (branch 4390767 3 3)) (branch 4390911 83 (branch 4965703 3 79)))) (branch 5128191 (branch 5125855 (branch 4967935 3 (branch 5125851 5 3)) (branch 5125885 5 (branch 5125887 5 3))) (branch 5368443 (branch 5366071 3 (branch 5368431 271 3)) (branch 6531327 (branch 5368447 3 7) (branch 6742011 3 3))))) (branch 8126463 (branch 7058031 (branch 7057981 (branch 7054755 5 (branch 7057975 3 5)) (branch 7057983 7 (branch 7058023 3 7))) (branch 8124415 (branch 8124351 3 (branch 8124411 3 3)) (branch 8126335 5 (branch 8126415 5 3)))) (branch 8388607 (branch 8388543 (branch 8387071 3 (branch 8388541 7 7)) (branch 8388583 3 (branch 8388591 7 3))) (branch 8780215 (branch 8507257 47 (branch 8777727 11 3)) (branch 8781567 (branch 8781535 5 5) (branch 8781823 3 1973)))))) (branch 14116093 (branch 10736895 (branch 10251775 (branch 10251703 (branch 9931407 5 (branch 9935871 3 3)) (branch 10251711 7 (branch 10251771 3 3))) (branch 10256383 (branch 10254505 5 (branch 10256127 5 3)) (branch 10732143 59 (branch 10736887 3 7)))) (branch 13674841 (branch 13062655 (branch 13059361 3 (branch 13059363 7 3)) (branch 13484023 5 (branch 13484031 7 3))) (branch 14115963 (branch 13674843 491 (branch 14115951 3 3)) (branch 14116047 (branch 14115967 3 17) (branch 14116063 3 13))))) (branch 16777167 (branch 16252863 (branch 16252671 (branch 14116095 241 (branch 16248831 3 3)) (branch 16252803 3 (branch 16252831 3 7))) (branch 16774143 (branch 16252927 3 (branch 16486335 23 3)) (branch 16777083 3 (branch 16777087 3 71)))) (branch 17563513 (branch 17555455 (branch 16777215 3 (branch 17006847 3 3)) (branch 17563063 5 (branch 17563071 7 3))) (branch 19862815 (branch 17563647 11 (branch 19862691 3 3)) (branch 20503423 (branch 20503407 5 3) (branch 20503543 79 2357))))))) (branch 39725631 (branch 32497647 (branch 26968063 (branch 21473775 (branch 20512767 (branch 20509011 3 (branch 20512255 3 5)) (branch 21464287 3 (branch 21464521 13 13))) (branch 26118727 (branch 21473791 3 (branch 26118723 41 3)) (branch 26963125 1699 (branch 26968047 5 3)))) (branch 28232095 (branch 27349873 (branch 27349683 643 (branch 27349687 3 1901)) (branch 28231903 19 (branch 28231935 7 3))) (branch 28232191 (branch 28232127 5 (branch 28232187 3 3)) (branch 32497407 (branch 32497405 13 5) (branch 32497645 3 5))))) (branch 32972671 (branch 32505663 (branch 32505601 (branch 32497663 3 (branch 32505343 11 13)) (branch 32505603 23 (branch 32505607 3 29))) (branch 32505855 (branch 32505721 3 (branch 32505723 37 3)) (branch 32972665 3 (branch 32972667 5 3)))) (branch 34013695 (branch 33554365 (branch 33554175 353 (branch 33554335 3 5)) (branch 33554367 5 (branch 33554431 3 31))) (branch 35126143 (branch 35110911 5 (branch 35126127 3 3)) (branch 35127295 (branch 35127027 13 3) (branch 39725383 5 37)))))) (branch 56464383 (branch 53936095 (branch 42929043 (branch 41007087 (branch 41006815 3 (branch 41006847 5 3)) (branch 41024511 3 (branch 41025535 3 5))) (branch 52237447 (branch 42947551 3 (branch 42947583 569 3)) (branch 52237455 17 (branch 53926251 3 3)))) (branch 54699747 (branch 54699367 (branch 53936127 5 (branch 54699313 3 23)) (branch 54699375 97 (branch 54699685 3 5))) (branch 56463855 (branch 56463807 3 (branch 56463853 3 109)) (branch 56464255 (branch 56464191 3 3) (branch 56464375 5 5))))) (branch 65011525 (branch 65011203 (branch 64995291 (branch 64994811 3 (branch 64994815 3 5)) (branch 64995295 3 (branch 64995327 5 3))) (branch 65011327 (branch 65011207 3 (branch 65011215 89 3)) (branch 65011453 (branch 65011443 83 3) (branch 65011455 13 3)))) (branch 67096575 (branch 65945331 (branch 65011587 5 (branch 65011711 3 19)) (branch 65945335 3 (branch 67096573 5 397))) (branch 67108671 (branch 67108333 3 (branch 67108335 17 3)) (branch 67108735 (branch 67108731 3 3) (branch 67108863 5 3))))))))) (branch 1073545215 (branch 260046343 (branch 134193147 (branch 112927707 (branch 82051071 (branch 79450705 (branch 70252255 (branch 69034885 3 (branch 70221823 5 7)) (branch 70254457 5 (branch 70254591 7 3))) (branch 82013695 (branch 79450767 5 (branch 82013631 3 3)) (branch 82014175 5 (branch 82049023 5 7)))) (branch 107852503 (branch 85895167 (branch 85858087 3 (branch 85895103 7 3)) (branch 104474895 37 (branch 104474911 3 17))) (branch 109398627 (branch 107872191 11 (branch 107872255 3 5)) (branch 109399371 (branch 109398751 3 7) (branch 112927615 3 5))))) (branch 130022407 (branch 129966853 (branch 112928383 (branch 112927711 3 (branch 112927743 13 3)) (branch 112928511 571 (branch 112928751 3 3))) (branch 129990583 (branch 129989623 17 (branch 129989631 2239 3)) (branch 129990591 37 (branch 129990655 3 5)))) (branch 130022895 (branch 130022655 (branch 130022415 139 (branch 130022431 3 7)) (branch 130022887 3 (branch 130022893 23 7))) (branch 130023051 (branch 130022907 3 (branch 130022911 3 577)) (branch 130023423 (branch 130023175 3 5) (branch 131890663 3 523)))))) (branch 215744383 (branch 140504511 (branch 134217343 (branch 134216671 (branch 134193151 3 (branch 134216667 1381 3)) (branch 134216701 229 (branch 134216703 31 3))) (branch 134217727 (branch 134217463 13 (branch 134217471 19 3)) (branch 138069771 7 (branch 140443647 3 3)))) (branch 164098047 (branch 158902465 (branch 140508915 3 (branch 158901411 3 3)) (branch 164027391 5 (branch 164028351 3 3))) (branch 171790335 (branch 171716175 3 (branch 171790207 3 4547)) (branch 208949823 (branch 208948177 3 41) (branch 215705007 3 3))))) (branch 225857535 (branch 225855423 (branch 218798743 (branch 215744511 101 (branch 218797441 3 103)) (branch 225855231 5879 (branch 225855415 3 5))) (branch 225856767 (branch 225855483 3 (branch 225855487 3 11)) (branch 225857023 3 (branch 225857503 7 19)))) (branch 260044863 (branch 259981167 (branch 259933707 3 (branch 259979247 3 3)) (branch 259981311 3 (branch 260044815 3 3))) (branch 260045787 (branch 260045311 3 (branch 260045775 17 3)) (branch 260045823 (branch 260045815 3 5) (branch 260046103 3 19))))))) (branch 520091647 (branch 343580671 (branch 268435455 (branch 268433343 (branch 268386295 (branch 260046351 127 (branch 263661217 3 1051)) (branch 268386303 5 (branch 268433335 3 5))) (branch 268434687 (branch 268433403 3 (branch 268433407 3 11)) (branch 268434927 3 (branch 268434943 3 7)))) (branch 328054527 (branch 317802823 (branch 281009023 3 (branch 281018367 1051 3)) (branch 317804931 13 (branch 328054525 3 5))) (branch 328204285 (branch 328054783 3 (branch 328056703 7 13)) (branch 343432351 (branch 328204287 5 3) (branch 343580415 17 3))))) (branch 451713535 (branch 437594883 (branch 431410015 (branch 417896355 7 (branch 417899647 3 11)) (branch 431488767 5 (branch 431489023 3 7))) (branch 451710847 (branch 437597487 3 (branch 451710463 3 4691)) (branch 451710967 7 (branch 451710975 397 3)))) (branch 519958525 (branch 451715071 (branch 451714047 5 (branch 451715007 3 3)) (branch 519867415 15887 (branch 519958495 5 5))) (branch 520089727 (branch 519958527 5 (branch 519962335 3 5)) (branch 520091575 (branch 520091551 173 7) (branch 520091631 5 3)))))) (branch 656408575 (branch 536869375 (branch 527322435 (branch 520092703 (branch 520092207 37 (branch 520092687 3 3)) (branch 520093693 13 (branch 520093695 7 3))) (branch 536866671 (branch 536772591 3 (branch 536772607 3 7)) (branch 536866687 3 (branch 536866815 7 3)))) (branch 635605647 (branch 536870911 (branch 536869855 5 (branch 536869887 5 3)) (branch 562018047 233 (branch 562036735 3 5))) (branch 656109055 (branch 635609863 3 (branch 656109051 7 3)) (branch 656113407 (branch 656109567 5 3) (branch 656408571 3 3))))) (branch 903428095 (branch 862978047 (branch 862820031 (branch 686864703 5 (branch 687160831 3 7)) (branch 862976401 3 (branch 862977535 7 5))) (branch 903421695 (branch 875189767 3 (branch 875194975 17 5)) (branch 903421935 3 (branch 903427071 3 3)))) (branch 1040183151 (branch 1039917051 (branch 903430015 5 (branch 903430143 5 3)) (branch 1040179455 3 (branch 1040183103 3 3))) (branch 1040185407 (branch 1040184415 3 (branch 1040185375 5 5)) (branch 1040187391 (branch 1040187387 3 3) (branch 1054644871 79 7)))))))) (branch 8589869055 (branch 3613687743 (branch 2080366207 (branch 1312218103 (branch 1073739711 (branch 1073733615 (branch 1073733375 3 (branch 1073733613 3 29)) (branch 1073733631 3 (branch 1073738751 8941 3))) (branch 1124073471 (branch 1073739775 3 (branch 1073741823 5 3)) (branch 1271211295 3 (branch 1271219727 5 3)))) (branch 1750389951 (branch 1312226815 (branch 1312218111 7 (branch 1312219135 3 5)) (branch 1725956095 5 (branch 1750379535 5 3))) (branch 1806856191 (branch 1806843391 3 (branch 1806843871 41 7)) (branch 2080358353 (branch 1806860031 3 3) (branch 2080358911 607 67))))) (branch 2147479551 (branch 2147466685 (branch 2080370815 (branch 2080368831 19753 (branch 2080370751 3 3)) (branch 2080374775 5 (branch 2080374783 5 3))) (branch 2147467227 (branch 2147466687 5 (branch 2147466751 3 31)) (branch 2147467263 3 (branch 2147479423 3 17)))) (branch 2624438271 (branch 2542439455 (branch 2248142521 3 (branch 2248146943 23 7)) (branch 2624436207 5 (branch 2624436223 3 31))) (branch 3500759071 (branch 2624453631 3 (branch 3451912191 3 3)) (branch 3500779903 (branch 3500760001 3209 113) (branch 3613686783 53 3)))))) (branch 4294967295 (branch 4160749551 (branch 4160732415 (branch 3613712383 (branch 3613708285 3 (branch 3613708287 5 3)) (branch 3613720063 6197 (branch 4160716707 6737 3))) (branch 4160737663 (branch 4160732605 3 (branch 4160732607 5 3)) (branch 4160741503 43 (branch 4160741631 71 3)))) (branch 4294934455 (branch 4294933371 (branch 4160749567 3 (branch 4218579487 13 137)) (branch 4294933375 3 (branch 4294933503 5 3))) (branch 4294955007 (branch 4294934527 5 (branch 4294955005 13 5)) (branch 4294959103 (branch 4294958847 3 3) (branch 4294967293 59 9241))))) (branch 7227440127 (branch 6903824383 (branch 5248872415 (branch 4496293855 3 (branch 5084878911 5 3)) (branch 5248872447 5 (branch 5248907263 3 19))) (branch 7227373567 (branch 7001520003 113 (branch 7001559807 3 3)) (branch 7227416571 53 (branch 7227416575 3 5)))) (branch 8321483263 (branch 8321465211 (branch 8321433415 3 (branch 8321464831 5 50047)) (branch 8321465215 3 (branch 8321483007 5 3))) (branch 8437158975 (branch 8321499103 131 (branch 8321499135 19 3)) (branch 8589866751 (branch 8589866743 3 17) (branch 8589867007 3 43))))))) (branch 28909501951 (branch 16642930431 (branch 10497753087 (branch 8589934591 (branch 8589917695 (branch 8589910011 3 (branch 8589910015 3 5)) (branch 8589918207 5 (branch 8589934587 3 3))) (branch 10169757823 (branch 8992587711 7 (branch 10169690305 3 5)) (branch 10497744831 73 (branch 10497753085 3 5)))) (branch 14454750973 (branch 14003040007 (branch 10497814527 3 (branch 13807648767 3 3)) (branch 14003119615 11 (branch 14454747135 5 3))) (branch 14454833151 (branch 14454750975 13 (branch 14454833143 3 93319)) (branch 16642929663 (branch 14454880255 3 5) (branch 16642930423 3 7))))) (branch 17179835391 (branch 17179733487 (branch 16642998207 (branch 16642966015 3 (branch 16642966527 5 3)) (branch 16642998271 3 (branch 16874317951 227 59))) (branch 17179738111 (branch 17179733503 3 (branch 17179734015 17 3)) (branch 17179820023 61 (branch 17179820031 29 3)))) (branch 20995489663 (branch 17179869183 (branch 17179836415 3 (branch 17179869175 5 5)) (branch 17985175423 3 (branch 20339380611 281 3))) (branch 20995629055 (branch 20995506171 59 (branch 20995506175 3 5)) (branch 27615243217 (branch 26752209205 5 5) (branch 27615297535 146647 5)))))) (branch 68718936063 (branch 35970350847 (branch 34359467007 (branch 33285859327 (branch 28909666287 11 (branch 28909760511 3 3)) (branch 33285860847 7 (branch 33748635903 3 3))) (branch 34359672831 (branch 34359468031 3 (branch 34359670783 7 33773)) (branch 34359738351 3 (branch 34359738367 3 31)))) (branch 55230486435 (branch 41991012351 (branch 41990979327 3 (branch 41991012343 3 7)) (branch 53504418411 3 (branch 55230158881 3 347))) (branch 57819521023 (branch 55230595071 3 (branch 57819003903 3 3)) (branch 66571721695 (branch 66571718655 11 3) (branch 68718934015 5 5))))) (branch 133143437311 (branch 83981958655 (branch 68719476703 (branch 68719341567 3 (branch 68719345663 3 20897)) (branch 68719476735 17 (branch 71940701695 3 5))) (branch 110460317763 (branch 83982024687 5 (branch 107008836823 3 7)) (branch 110461190143 (branch 110460972871 3 193) (branch 115639042047 23 3)))) (branch 137438953471 (branch 137438683135 (branch 133143443391 59 (branch 137437868031 3 3)) (branch 137438691327 5 (branch 137438953407 3 3))) (branch 214017673647 (branch 143881403391 223 (branch 167964049375 3 5)) (branch 220921945743 (branch 220920635527 3 1031) (branch 220922380287 3 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%2097151
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 269183527472582094454891287325066
  let w1 : ℕ := 101412827781409042953011470934421
  let w2 : ℕ := 177026841620504199605639318315820
  let w3 : ℕ := 27043264923104703563791791050683
  let w4 : ℕ := 20286124708599206022385489104170
  let w5 : ℕ := 432692367722428817632618386793450
  let w6 : ℕ := 298734650468461244290555849806758
  let w7 : ℕ := 13521712923070810754975254200588
  let w8 : ℕ := 1549985956582056473574267025023322
  let w9 : ℕ := 223380928313664579727179185832995
  let w10 : ℕ := 6338301382155062435152289454735
  let w11 : ℕ := 514262325795316143207551163821271
  let w12 : ℕ := 41873686386008223844645656944856
  let w13 : ℕ := 514265823196410364905293705488082
  let w14 : ℕ := 11064176252224739530411219999016
  let w15 : ℕ := 2596475286622014875841085487422540
  let w16 : ℕ := 48211972365860597732522314213586
  let w17 : ℕ := 771393197248609019163667352317832
  let w18 : ℕ := 88475856005933045626097203770339
  let w19 : ℕ := 11324720386438474210668509060195778
  let w20 : ℕ := 1221090742020650993594584651058
  let w21 : ℕ := 40386697014545204604059387613
  let w22 : ℕ := 527171783852558252831588205182
  let w23 : ℕ := 6753803454650012113779095367819
  let w24 : ℕ := 269493786015651829710632353158
  let w25 : ℕ := 12053100890689501971844428754684
  let w26 : ℕ := 864600039944250260342134621954225
  let w27 : ℕ := 11963864809705331606550736885903
  let w28 : ℕ := 268567997411999339763125911037090
  let w29 : ℕ := 366858119375692706673891304356295
  let w30 : ℕ := 12457598110405448120035825832
  let w31 : ℕ := 1372273754994466606958338158328
  let w32 : ℕ := 129754434508818349235732176260789
  let w33 : ℕ := 1928482993151253836006305925665387
  let w34 : ℕ := 160004724179005080854475430705275
  let w35 : ℕ := 7369795053115541178164576385474
  let w36 : ℕ := 88558732756828528590224709820
  let w37 : ℕ := 3562166613007431448406823557916
  let w38 : ℕ := 31882624956360078825291213683
  let w39 : ℕ := 295609426911875474016752017429758
  let w40 : ℕ := 20246573632116291769134886115
  let w41 : ℕ := 1297640409678711184575495687788
  let w42 : ℕ := 392754121126359534030017996794518
  let w43 : ℕ := 285937872657308400743304402588925
  let w44 : ℕ := 24337064095362839784881936122
  let w45 : ℕ := 1644152596819754990272577627124
  let w46 : ℕ := 120531015310869349003366179109707
  let w47 : ℕ := 83747063605399126928243817136466
  let w48 : ℕ := 140486980818771677819938050177370
  let w49 : ℕ := 7425511272472862631612842702769
  let w50 : ℕ := 48068353961456938377834948398607
  let w51 : ℕ := 430558409825969045084287292657945
  let w52 : ℕ := 46973822682975751004679341997
  let w53 : ℕ := 801047153818228833180945084791
  let w54 : ℕ := 1744723409002157013345689174200
  let w55 : ℕ := 103135964650366257262665000311203
  let w56 : ℕ := 1399536995027172427431643274468
  let w57 : ℕ := 3229040342570049180093782165691
  let w58 : ℕ := 204293303611873318058095193384330
  let w59 : ℕ := 825047286008187886262927692958
  let w60 : ℕ := 422553537372592262416700314020
  let w61 : ℕ := 58463310596966324292390563301070
  let w62 : ℕ := 2547600070410678603514259937841
  let w63 : ℕ := 2244638897538105212569790176252
  let w64 : ℕ := 7124666686214036778446425340015
  let w65 : ℕ := 20043495220143729466258452878398
  let w66 : ℕ := 2603141950290390165052453522495
  let w67 : ℕ := 670530909314888928993293569883796
  let w68 : ℕ := 2263471188727138224230367078666
  let w69 : ℕ := 622092986069637222884003731150
  let w70 : ℕ := 477821323647607769475948471021392
  let w71 : ℕ := 153754456329613889795481791909137
  let w72 : ℕ := 6978907009837324708546885031706
  let w73 : ℕ := 2701251057379172603485808208324
  let w74 : ℕ := 3698494826666769379179763476899
  let w75 : ℕ := 94908120447888019427098205132
  let w76 : ℕ := 330900992872023719005840036555387
  let w77 : ℕ := 4601517787413107634927851885272
  let w78 : ℕ := 85841664481439142967549666739429
  let w79 : ℕ := 2906696204156372944871890036349
  let w80 : ℕ := 76863127778322815868186491199
  let w81 : ℕ := 816870711733911021196309464463
  let w82 : ℕ := 558200030545833194795945593480005
  let w83 : ℕ := 35650208898832703010291229256999
  let w84 : ℕ := 139174677669319833452707444002
  let w85 : ℕ := 409366185684720530800145574251263
  let w86 : ℕ := 104618263333314366039064500611
  let w87 : ℕ := 3373377039360675379164595920950
  let w88 : ℕ := 86492111200848358855727243028934
  let w89 : ℕ := 26678067584694810347546417306003
  let w90 : ℕ := 7398651071458973891407256618416
  let w91 : ℕ := 707236753527665786742156149738630
  let w92 : ℕ := 2777298843960567947814099964710
  let w93 : ℕ := 227261178514082650727533659292775
  let w94 : ℕ := 1822283839688454733831450099868
  let w95 : ℕ := 108583578402311824756033149042839
  let w96 : ℕ := 9203188214530711957408872861422
  let w97 : ℕ := 542888701922925055720967562086071
  let w98 : ℕ := 3751635651778225648029274719948
  let w99 : ℕ := 1973642817574176766617200798880
  let w100 : ℕ := 1179077537706755405702258337846845
  let w101 : ℕ := 7149127153050323661293143507687354
  let w102 : ℕ := 2333866052156969646792884959669
  let w103 : ℕ := 6978922002899530167374800430655
  let w104 : ℕ := 41784683642786474723453714057219
  let w105 : ℕ := 40944428254580026044722056182417
  let w106 : ℕ := 6126816199474165956546479673289
  let w107 : ℕ := 53808486120213130279697520050
  let w108 : ℕ := 10969972549982926461716176160446
  let w109 : ℕ := 27922625777028158044372048718948
  let w110 : ℕ := 92664745628747347211900536528024
  let w111 : ℕ := 1449567586112476015562996868685581
  let w112 : ℕ := 775579417068049539969309366767488
  let w113 : ℕ := 190113988779697960352432840656762
  let w114 : ℕ := 152893428666077675262949260579205
  let w115 : ℕ := 51588461463209549751504410288811
  let w116 : ℕ := 8185134261521578488924380400237
  let w117 : ℕ := 333952409208682917625152655154
  let w118 : ℕ := 2305843009213693950
  let w119 : ℕ := 702611593796803872203270437304
  let w120 : ℕ := 26331417281380433865920842592665
  let w121 : ℕ := 253383014953156311066944169399209
  let w122 : ℕ := 2018527560711346655218307133618075
  let w123 : ℕ := 48238815194573676199187525449742
  let w124 : ℕ := 41280537798268974935560462119608
  let w125 : ℕ := 1766877962769913069348907052540
  let w126 : ℕ := 3133936839960942874307872058165
  let w127 : ℕ := 42005817782693676971406863836175
  let w128 : ℕ := 13312187658482890359236032033756
  let w129 : ℕ := 121046721340646242088334752056316
  let w130 : ℕ := 1811468114270276687177994830601
  let w131 : ℕ := 22577951592031332592708151811435
  let w132 : ℕ := 17130286096438463379693367466057
  let w133 : ℕ := 4485438326003806591392962802892
  let w134 : ℕ := 136525499522833483606110788553559
  let w135 : ℕ := 67967592163914941124166848498573
  let w136 : ℕ := 3028918506177820441554860016341
  let w137 : ℕ := 4132839237964526505061622331452
  let w138 : ℕ := 63200899925101931537299862565144
  let w139 : ℕ := 100145183289731809622286123532165
  let w140 : ℕ := 35496766311827186514178225264969
  let w141 : ℕ := 1074961750231204453798809701477378
  let w142 : ℕ := 84806292918354563867550430939918
  let w143 : ℕ := 4112571208345682524756165036278652
  let w144 : ℕ := 36165390671921296233851030132738
  let w145 : ℕ := 3989368864569407040604103193870
  let w146 : ℕ := 22432747345783579516104890983380
  let w147 : ℕ := 62081761870799108928829707713802
  let w148 : ℕ := 2617095747732663502293446580989
  let w149 : ℕ := 111762455827545983606023532563634
  let w150 : ℕ := 66922735325046086933927259778447
  let w151 : ℕ := 26108542042105175955861510863824
  let w152 : ℕ := 27922831991330663738873054726855
  let w153 : ℕ := 8089263477325448300791626615807
  let w154 : ℕ := 63433485373599521113581855373996
  let w155 : ℕ := 178263875684510432881925356082
  let w156 : ℕ := 119389132051095605007928265773969
  let w157 : ℕ := 5191029517344069798989727352815601
  let w158 : ℕ := 2679905705637818998848791567152332
  let w159 : ℕ := 77470405971412886744799329169363
  let w160 : ℕ := 26362592039668070055875601429772
  let w161 : ℕ := 15165782871423595667360762216203
  let w162 : ℕ := 29313653414857740961509784206404
  let w163 : ℕ := 11002600001604996941580251092206
  let w164 : ℕ := 507085281204203492528163431917824
  let w165 : ℕ := 4729960833476998525224853250251
  let w166 : ℕ := 753318793160336800096857129467
  let w167 : ℕ := 17950619676419935729620360983975
  let w168 : ℕ := 40008522612093824840671626051679
  let w169 : ℕ := 86439415899141487458152981083
  let w170 : ℕ := 111201897922589423953265530570267
  let w171 : ℕ := 50341597484082467369598018221225
  let w172 : ℕ := 6410944947286951422515535099770
  let w173 : ℕ := 100654262031421985492190122306374
  let w174 : ℕ := 73981166310787539878822572628196
  let w175 : ℕ := 5630504702053237972108687897539827
  let w176 : ℕ := 7146424595833936346218154250999977
  let w177 : ℕ := 13226277735804004384794444302604634
  let w178 : ℕ := 3350719973671582464559967883181133
  let w179 : ℕ := 26794755351398863314616422999200
  let w180 : ℕ := 177141747835415205685716449572510
  let w181 : ℕ := 1326642080167713961705014863339695
  let w182 : ℕ := 542608335591376756771364015624
  let w183 : ℕ := 83826006061734527896531869064968
  let w184 : ℕ := 251104841058467250774566704362
  let w185 : ℕ := 132046367603827355838532881242243
  let w186 : ℕ := 164054000775205428122556861990927
  let w187 : ℕ := 7960074681228185585865997314342
  let w188 : ℕ := 17181071976766758798440819345414
  let w189 : ℕ := 22837663810822372862692093429416
  let w190 : ℕ := 176711126430010595668028952127015
  let w191 : ℕ := 188327990475634635257000378308
  let w192 : ℕ := 382570570019144656341381943298112
  let w193 : ℕ := 200508436858187855125220918321881
  let w194 : ℕ := 4225919016378345823560720679250
  let w195 : ℕ := 264554655113359702159131773728951
  let w196 : ℕ := 86115517418591808874729621080129
  let w197 : ℕ := 57077894298764913855110347775830
  let w198 : ℕ := 117767094563584535567081442236026
  let w199 : ℕ := 1258303428142781994802248302909884
  (branch 1007034 (branch 453355 (branch 296387 (branch 169659 (branch 96054 (branch 82236 (branch 72947 (offerAt 60032 ⟨40063,577201,131070,w100,[(313,w100),(823,w100),(7933,w101),(34303,w8)]⟩) (offerAt 72947 ⟨1281463,30338002,2147483646,w146,[(110281,w46),(160183,w146),(253951,w47)]⟩)) (branch 90839 (offerAt 82236 ⟨4194271,100767625,2147483646,w23,[(3967,w23),(16381,w4),(41941,w23),(131071,w23),(524287,w3),(1685503,w23)]⟩) (offerAt 90839 ⟨507901,4844326,524286,w48,[(67,w48),(823,w0),(20023,w2),(131071,w48),(253951,w48)]⟩))) (branch 123704 (branch 100590 (offerAt 96054 ⟨524287,10962394,2147483646,w147,[(823,w0),(20023,w2),(66463,w147),(524287,w5)]⟩) (offerAt 100590 ⟨65011447,2525344810,2147483646,w24,[(160183,w24),(524287,w24),(4194271,w24),(7058047,w24),(8126431,w148)]⟩)) (branch 152509 (offerAt 123704 ⟨16252861,351097453,2147483646,1938392682791341488104583928337,[(110281,w25),(1281463,w102),(8126431,w103)]⟩) (branch 154259 (offerAt 152509 ⟨4194271,91652239,2147483646,w49,[(67,w16),(823,w16),(131071,w49),(160183,w49),(507901,w49)]⟩) (offerAt 154259 ⟨40063,787144,131070,w26,[(313,w26),(823,w26),(4153,w26),(16381,w26)]⟩))))) (branch 237832 (branch 188489 (branch 186620 (offerAt 169659 ⟨1048573,16287421,2147483646,w104,[(67,w16),(823,w0),(20023,w2),(63487,w104),(524287,w104)]⟩) (offerAt 186620 ⟨524287,14158270,2147483646,w50,[(313,w50),(823,w0),(3967,w9),(16381,w50),(34303,w50),(524287,w5)]⟩)) (branch 215264 (offerAt 188489 ⟨882253,16621669,2147483646,w105,[(20023,w2),(131071,w1),(441127,w105),(507901,w105),(524287,w5)]⟩) (branch 232372 (offerAt 215264 ⟨524287,6089386,2147483646,w149,[(31,w149),(110281,w13),(160183,w6)]⟩) (offerAt 232372 ⟨131071,1580656,524286,w51,[(67,w17),(313,w51),(823,w17),(16381,w51),(126943,w51)]⟩)))) (branch 266147 (branch 245742 (offerAt 237832 ⟨524287,10169410,2147483646,w150,[(31,w150),(20023,w2),(110281,w13),(131071,w1)]⟩) (offerAt 245742 ⟨8126431,111079672,2147483646,w106,[(131071,w10),(160183,w106),(253951,w27),(524287,w3),(7058047,w106)]⟩)) (branch 284662 (offerAt 266147 ⟨620635,26066746,2147483646,w151,[(67,w16),(823,w0),(16381,w151),(40063,w18),(126943,w152)]⟩) (branch 291193 (offerAt 284662 ⟨4194271,84131854,2147483646,w153,[(31,w12),(20023,w14),(131071,w12),(524287,w3),(882247,w153)]⟩) (offerAt 291193 ⟨882247,10728793,2147483646,w154,[(20023,w2),(110281,w46),(507901,w154),(524287,w5)]⟩)))))) (branch 373065 (branch 311325 (branch 310436 (branch 306439 (offerAt 296387 ⟨1073733343,14488170112,2147483646,w52,[(31,w52),(1048573,w155),(2562943,w52),(33554167,w52),(56463871,w107)]⟩) (offerAt 306439 ⟨131071,2534050,524286,w28,[(67,771085432218317641817784664173844),(313,w28),(823,771700962278900396509550040461820),(16381,w28),(126943,w28),(131071,w28)]⟩)) (branch 310793 (offerAt 310436 ⟨20228423,849593848,2147483646,w53,[(31,w54),(131071,w10),(882247,w53),(2562943,w53),(16777183,w53)]⟩) (offerAt 310793 ⟨524287,5700391,2147483646,w156,[(20023,w2),(110281,w13),(507901,w156)]⟩))) (branch 333599 (branch 317926 (offerAt 311325 ⟨2031103,62038873,2147483646,w108,[(67,w108),(16381,w4),(40063,w18),(131071,w1),(1685503,w108),(2031103,w109)]⟩) (offerAt 317926 ⟨524287,7344376,2147483646,w110,[(823,w0),(3967,w9),(16381,w110),(335527,w110),(524287,w5)]⟩)) (branch 334726 (offerAt 333599 ⟨33223,469495,131070,w111,[(313,w19),(823,w111),(8191,w15),(33223,w111)]⟩) (branch 337211 (offerAt 334726 ⟨8191,131104,131070,w157,[(313,w19),(823,w157),(4153,13656223656778813597145043314458512)]⟩) (offerAt 337211 ⟨63487,877492,131070,w112,[(31,w158),(823,w112),(2503,w112),(34303,w8)]⟩))))) (branch 402283 (branch 389949 (branch 386568 (offerAt 373065 ⟨507901,3579772,524286,w113,[(67,w113),(823,w0),(160183,w6),(253951,w113)]⟩) (offerAt 386568 ⟨524287,8784835,2147483646,w159,[(31,w159),(131071,w1),(160183,w6),(441127,w11)]⟩)) (branch 396564 (offerAt 389949 ⟨1685503,25815547,2147483646,w160,[(67,55034937652073475124920326524540),(823,41389007079647720340124301902633),(3967,w9),(16381,w160),(40063,w18),(131071,w1)]⟩) (branch 397936 (offerAt 396564 ⟨524287,4451236,2147483646,w114,[(67,w114),(823,w0),(160183,w6),(507901,w114)]⟩) (offerAt 397936 ⟨524287,6598714,2147483646,w55,[(31,w55),(67,w55),(823,w0),(131071,w55),(160183,w6)]⟩)))) (branch 445935 (branch 426167 (offerAt 402283 ⟨16777183,486278488,2147483646,w56,[(67,w57),(823,w56),(160183,w56),(4194271,w7),(8126431,w103),(16777183,w56)]⟩) (offerAt 426167 ⟨2031103,44875015,2147483646,w161,[(823,w162),(3967,w162),(16381,w4),(41941,w161),(131071,w1),(524287,w3)]⟩)) (branch 446103 (offerAt 445935 ⟨3528991,61854901,2147483646,w163,[(31,64677941532332082153923387789490),(20023,w14),(110281,34857356037013360281122159599318),(131071,w1),(1048573,w163)]⟩) (branch 446565 (offerAt 446103 ⟨131071,1855117,524286,w29,[(823,w29),(8191,w15),(34303,w8),(40063,w29),(126943,w29),(131071,w29)]⟩) (offerAt 446565 ⟨253951,3331312,524286,w58,[(31,w58),(67,738948085318254630965269305347464),(823,803838309178963407362065399288200),(20023,w58),(131071,w58)]⟩))))))) (branch 654997 (branch 514626 (branch 482706 (branch 472787 (branch 471093 (offerAt 453355 ⟨524287,13192189,2147483646,w115,[(823,w0),(16381,w115),(41941,w164),(126943,w115)]⟩) (offerAt 471093 ⟨33548287,557341654,2147483646,w20,[(823,w20),(3967,w20),(16381,w20),(524287,w20),(1342111,w20),(4194271,w7)]⟩)) (branch 482538 (offerAt 472787 ⟨8126431,143883799,2147483646,w165,[(110281,w25),(253951,w27),(1281463,w165)]⟩) (offerAt 482538 ⟨33548287,824879671,2147483646,w59,[(313,5636333691468022197843830314372),(16381,3696579662736216629295379207561),(1685503,w59),(2195383,w59),(16248823,w59)]⟩))) (branch 503041 (branch 497539 (offerAt 482706 ⟨2031103,83146435,2147483646,w116,[(823,w116),(16381,w4),(41941,w116),(131071,w1),(524287,w3),(2031103,w109)]⟩) (offerAt 497539 ⟨56463871,2037909340,2147483646,w117,[(31,w54),(110281,w166),(1048573,w117),(2562943,w117),(33554167,w60)]⟩)) (branch 504035 (offerAt 503041 ⟨2031103,37913161,2147483646,w167,[(67,w168),(3967,w168),(16381,w4),(40063,w18),(131071,w1),(1685503,w167)]⟩) (branch 513009 (offerAt 504035 ⟨2147483647,54630493600,w118,w30,[(160183,w169),(524287,w30),(4194271,w30),(7058047,w30),(2080366303,w30)]⟩) (offerAt 513009 ⟨16777183,495939481,2147483646,w31,[(67,w57),(823,w31),(160183,w31),(524287,w31),(4194271,w7),(16252861,w31)]⟩))))) (branch 590716 (branch 531972 (branch 515109 (offerAt 514626 ⟨524287,6120082,2147483646,w170,[(160183,w6),(253951,w170),(441127,w11),(524287,w5)]⟩) (offerAt 515109 ⟨524287,13518934,2147483646,w171,[(20023,w2),(63487,w171),(441127,w11)]⟩)) (branch 555492 (offerAt 531972 ⟨65011447,968621554,2147483646,w119,[(131071,w10),(160183,w119),(441127,w119),(8126431,w148)]⟩) (branch 588336 (offerAt 555492 ⟨524287,11640886,2147483646,w61,[(31,w61),(313,w61),(823,w0),(2143,w61)]⟩) (offerAt 588336 ⟨4194271,106156696,2147483646,w172,[(31,w12),(20023,w14),(131071,w12),(1048573,w172),(3528991,24106209039215700040246786643505)]⟩)))) (branch 624428 (branch 619206 (offerAt 590716 ⟨524287,5245021,2147483646,w32,[(313,w32),(823,w0),(16381,w32),(33223,w32),(131071,w32)]⟩) (offerAt 619206 ⟨524287,6761410,2147483646,w173,[(20023,w2),(110281,w13),(253951,w173),(524287,w5)]⟩)) (branch 635943 (offerAt 624428 ⟨1048573,25846111,2147483646,w120,[(67,w16),(823,w0),(20023,w2),(63487,w120),(1048573,w120)]⟩) (branch 645141 (offerAt 635943 ⟨28231927,267139549,2147483646,w62,[(31,w62),(20023,w14),(1048573,w62),(3528991,w62),(4194271,w7)]⟩) (offerAt 645141 ⟨524287,9199162,2147483646,w174,[(160183,w6),(441127,w11),(507901,w174),(524287,w5)]⟩)))))) (branch 797349 (branch 764309 (branch 724815 (branch 701372 (offerAt 654997 ⟨16777183,303195643,2147483646,w63,[(67,w57),(823,w63),(160183,w63),(524287,w63),(4194271,w7),(8126431,w103)]⟩) (offerAt 701372 ⟨2562943,95522326,2147483646,w64,[(20023,w14),(131071,w1),(507901,w64),(882253,w64),(1048573,w64)]⟩)) (branch 724983 (offerAt 724815 ⟨1281463,33954394,2147483646,w65,[(31,w12),(131071,w1),(160183,w65),(441127,w65),(1048573,w65)]⟩) (branch 755118 (offerAt 724983 ⟨253951,2685913,524286,w121,[(31,w121),(20023,w121),(110281,w13)]⟩) (offerAt 755118 ⟨8191,120871,131070,w175,[(31,w176),(67,w177),(313,w19),(823,w175),(8191,41545982319645128315389038509163586)]⟩)))) (branch 765093 (branch 764722 (offerAt 764309 ⟨33223,337159,131070,w122,[(313,w19),(823,w122),(4153,w122),(8191,w15)]⟩) (offerAt 764722 ⟨28231927,261439732,2147483646,w66,[(3967,w66),(16381,w4),(40063,w66),(3528991,w66)]⟩)) (branch 770602 (offerAt 765093 ⟨126943,1014964,131070,w67,[(823,w67),(3967,w67),(8191,w15),(34303,w8),(40063,w67)]⟩) (branch 793779 (offerAt 770602 ⟨16777183,300673027,2147483646,w68,[(160183,w68),(253951,w27),(524287,w68),(4194271,w7),(7058047,w68)]⟩) (offerAt 793779 ⟨33554167,1093991974,2147483646,w69,[(31,w54),(524287,w69),(882253,w69),(1281463,w102),(4194271,w69)]⟩))))) (branch 874314 (branch 829878 (branch 821478 (offerAt 797349 ⟨131071,1424308,524286,w70,[(823,w70),(2503,w70),(34303,w8),(63487,w70)]⟩) (offerAt 821478 ⟨34303,439843,131070,1547290132710710246444183981246801,[(67,5261354788081164218737029082589126),(313,w19),(823,w33),(3967,w178),(8191,w15)]⟩)) (branch 829899 (offerAt 829878 ⟨1342111,14108239,2147483646,w123,[(823,w0),(3967,w9),(16381,w123),(41941,w123),(131071,w1)]⟩) (branch 842345 (offerAt 829899 ⟨524287,17304343,2147483646,39329128753508695876332849785949,[(67,w16),(823,w0),(131071,w1),(160183,w6),(253951,w47)]⟩) (offerAt 842345 ⟨441127,4426309,524286,w71,[(67,w71),(823,w0),(3967,w9),(16381,w71),(40063,w71)]⟩)))) (branch 910329 (branch 908145 (offerAt 874314 ⟨1685503,25399177,2147483646,w179,[(313,w124),(823,w124),(3967,w9),(16381,w179),(274423,w180)]⟩) (offerAt 908145 ⟨131071,4253404,524286,w34,[(313,w34),(16381,w34),(110281,w13),(126943,w34),(131071,w34)]⟩)) (branch 910973 (offerAt 910329 ⟨16777183,385179253,2147483646,w125,[(31,w72),(131071,w10),(524287,w72),(882247,w125),(2562943,w125)]⟩) (branch 950439 (offerAt 910973 ⟨16248703,251944273,2147483646,w73,[(16381,w4),(41941,w73),(524287,w3),(1685503,w73),(16248703,w73)]⟩) (offerAt 950439 ⟨7058047,92345137,2147483646,w35,[(67,w35),(823,w35),(131071,w35),(160183,w35),(253951,w47),(524287,w3)]⟩)))))))) (branch 1644986 (branch 1310302 (branch 1146782 (branch 1059142 (branch 1054389 (branch 1016764 (offerAt 1007034 ⟨8126401,217159684,2147483646,w126,[(110281,w25),(1048573,w126),(2562943,w126),(8126401,26171054393816960321406429410213)]⟩) (offerAt 1016764 ⟨34303,512998,131070,w181,[(31,w176),(67,3037505558728968275514634450366212),(823,w33),(2503,w181)]⟩)) (branch 1056020 (offerAt 1054389 ⟨16248703,184011271,2147483646,w74,[(16381,w4),(41941,w74),(126943,w74),(524287,w3),(1685503,w74)]⟩) (offerAt 1056020 ⟨882247,16201678,2147483646,w127,[(20023,w2),(507901,w127),(524287,w5),(882247,w127)]⟩))) (branch 1128463 (branch 1062054 (offerAt 1059142 ⟨56463871,1254246736,2147483646,w182,[(110281,w166),(1281463,w102),(16252861,w182)]⟩) (offerAt 1062054 ⟨536866807,7170774541,2147483646,w75,[(160183,w75),(441127,w75),(65011447,218091314861994798780770606752),(536866807,w75)]⟩)) (branch 1134854 (offerAt 1128463 ⟨131071,2056702,524286,w76,[(313,w76),(16381,w76),(110281,w13),(126943,w76)]⟩) (branch 1143604 (offerAt 1134854 ⟨6529681,147900055,2147483646,w77,[(823,w77),(3967,w77),(16381,w4),(131071,w10),(524287,w3),(1342111,w77)]⟩) (offerAt 1143604 ⟨524287,9342259,2147483646,72847983966391525532181158204192,[(20023,w2),(131071,w1),(253951,w47),(441127,w11),(524287,w5)]⟩))))) (branch 1232847 (branch 1189489 (branch 1149274 (offerAt 1146782 ⟨524287,8118778,2147483646,w183,[(20023,w2),(131071,w1),(441127,w11),(507901,w183)]⟩) (offerAt 1149274 ⟨524287,7928140,2147483646,w78,[(313,w78),(823,w0),(3967,w9),(16381,w78),(34303,w78)]⟩)) (branch 1201060 (offerAt 1189489 ⟨260046847,7684896934,2147483646,w36,[(31,w36),(131071,w36),(1048573,w155),(2562943,w36),(3528991,w36)]⟩) (branch 1202110 (offerAt 1201060 ⟨16252801,234136864,2147483646,w79,[(524287,w3),(882253,w79),(1281463,w79),(8126401,w79)]⟩) (offerAt 1202110 ⟨260046847,8854241995,2147483646,w80,[(524287,w80),(882253,w184),(1281463,w80),(33554167,w60),(260046847,w80)]⟩)))) (branch 1271396 (branch 1236963 (offerAt 1232847 ⟨1685503,51123433,2147483646,w128,[(823,w128),(16381,w4),(41941,w128),(126943,w152),(524287,w3)]⟩) (offerAt 1236963 ⟨524287,5153983,2147483646,w185,[(160183,w6),(441127,w11),(507901,w185)]⟩)) (branch 1271543 (offerAt 1271396 ⟨524287,5622331,2147483646,w129,[(20023,w2),(131071,w129),(253951,w129),(441127,w11)]⟩) (branch 1295035 (offerAt 1271543 ⟨524287,4148419,2147483646,w186,[(20023,w2),(110281,w13),(253951,w186)]⟩) (offerAt 1295035 ⟨33554167,833136412,2147483646,w81,[(31,w54),(110281,w25),(1048573,w81),(2562943,w81),(4194271,w81)]⟩)))))) (branch 1578374 (branch 1397172 (branch 1347997 (branch 1345400 (offerAt 1310302 ⟨126943,1219213,131070,w82,[(67,w17),(313,w82),(823,w17),(3967,w82),(16381,w82)]⟩) (offerAt 1345400 ⟨3528991,85497280,2147483646,w187,[(3967,w187),(16381,w4),(40063,w18),(110281,w25)]⟩)) (branch 1367023 (offerAt 1347997 ⟨2031103,39611308,2147483646,w188,[(313,w189),(3967,w189),(16381,w4),(274423,w180),(1685503,w188)]⟩) (offerAt 1367023 ⟨16777183,375697882,2147483646,w130,[(16381,w4),(131071,w10),(1342111,w130),(6529681,1861184594478147110569627904159),(16777183,w130)]⟩))) (branch 1424192 (branch 1410983 (offerAt 1397172 ⟨1048573,30142891,2147483646,w131,[(20023,w2),(131071,w1),(507901,w131),(524287,w3),(882253,w131)]⟩) (offerAt 1410983 ⟨524287,3851284,2147483646,w190,[(160183,w6),(253951,w190),(441127,w11)]⟩)) (branch 1482264 (offerAt 1424192 ⟨1281463,39728743,2147483646,w132,[(31,w12),(131071,w1),(160183,w132),(524287,w3),(882253,w132)]⟩) (branch 1563674 (offerAt 1482264 ⟨1048573,19090063,2147483646,w83,[(31,w83),(160183,w6),(524287,w83),(882247,w83)]⟩) (offerAt 1563674 ⟨7058047,191053594,2147483646,w37,[(67,w37),(823,w37),(160183,w37),(507901,w37),(4194271,w7)]⟩))))) (branch 1617182 (branch 1585850 (branch 1581174 (offerAt 1578374 ⟨260046847,4890004024,2147483646,w84,[(31,w84),(524287,w84),(882253,w184),(1281463,w84),(33554167,w60)]⟩) (offerAt 1581174 ⟨2147477503,21345944218,2147483646,w38,[(31,w38),(1048573,w38),(2562943,w38),(56463871,w107),(1073733343,w38)]⟩)) (branch 1597995 (offerAt 1585850 ⟨131071,1662484,524286,w85,[(823,w85),(34303,w8),(40063,w85),(63463,w85)]⟩) (branch 1606864 (offerAt 1597995 ⟨8126401,151727587,2147483646,w133,[(31,w72),(131071,w10),(524287,w3),(882253,w133),(1281463,w133)]⟩) (offerAt 1606864 ⟨131071,2302243,524286,w39,[(313,w39),(823,w39),(16381,w39),(33223,w39)]⟩)))) (branch 1620815 (branch 1617203 (offerAt 1617182 ⟨524287,4984891,2147483646,w134,[(3967,w9),(16381,w134),(40063,w134),(441127,w11)]⟩) (offerAt 1617203 ⟨140509183,6505219186,2147483646,w86,[(67,w191),(823,w191),(160183,w86),(16252861,w86),(16777183,w86),(33554167,w60)]⟩)) (branch 1627752 (offerAt 1620815 ⟨160183,1778926,524286,w192,[(31,w158),(67,w17),(823,w17),(20023,w192)]⟩) (branch 1631378 (offerAt 1627752 ⟨2147483647,33613822576,w118,w40,[(160183,w169),(524287,w40),(4194271,w40),(7058047,w40),(65011447,w40)]⟩) (offerAt 1631378 ⟨335527,3394195,524286,w193,[(823,w0),(3967,w9),(16381,w193),(41941,w164)]⟩))))))) (branch 1874698 (branch 1755656 (branch 1680532 (branch 1654114 (branch 1650159 (offerAt 1644986 ⟨4203036,201745825,2147483646,w87,[(3967,w87),(16381,w4),(41941,w87),(524287,w3),(1685503,w87),(4194271,w7)]⟩) (offerAt 1650159 ⟨524287,10013077,2147483646,w135,[(67,w135),(823,w0),(20023,w2),(131071,w1),(507901,w135),(524287,w5)]⟩)) (branch 1661233 (offerAt 1654114 ⟨524287,7868518,2147483646,w88,[(313,w88),(823,w0),(16381,w88),(33223,w88),(131071,w1),(524287,w5)]⟩) (offerAt 1661233 ⟨4194271,161045380,2147483646,w194,[(31,w72),(20023,w14),(524287,w3),(882247,w194),(4194271,w7)]⟩))) (branch 1706460 (branch 1691858 (offerAt 1680532 ⟨1048573,35436991,2147483646,19204924420413599081444279929511,[(31,w89),(313,w124),(823,w0),(2143,w89),(524287,w3)]⟩) (offerAt 1691858 ⟨8126431,224689021,2147483646,w136,[(131071,w10),(160183,w136),(253951,w27),(441127,w136)]⟩)) (branch 1717898 (offerAt 1706460 ⟨32505727,524463271,2147483646,w41,[(160183,w41),(253951,w41),(4194271,w7),(7058047,w41),(16777183,w41)]⟩) (branch 1726970 (offerAt 1717898 ⟨4194271,91984975,2147483646,w90,[(31,w12),(131071,w12),(441127,w90),(1048573,w90),(1281463,w90)]⟩) (offerAt 1726970 ⟨63463,962287,131070,w91,[(823,w91),(7933,w91),(34303,w8),(40063,w91)]⟩))))) (branch 1836996 (branch 1799728 (branch 1798699 (offerAt 1755656 ⟨8126431,164672443,2147483646,w137,[(131071,w10),(160183,w137),(524287,w3),(7058047,w137),(8126431,24426227135389015203604097661209)]⟩) (offerAt 1798699 ⟨524287,10768276,2147483646,w138,[(31,w138),(67,w138),(823,w0),(131071,w1),(160183,w6),(524287,w5)]⟩)) (branch 1807225 (offerAt 1799728 ⟨524287,6795781,2147483646,w139,[(67,w139),(823,w0),(160183,w6),(507901,w139),(524287,w5)]⟩) (branch 1812496 (offerAt 1807225 ⟨1048573,19172584,2147483646,w140,[(31,w12),(131071,w1),(160183,w6),(441127,w140),(524287,w140)]⟩) (offerAt 1812496 ⟨253951,2572492,524286,w195,[(31,w195),(67,769078761068997823015787595519774),(823,773707633428220215311547109115889),(160183,w6)]⟩)))) (branch 1854832 (branch 1838998 (offerAt 1836996 ⟨1806854143,16851210526,2147483646,w21,[(31,w21),(524287,w21),(882253,w21),(33554167,w21),(164027263,w21)]⟩) (offerAt 1838998 ⟨40063,633106,131070,w141,[(313,w141),(823,w141),(3967,w178),(8191,w15),(34303,w8)]⟩)) (branch 1870939 (offerAt 1854832 ⟨33554167,1290973369,2147483646,w22,[(67,w57),(823,w22),(160183,w22),(4194271,w22),(16252861,w22),(16777183,w22)]⟩) (branch 1871471 (offerAt 1870939 ⟨524287,8024932,2147483646,w142,[(67,w142),(823,w0),(20023,w2),(63487,w142)]⟩) (offerAt 1871471 ⟨131071,1732801,524286,w42,[(823,w42),(4153,w42),(16381,w42),(40063,w42)]⟩)))))) (branch 1993656 (branch 1935703 (branch 1918777 (branch 1913933 (offerAt 1874698 ⟨16777183,245045554,2147483646,w92,[(16381,w4),(131071,w10),(524287,w92),(1342111,w92),(6529681,w92)]⟩) (offerAt 1913933 ⟨8191,165484,131070,w143,[(67,w177),(313,w19),(823,w143),(3967,w143)]⟩)) (branch 1921136 (offerAt 1918777 ⟨1048573,25724515,2147483646,26455882019228620128571878414950,[(31,57476550968062523075559662959357),(20023,w2),(110281,w46),(131071,w1),(524287,w3)]⟩) (branch 1932840 (offerAt 1921136 ⟨131071,2994637,524286,w93,[(823,w0),(34303,w8),(40063,w93),(63463,w93),(131071,w93)]⟩) (offerAt 1932840 ⟨524287,7902928,2147483646,w196,[(3967,w9),(16381,w196),(40063,w18),(441127,w11),(524287,w5)]⟩)))) (branch 1960371 (branch 1954400 (offerAt 1935703 ⟨882247,11923438,2147483646,w197,[(31,w197),(110281,w46),(160183,w6),(524287,w5)]⟩) (offerAt 1954400 ⟨40063,393361,131070,1730127627908910458654389262950665,[(67,5169936040482064112631926441737194),(313,4971580675239720735280009779022472),(823,w33),(7933,w101)]⟩)) (branch 1969079 (offerAt 1960371 ⟨16248823,373468018,2147483646,w94,[(313,5137715414627888774059569110917),(16381,w4),(1685503,w94),(2031103,w94),(2195383,w94)]⟩) (branch 1982113 (offerAt 1969079 ⟨524287,5778904,2147483646,w198,[(823,w0),(20023,w2),(66463,w198)]⟩) (offerAt 1982113 ⟨1342111,18818122,2147483646,w144,[(823,w0),(3967,w9),(16381,w144),(131071,w1),(1342111,w144)]⟩))))) (branch 2039849 (branch 1994615 (branch 1994090 (offerAt 1993656 ⟨8126431,170594587,2147483646,w145,[(67,6249780142920732131757195870807),(823,w145),(160183,w145),(253951,w27),(524287,w3),(4194271,w7)]⟩) (offerAt 1994090 ⟨524287,6267658,2147483646,w95,[(67,w95),(823,w0),(20023,w2),(131071,w95),(507901,w95)]⟩)) (branch 2004996 (offerAt 1994615 ⟨40063,540859,131070,w199,[(67,w33),(823,w33),(7933,w101),(40063,w199)]⟩) (branch 2005108 (offerAt 2004996 ⟨131071,2380114,524286,w43,[(823,w43),(2503,w43),(34303,w8),(63487,w43),(131071,w43)]⟩) (offerAt 2005108 ⟨2147483647,27964126288,w118,w44,[(31,w44),(2562943,w44),(56463871,w107),(1073733343,w44),(2147477503,w44)]⟩)))) (branch 2080309 (branch 2040738 (offerAt 2039849 ⟨2195383,73948801,2147483646,w96,[(313,w96),(16381,w4),(274423,w96),(1685503,w96),(2031103,w109)]⟩) (offerAt 2040738 ⟨131071,1253599,524286,w97,[(823,w97),(8191,w15),(34303,w8),(40063,w97),(126943,w97)]⟩)) (branch 2090123 (offerAt 2080309 ⟨8623548,413930395,2147483646,w45,[(823,w45),(3967,w45),(16381,w4),(41941,w45),(131071,w10),(1048573,w45)]⟩) (branch 2091873 (offerAt 2090123 ⟨8243167,181404805,2147483646,w98,[(31,w89),(313,w98),(823,w98),(2143,w89),(1048573,w98)]⟩) (offerAt 2091873 ⟨28231927,344826697,2147483646,w99,[(31,w99),(20023,w14),(1048573,w99),(4194271,w7),(28231927,w99)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    15 start (by decide +kernel)
end OMA.Closed257Single.R0005

namespace OMA.Closed257Single.R0006
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨103,[31,67,79,103],0,54143772294244498145280,27389942727471233164255⟩
def frontier : List State := [⟨631,[31,67,103,127,631],0,4380014603515202921960570880,2194947840351362212083902935⟩,⟨823,[31,67,313,823],0,2213413004795135826594512240640,1107732631494656364124991027965⟩]
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 134193147 (branch 4247425 (branch 210927 (branch 15871 (branch 2527 (branch 627 (branch 315 (branch 247 (branch 133 3 (branch 205 7 5)) (branch 255 13 (branch 267 3 3))) (branch 507 (branch 411 3 (branch 495 3 3)) (branch 535 (branch 511 3 7) (branch 625 5 5)))) (branch 1645 (branch 1071 (branch 1015 3 (branch 1023 5 3)) (branch 1255 (branch 1251 3 3) (branch 1263 5 3))) (branch 1983 (branch 1647 5 (branch 1981 3 7)) (branch 2047 (branch 2031 3 3) (branch 2511 23 3))))) (branch 6591 (branch 4285 (branch 3963 (branch 3291 7 (branch 3295 3 5)) (branch 4063 3 (branch 4095 17 3))) (branch 5007 (branch 4287 5 (branch 5005 3 5)) (branch 6385 (branch 5055 3 3) (branch 6583 5 29)))) (branch 12771 (branch 8571 (branch 7935 3 (branch 8127 3 3)) (branch 10011 (branch 8575 3 5) (branch 10015 3 5))) (branch 15853 (branch 13167 3 (branch 13801 3 37)) (branch 15865 (branch 15855 83 3) (branch 15867 5 3)))))) (branch 63471 (branch 31731 (branch 20031 (branch 17017 (branch 16255 59 (branch 16383 5 3)) (branch 17143 7 (branch 17151 7 3))) (branch 26367 (branch 26335 3 (branch 26365 5 5)) (branch 31707 (branch 27603 3 3) (branch 31711 3 19)))) (branch 40045 (branch 32761 (branch 31735 3 (branch 32511 5 3)) (branch 32767 (branch 32763 181 3) (branch 34287 7 3))) (branch 52731 (branch 40047 5 (branch 52671 3 3)) (branch 63415 (branch 52735 3 5) (branch 63423 5 3))))) (branch 110413 (branch 68605 (branch 65527 (branch 64477 3 (branch 65523 7 3)) (branch 65535 7 (branch 68575 3 5))) (branch 80095 (branch 68607 5 (branch 80091 3 3)) (branch 105463 (branch 80127 5 3) (branch 105471 263 3)))) (branch 132793 (branch 126847 (branch 110415 41 (branch 126831 3 3)) (branch 131047 (branch 128955 7 3) (branch 131055 7 3))) (branch 137215 (branch 137151 37 (branch 137211 3 3)) (branch 160255 (branch 160191 5 3) (branch 204145 5 5))))))) (branch 1097691 (branch 524283 (branch 320383 (branch 262141 (branch 253663 (branch 220827 3 (branch 220831 3 13)) (branch 253695 29 (branch 262095 3 3))) (branch 274303 (branch 262143 11 (branch 265587 3 3)) (branch 320365 (branch 274431 19 3) (branch 320367 5 3)))) (branch 441655 (branch 408291 (branch 320511 7 (branch 335401 3 11)) (branch 421885 (branch 421855 3 5) (branch 421887 5 3))) (branch 507391 (branch 441663 5 (branch 507327 3 3)) (branch 524191 (branch 515617 67 509) (branch 524223 19 3))))) (branch 843711 (branch 620365 (branch 548845 (branch 531175 3 (branch 548607 5 3)) (branch 548847 5 (branch 548863 3 7))) (branch 640767 (branch 640731 5 (branch 640735 3 5)) (branch 670803 (branch 641023 3 137) (branch 816583 3 193)))) (branch 1048441 (branch 883311 (branch 843771 3 (branch 843775 3 5)) (branch 1014783 (branch 1014655 3 5) (branch 1048383 3 3))) (branch 1048575 (branch 1048443 17 (branch 1048567 3 13)) (branch 1062351 (branch 1062217 3 13) (branch 1097215 3 5)))))) (branch 2195455 (branch 1766521 (branch 1282047 (branch 1240731 (branch 1097695 3 (branch 1097727 5 3)) (branch 1281471 3 (branch 1281535 3 5))) (branch 1633167 (branch 1341517 3 (branch 1341607 1117 97)) (branch 1687543 (branch 1687423 3 29) (branch 1687551 11 3)))) (branch 2097135 (branch 2096767 (branch 1766623 17 (branch 2029311 17 3)) (branch 2096887 (branch 2096883 233 3) (branch 2096895 13 3))) (branch 2097151 (branch 2097145 3 (branch 2097147 5 3)) (branch 2195053 (branch 2194431 7 3) (branch 2195391 7 3))))) (branch 3531663 (branch 2683035 (branch 2562927 (branch 2481463 5 (branch 2562925 1217 5)) (branch 2564031 (branch 2563071 3 3) (branch 2564095 3 5))) (branch 3374485 (branch 2683215 3 (branch 3266335 3 5)) (branch 3375087 (branch 3374847 5 3) (branch 3375103 3 19)))) (branch 4193775 (branch 4059133 (branch 3533247 3 (branch 4058623 3 1367)) (branch 4193535 (branch 4059135 13 3) (branch 4193767 3 41))) (branch 4193791 (branch 4193785 3 (branch 4193787 5 3)) (branch 4194295 (branch 4194291 7 3) (branch 4194303 5 3)))))))) (branch 32997895 (branch 13499391 (branch 8387071 (branch 5366071 (branch 5125851 (branch 4390783 (branch 4388863 5 (branch 4390767 223 3)) (branch 4390911 83 (branch 4962927 3 3))) (branch 5125887 (branch 5125855 3 (branch 5125885 5 5)) (branch 5127565 (branch 5126143 3 11) (branch 5128191 5 3)))) (branch 7063327 (branch 6749695 (branch 6532671 271 (branch 6748971 3 3)) (branch 6750207 (branch 6750175 5 5) (branch 7063323 3 3))) (branch 8118267 (branch 7066495 29 (branch 8117247 5 3)) (branch 8249473 (branch 8118271 3 7) (branch 8249475 1069 3))))) (branch 8781535 (branch 8388543 (branch 8387575 (branch 8387535 7 (branch 8387571 3 3)) (branch 8387583 5 (branch 8388541 3 7))) (branch 8388607 (branch 8388583 3 (branch 8388591 7 3)) (branch 8777727 (branch 8494851 47 3) (branch 8781531 3 3)))) (branch 10252287 (branch 10251703 (branch 8781567 5 (branch 9925855 3 5)) (branch 10251771 (branch 10251711 7 3) (branch 10251775 3 5))) (branch 10256383 (branch 10255131 3 (branch 10256127 3 3)) (branch 13065343 (branch 10732143 59 3) (branch 13497943 389 101)))))) (branch 17563071 (branch 16505115 (branch 16234495 (branch 14126647 (branch 13500351 3 (branch 13500415 3 5)) (branch 14126655 131 (branch 14132991 3 3))) (branch 16236543 (branch 16234561 5 (branch 16236535 7 5)) (branch 16498951 (branch 16498947 3 3) (branch 16505113 7 17)))) (branch 16777083 (branch 16774143 (branch 16505953 3 (branch 16505955 233 3)) (branch 16775151 (branch 16775143 3 7) (branch 16775167 3 1531))) (branch 16777215 (branch 16777087 3 (branch 16777167 71 3)) (branch 17555455 (branch 16989703 3 41) (branch 17563063 5 7))))) (branch 26130687 (branch 20504575 (branch 20503407 (branch 17563135 3 (branch 19851711 5 3)) (branch 20503543 (branch 20503423 3 79) (branch 20503551 2357 3))) (branch 20512255 (branch 20510263 5 (branch 20512251 239 3)) (branch 21464287 (branch 20512767 5 3) (branch 26128705 13 5)))) (branch 28253311 (branch 27000625 (branch 26995887 3 (branch 26998783 3 7)) (branch 27000831 (branch 27000703 5 157) (branch 28253295 3 3))) (branch 32469123 (branch 32467141 37 (branch 32468991 7 3)) (branch 32473087 (branch 32473071 3 3) (branch 32997697 37 17))))))) (branch 67096573 (branch 41020527 (branch 33554431 (branch 33550287 (branch 33010231 (branch 32997903 5 (branch 33010227 3 3)) (branch 33011907 2243 (branch 33011911 3 19))) (branch 33554175 (branch 33550303 3 (branch 33550335 29 3)) (branch 33554365 (branch 33554335 3 5) (branch 33554367 5 3)))) (branch 39685585 (branch 35110911 (branch 33979407 31 (branch 35106625 3 5)) (branch 35126143 (branch 35126127 3 3) (branch 35126271 13 3))) (branch 41006815 (branch 39703423 5 (branch 41004145 1531 5)) (branch 41007087 (branch 41006847 5 3) (branch 41009151 3 3))))) (branch 56506623 (branch 52261375 (branch 41025535 (branch 41024503 3 (branch 41024511 13 3)) (branch 42928575 5 (branch 52257411 3 3))) (branch 54001251 (branch 53991775 5 (branch 53997567 5 3)) (branch 56502337 (branch 54001407 3 3) (branch 56506591 709 709)))) (branch 64946175 (branch 56531967 (branch 56531137 3 (branch 56531965 13 5)) (branch 64937983 (branch 64934283 3 3) (branch 64938247 11 11))) (branch 65995807 (branch 65995395 3 (branch 65995791 3 3)) (branch 66020463 (branch 66020455 31 5) (branch 66023815 3 5)))))) (branch 82014207 (branch 70208965 (branch 67108335 (branch 67100607 (branch 67096575 397 (branch 67100575 3 5)) (branch 67100671 3 (branch 67108333 11 17))) (branch 67108735 (branch 67108671 3 (branch 67108731 3 3)) (branch 67958815 (branch 67108863 5 3) (branch 67988545 5 5)))) (branch 79371171 (branch 70252255 (branch 70213251 5 (branch 70221823 3 7)) (branch 70252543 (branch 70252287 5 3) (branch 79365123 2609 3))) (branch 82013631 (branch 79406847 3 (branch 82008291 3 3)) (branch 82014175 (branch 82013695 3 5) (branch 82014205 5 5))))) (branch 113062275 (branch 107995135 (branch 82049023 (branch 82041055 3 (branch 82049007 5 3)) (branch 104522751 (branch 82051071 7 3) (branch 107983551 3 3))) (branch 108003325 (branch 108002503 5 (branch 108002815 7 5)) (branch 113004675 (branch 108003327 5 3) (branch 113013183 3 3)))) (branch 129892287 (branch 129868567 (branch 113063931 3 (branch 113063935 3 5)) (branch 129876495 (branch 129875967 47 3) (branch 129892285 3 5))) (branch 131991583 (branch 129892351 3 (branch 131990791 227 229)) (branch 132040911 (branch 131991615 31 3) (branch 132047631 3 3))))))))) (branch 1728049935 (branch 519474271 (branch 263983167 (branch 164036605 (branch 135917631 (branch 134216671 (branch 134201215 (branch 134193151 3 (branch 134201151 1381 3)) (branch 134201343 5 (branch 134216667 3 3))) (branch 134217343 (branch 134216701 229 (branch 134216703 31 3)) (branch 134217471 (branch 134217463 13 19) (branch 134217727 3 7)))) (branch 140505087 (branch 140426503 (branch 135977091 3 (branch 140417931 3 3)) (branch 140504511 (branch 140443647 7 3) (branch 140504575 3 5))) (branch 164027391 (branch 158730247 3 (branch 158742343 13 23)) (branch 164028411 (branch 164028351 3 3) (branch 164028415 3 5))))) (branch 216006655 (branch 215990271 (branch 164098047 (branch 164036607 5 (branch 164098015 3 5)) (branch 209045503 3 (branch 215967103 233 11))) (branch 216006037 (branch 216005007 3 (branch 216005631 3 3)) (branch 216006243 (branch 216006241 13 11) (branch 216006651 3 3)))) (branch 259751935 (branch 226127871 (branch 226026367 5 (branch 226127863 7 13)) (branch 259720227 (branch 259720225 3 5) (branch 259737135 3 3))) (branch 259784571 (branch 259752991 5 (branch 259782721 2153 11)) (branch 259784703 (branch 259784575 3 5) (branch 263981583 3 3)))))) (branch 328054527 (branch 268434943 (branch 268402687 (branch 268386295 (branch 263983231 3 (branch 264081823 107 367)) (branch 268386303 5 (branch 268402431 3 3))) (branch 268433403 (branch 268433335 7 (branch 268433343 5 3)) (branch 268434687 (branch 268433407 3 11) (branch 268434927 3 3)))) (branch 281009151 (branch 271954183 (branch 268435455 7 (branch 271835263 3 7)) (branch 280887295 (branch 280853007 53 3) (branch 281009023 5 1051))) (branch 317484687 (branch 281010175 3 (branch 317460495 5 3)) (branch 328033167 (branch 328033165 3 5) (branch 328054525 3 5))))) (branch 432011263 (branch 328073215 (branch 328056823 (branch 328054783 3 (branch 328056703 7 13)) (branch 328056831 307 (branch 328073211 3 3))) (branch 418090801 (branch 328196031 5 (branch 418089025 3 5)) (branch 431934207 (branch 418091007 19 3) (branch 432010015 3 5)))) (branch 452248897 (branch 432012487 (branch 432012075 47 (branch 432012483 3 3)) (branch 432013311 (branch 432013303 53 31) (branch 452052735 3 3))) (branch 452255727 (branch 452249101 859 (branch 452249103 59 3)) (branch 519440451 (branch 452255743 3 17) (branch 519440455 3 5))))))) (branch 875251777 (branch 562020351 (branch 536805375 (branch 527963167 (branch 519569143 (branch 519503871 43 (branch 519565443 3 3)) (branch 519569151 211 (branch 519569407 3 7))) (branch 528163647 (branch 527966335 4253 (branch 527966463 5 3)) (branch 536772607 (branch 536772591 3 3) (branch 536804863 7 7)))) (branch 543670527 (branch 536869375 (branch 536866687 3 (branch 536866815 7 3)) (branch 536869887 (branch 536869855 5 5) (branch 536870911 3 233))) (branch 552732483 (branch 543906385 3 (branch 543908367 5 3)) (branch 562018047 (branch 561774591 3 3) (branch 562018303 3 7))))) (branch 656141425 (branch 656066335 (branch 634969375 (branch 634920975 3 (branch 634920991 3 577)) (branch 655993525 5 (branch 656066331 5 3))) (branch 656109567 (branch 656109051 5 (branch 656109055 3 5)) (branch 656113647 (branch 656113407 3 3) (branch 656113663 3 23)))) (branch 864020031 (branch 836178051 (branch 656146431 5 (branch 656392063 3 7583)) (branch 836182015 (branch 836181603 3 3) (branch 863868415 5 5))) (branch 864024967 (branch 864022527 3 (branch 864024151 3 271)) (branch 864026607 (branch 864024975 13 3) (branch 864026623 3 6091)))))) (branch 1073733631 (branch 1039136833 (branch 904511455 (branch 904497795 (branch 904105471 19 (branch 904401073 37 467)) (branch 904498203 3 (branch 904498207 3 23))) (branch 1038880911 (branch 904511487 5 (branch 1038880903 3 43)) (branch 1039007743 (branch 1038948543 3 3) (branch 1039130887 3343 5879)))) (branch 1073545183 (branch 1039138815 (branch 1039138287 7 (branch 1039138303 3 7)) (branch 1055932927 (branch 1055926335 3 3) (branch 1056327295 7 5))) (branch 1073610751 (branch 1073545215 1483 (branch 1073609727 3 3)) (branch 1073733613 (branch 1073733375 19 3) (branch 1073733615 29 3))))) (branch 1311987051 (branch 1105464967 (branch 1073739775 (branch 1073738751 8941 (branch 1073739711 3 3)) (branch 1087341055 (branch 1073741823 5 3) (branch 1087816735 5 5))) (branch 1124040703 (branch 1124036095 17 (branch 1124036607 5 3)) (branch 1269841983 (branch 1269841951 19 7) (branch 1269938751 3 3)))) (branch 1312292863 (branch 1312227295 (branch 1312132671 3 (branch 1312219135 3 5)) (branch 1312282851 (branch 1312227327 5 3) (branch 1312292847 3 3))) (branch 1672364031 (branch 1312784127 7 (branch 1672363207 3 3391)) (branch 1728040063 (branch 1727736831 3 3) (branch 1728048303 19 3)))))))) (branch 8588869633 (branch 3618045951 (branch 2147479423 (branch 2077897087 (branch 1808802147 (branch 1728053247 (branch 1728049951 3 (branch 1728053215 131 5)) (branch 1750503555 3 (branch 1808210943 3 3))) (branch 1808996415 (branch 1808995591 3 (branch 1808996407 13 251)) (branch 1809022975 (branch 1809022911 3 3) (branch 2077761807 5 3)))) (branch 2111865855 (branch 2078261775 (branch 2077999633 7 (branch 2078015487 251 3)) (branch 2078276607 (branch 2078276575 3 5) (branch 2078277631 3 23))) (branch 2147221503 (branch 2147090367 3 (branch 2147090431 3 7247)) (branch 2147467231 (branch 2147467227 3 3) (branch 2147467263 7 3))))) (branch 2624580721 (branch 2539683967 (branch 2248072191 (branch 2147479551 17 (branch 2210929935 3 3)) (branch 2248073215 3 (branch 2539683903 5 3))) (branch 2624438271 (branch 2539877503 157 (branch 2623974103 17 37)) (branch 2624454655 (branch 2624454591 3 3) (branch 2624565703 5 19)))) (branch 3456099903 (branch 2625568255 (branch 2624585695 7 (branch 2624585727 5 3)) (branch 3456080127 (branch 3344726415 5 3) (branch 3456099871 3 7))) (branch 3501007111 (branch 3456106431 3 (branch 3456106495 3 5)) (branch 3617992831 (branch 3617992815 7 3) (branch 3618045823 67 7)))))) (branch 4496146431 (branch 4294180863 (branch 4156030975 (branch 4155523647 (branch 4155523615 3 (branch 4155523645 5 5)) (branch 4155794175 3 (branch 4155999267 3 3))) (branch 4156553215 (branch 4156523551 5 (branch 4156553151 83 3)) (branch 4223731711 (branch 4156555263 5 3) (branch 4294180735 19 5)))) (branch 4294959103 (branch 4294934455 (branch 4294410243 3 (branch 4294443007 3 33601)) (branch 4294934527 (branch 4294934463 5 3) (branch 4294958847 13 3))) (branch 4351249105 (branch 4294967293 59 (branch 4294967295 9241 3)) (branch 4421859871 (branch 4421859855 5 3) (branch 4496144383 11 59))))) (branch 7235985663 (branch 6689452831 (branch 5248909183 (branch 5079367807 3 (branch 5248869265 37 5)) (branch 5249171391 (branch 5248909311 7 3) (branch 5249171455 3 5))) (branch 6912199807 (branch 6910947121 31 (branch 6912160255 13 5)) (branch 6912212991 (branch 6912212863 37 19) (branch 7235985631 3 7)))) (branch 8313106431 (branch 8311047295 (branch 7236091647 3 (branch 8311047291 3 3)) (branch 8312061951 (branch 8311998535 5 5) (branch 8313106303 3 57329))) (branch 8588296203 (branch 8447463423 3 (branch 8588296201 3 61)) (branch 8588361727 (branch 8588361471 3 3) (branch 8588820487 11 13))))))) (branch 27648851967 (branch 16622094583 (branch 10497818367 (branch 8589918207 (branch 8589868927 (branch 8588886015 1447 (branch 8589868911 3 3)) (branch 8589869055 761 (branch 8589917695 3 5))) (branch 8843719711 (branch 8589934587 3 (branch 8589934591 3 7)) (branch 10158735615 (branch 8992292863 31 193) (branch 10497738531 3 3)))) (branch 13824320511 (branch 13378905457 (branch 10497818623 3 (branch 10498342783 467 19)) (branch 13821894243 (branch 13378905663 14669 3) (branch 13824320305 3 5))) (branch 13824425983 (branch 13824399615 3 (branch 13824425727 3 3)) (branch 14471971327 (branch 14471971263 19571 3) (branch 14472183295 11 5))))) (branch 17179737855 (branch 17176690693 (branch 16626212607 (branch 16622094591 11549 (branch 16623997071 3 3)) (branch 16626212863 3 (branch 16894926847 13 929))) (branch 17177640975 (branch 17176722943 263 (branch 17176723455 23 3)) (branch 17177772031 (branch 17177739267 3 3) (branch 17179737823 7 59)))) (branch 17984585727 (branch 17179836415 (branch 17179738111 3 (branch 17179835391 61 3)) (branch 17179869183 (branch 17179869175 5 5) (branch 17687439423 3 3))) (branch 20996685567 (branch 20995636735 3 (branch 20995637247 5 3)) (branch 27643788487 (branch 26757810915 3 3) (branch 27648799231 7 4733)))))) (branch 57887885055 (branch 34355544063 (branch 33248247807 (branch 33244189183 (branch 28944366591 3 (branch 33244189167 3 3)) (branch 33247994143 21179 (branch 33248247805 7 5))) (branch 34353381387 (branch 33252425215 3 (branch 33252425727 5 3)) (branch 34353446911 (branch 34353445887 3 3) (branch 34355281951 7 53)))) (branch 34359738367 (branch 34359476223 (branch 34359475647 3 (branch 34359475711 3 11)) (branch 34359672831 (branch 34359670783 3 33773) (branch 34359738351 3 3))) (branch 41991273471 (branch 35374878847 31 (branch 35969171455 7 5)) (branch 55297703935 (branch 41993371135 3 5) (branch 57887885053 5 17))))) (branch 68719476735 (branch 68706891775 (branch 66492674053 (branch 57888733183 3 (branch 66488378335 17 5)) (branch 66504851455 (branch 66504850431 13 3) (branch 68706762775 5 5))) (branch 68718951295 (branch 68706893823 5 (branch 68711088127 3 11)) (branch 68719345663 (branch 68718951423 5 3) (branch 68719476703 20897 17)))) (branch 137413525551 (branch 115775770107 (branch 83982546943 3 (branch 83986742271 118691 3)) (branch 132985348107 (branch 115775770111 3 41) (branch 133009702911 3 3))) (branch 137438691327 (branch 137413787647 3 (branch 137437902591 19 3)) (branch 137438953471 (branch 137438953407 3 3) (branch 167965093887 223 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%2097151
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 223549985552565792828690015277512
  let w1 : ℕ := 20286124708599206022385489104170
  let w2 : ℕ := 101412827781409042953011470934421
  let w3 : ℕ := 6338301382155062435152289454735
  let w4 : ℕ := 32263427269404441911881550996559720
  let w5 : ℕ := 8401774903859313874083861870757
  let w6 : ℕ := 21242422569019207310216732955271242
  let w7 : ℕ := 298734650468461244290555849806758
  let w8 : ℕ := 1504844853935999501966120206248
  let w9 : ℕ := 27043264923104703563791791050683
  let w10 : ℕ := 845106860923600946693433633216
  let w11 : ℕ := 2596475286622014875841085487422540
  let w12 : ℕ := 18403798403091338408392928323
  let w13 : ℕ := 80482189130889089126462870081
  let w14 : ℕ := 180082172515067551619828606171
  let w15 : ℕ := 13226277735804004384794444302604634
  let w16 : ℕ := 67309340371765187449099866964627399
  let w17 : ℕ := 2150857760909232080929456473400531
  let w18 : ℕ := 177026841620504199605639318315820
  let w19 : ℕ := 6549318159496930940411565143565
  let w20 : ℕ := 432692367722428817632618386793450
  let w21 : ℕ := 348491649671741428494618800859
  let w22 : ℕ := 177141747835415205685716449572510
  let w23 : ℕ := 86734538106015982103988165233
  let w24 : ℕ := 34874486909112557773621326873
  let w25 : ℕ := 1837891757211080738249270816200
  let w26 : ℕ := 27489042845096154953639741140359
  let w27 : ℕ := 206205319752004076863984535436
  let w28 : ℕ := 71314462396884861482503284377
  let w29 : ℕ := 2305843009213693950
  let w30 : ℕ := 277543063548207326736313989353448
  let w31 : ℕ := 217549172893706387034710965181870
  let w32 : ℕ := 163456821083294266808391638162766
  let w33 : ℕ := 256586823980414890998391334736681
  let w34 : ℕ := 12151449405503080559104188233
  let w35 : ℕ := 367883691018836625849149376812
  let w36 : ℕ := 7951640352394545937691918967
  let w37 : ℕ := 822704008865496303236208166800
  let w38 : ℕ := 687762399819681027936289931463
  let w39 : ℕ := 93743275454830122070223673155
  let w40 : ℕ := 41153424551959111855037540077
  let w41 : ℕ := 284762029305262189177289329558432
  let w42 : ℕ := 274817976692918376901635915904224
  let w43 : ℕ := 2392120601047673511154206558239
  let w44 : ℕ := 971445702747023715214361586399
  let w45 : ℕ := 289717038229167974743482929547577
  let w46 : ℕ := 265230802445377366263804608716958
  let w47 : ℕ := 188417060918362992445964789530
  let w48 : ℕ := 1397730436904536034451649318788879
  let w49 : ℕ := 1050890847918756509482405260661
  let w50 : ℕ := 5396944324620144009504040514164
  let w51 : ℕ := 2714235990345309774831008477440
  let w52 : ℕ := 743552642634178270534836412678
  let w53 : ℕ := 12149729157182973547097095503044
  let w54 : ℕ := 41545982319645128315389038509163586
  let w55 : ℕ := 200018895106540887827227564946
  let w56 : ℕ := 27840594293397291481119547458
  let w57 : ℕ := 2832434991710424800278807384850675
  let w58 : ℕ := 11324720386438474210668509060195778
  let w59 : ℕ := 649116964274299081661562579689115
  let w60 : ℕ := 46626605662204521420626471449387
  let w61 : ℕ := 387820413141659016766245628239
  let w62 : ℕ := 31936582178870877120225417264834
  let w63 : ℕ := 9139881734624527295184717031245034
  let w64 : ℕ := 120066132211530743784676575581549
  let w65 : ℕ := 164073697122456509399949809763382
  let w66 : ℕ := 8054973770172528428532953188111451
  let w67 : ℕ := 1122982171479918923559226733650
  let w68 : ℕ := 73673128519709008205761677364424
  let w69 : ℕ := 6617643848733251375638875801281
  let w70 : ℕ := 93556583130194446790441394522208
  let w71 : ℕ := 13521712923070810754975254200588
  let w72 : ℕ := 6267345070328273830008096721247424
  let w73 : ℕ := 5654426967308775175908690549
  let w74 : ℕ := 499663545755339340174083118237958
  let w75 : ℕ := 15547942267913134432227535114
  let w76 : ℕ := 16481449437249621481617877696938
  let w77 : ℕ := 747313230837892752465188593365
  let w78 : ℕ := 2390676150503232940293732353188
  let w79 : ℕ := 13778478602658617404536407707471
  let w80 : ℕ := 1874183878382959269953807854274
  let w81 : ℕ := 11752006649325951005247513778087
  let w82 : ℕ := 9249933973467690674371700265564
  let w83 : ℕ := 675221906810302857129744400605
  let w84 : ℕ := 1263925976532542166032595630191561
  let w85 : ℕ := 416866086218374742539541371394826
  let w86 : ℕ := 71698812908637024273642968284
  let w87 : ℕ := 90553960279774611590608745940
  let w88 : ℕ := 147112425103417855723512277123403
  let w89 : ℕ := 84193953759447033422964566916636
  let w90 : ℕ := 11182096116491027684380224357785424
  let w91 : ℕ := 27300096511679455986973465220179
  let w92 : ℕ := 274536058131125059640714056456
  let w93 : ℕ := 2931156604238367696716595163571564
  let w94 : ℕ := 18733889392256026396354030358498581
  let w95 : ℕ := 171556535691401469517004298086383517
  let w96 : ℕ := 449065289955669777334125065729209
  let w97 : ℕ := 86349755419581440428998731821463
  let w98 : ℕ := 79243276877594227969043303929
  let w99 : ℕ := 211651308730800859347285367575125872
  let w100 : ℕ := 694665044923738980758178726657225
  let w101 : ℕ := 82687195339956864222284468759307
  let w102 : ℕ := 78966116123321265440932374636656
  let w103 : ℕ := 1503850937009724773784768057451445
  let w104 : ℕ := 18062447100935596015432920713
  let w105 : ℕ := 46636354013204331397777471038601
  let w106 : ℕ := 181489397905024051905230534910396
  let w107 : ℕ := 48454270823432067759102877084
  let w108 : ℕ := 222310586478881989272206801652990
  let w109 : ℕ := 453663246467947242034317286667594
  let w110 : ℕ := 5395499883782845475061352730822
  let w111 : ℕ := 145495236171972250343179865217213
  let w112 : ℕ := 176386043124262171792930097347421
  let w113 : ℕ := 3779317775367828706394100251791
  let w114 : ℕ := 4766073419975482981601269460790
  let w115 : ℕ := 121153322230041052370062152572005
  let w116 : ℕ := 19135657609802061841146107441166
  let w117 : ℕ := 581874278090848929657464663075
  let w118 : ℕ := 399693769751202746469768927105
  let w119 : ℕ := 201204847804526405565778034323535
  let w120 : ℕ := 44337360157884421569865529197237
  let w121 : ℕ := 468027404914113914755420806267145
  let w122 : ℕ := 3920123115535441494209651714572695
  let w123 : ℕ := 226824653703511990722231358607
  let w124 : ℕ := 176924329562654222636919832400235
  let w125 : ℕ := 116539371196797899911634197191
  let w126 : ℕ := 4203131180277091897670260877116
  let w127 : ℕ := 2791643080142565626872511699661
  let w128 : ℕ := 16235864751957044988361488405047
  let w129 : ℕ := 454728110376420883115422612946951
  let w130 : ℕ := 791589977763004949062452561301430
  let w131 : ℕ := 901301336453316062722732559861
  let w132 : ℕ := 7149127153050323661293143507687354
  let w133 : ℕ := 22999822029127304052948604760511539
  let w134 : ℕ := 17416166634158990789777823732442
  let w135 : ℕ := 7190481931386578976066575256355512
  let w136 : ℕ := 1272004170270152373935189802676
  let w137 : ℕ := 2007330255208095012886591129953
  let w138 : ℕ := 12763061602720719519283408939173273
  let w139 : ℕ := 10695490151685136598933683501179244
  let w140 : ℕ := 457522665331603049554178021703754258
  let w141 : ℕ := 4431855629529277618396826807083
  let w142 : ℕ := 12415779742101750652295478741109
  let w143 : ℕ := 1563445579446441120627131792159708
  let w144 : ℕ := 54659443726759049628684379958520314
  let w145 : ℕ := 35044528004216113641954130528503421
  let w146 : ℕ := 5148850291590710458069793875406925
  let w147 : ℕ := 52717021946001596846694830463585
  let w148 : ℕ := 86448538204952455530776463294627
  let w149 : ℕ := 1405959905221651431394958062508210
  let w150 : ℕ := 99048049565126061611277607289
  let w151 : ℕ := 2879861766589085197245120168622
  let w152 : ℕ := 48599356510168076860855118415372
  let w153 : ℕ := 56199331777109514639464819249
  let w154 : ℕ := 62106559411422424963088596674338
  let w155 : ℕ := 6791594646188501255664359352768
  let w156 : ℕ := 8313865718392320049435605307462056
  let w157 : ℕ := 1946541187295936301841240840282
  let w158 : ℕ := 789001243633896781632159815333
  let w159 : ℕ := 3947751555120433700479423264654229
  let w160 : ℕ := 15456139485871114801207058840469123
  let w161 : ℕ := 2492874587338928832276264138487116
  let w162 : ℕ := 4109119711128937784442622364978430
  let w163 : ℕ := 550841819908286957385323012061858268
  let w164 : ℕ := 10379842202389606303979947150406254
  let w165 : ℕ := 82497954880749600336406740897956
  let w166 : ℕ := 1549985956582056473574267025023322
  let w167 : ℕ := 2333866052156969646792884959669
  let w168 : ℕ := 6919824441706933674903398219253040
  let w169 : ℕ := 2764801314739993454811378799769
  let w170 : ℕ := 5215614961312914235448624487405059
  let w171 : ℕ := 34683740307855139156060467750403
  let w172 : ℕ := 2831498133352237011615107715102813
  let w173 : ℕ := 91868889557488786032228565721319712
  let w174 : ℕ := 4890526993388262227080380614700
  let w175 : ℕ := 24264287430186713025055234414701099
  let w176 : ℕ := 54615580370175032742210060552194261
  let w177 : ℕ := 1473961678312349986894278501333
  let w178 : ℕ := 31802090366442847052651832470258712
  (branch 1125474 (branch 640052 (branch 390558 (branch 238987 (branch 105854 (branch 89705 (branch 46375 (offerAt 23170 ⟨28265983,755091229,2147483646,w131,[(2503,7335955366624127078699507277204),(7927,3382933230611487299401476722798),(8191,1714871906579141187417155155232),(55207,w131),(131071,w3),(524287,w131)]⟩) (offerAt 46375 ⟨16381,232183,131070,w93,[(2143,w93),(2503,w6),(7933,w132),(13183,w93),(16381,w93)]⟩)) (branch 92827 (offerAt 89705 ⟨34303,486907,131070,w48,[(67,w48),(2503,w48),(7927,w48),(13183,w48)]⟩) (offerAt 92827 ⟨41007103,647607442,2147483646,w49,[(103,w5),(991,w49),(16381,w49),(20023,w49),(131071,w3),(524287,w25),(2195383,w49)]⟩))) (branch 150843 (branch 135499 (offerAt 105854 ⟨108003121,3779189935,2147483646,w14,[(103,w14),(991,w14),(524287,w14),(2195383,w14),(33548287,w14),(41007103,w14),(67108351,w10)]⟩) (offerAt 135499 ⟨16381,273004,131070,w161,[(67,w15),(103,w162),(991,w161),(2503,w6),(8191,w11)]⟩)) (branch 194691 (offerAt 150843 ⟨4194271,126101863,2147483646,w50,[(313,w26),(991,w50),(2143,w50),(8191,w50),(13183,w26),(131071,w3),(1048573,w50)]⟩) (offerAt 194691 ⟨2143,36328,8190,w94,[(67,w94),(79,w16),(127,w94),(823,w94),(991,85854010933828351195142177691311975)]⟩)))) (branch 316911 (branch 258041 (branch 241780 (offerAt 238987 ⟨108003121,3300422776,2147483646,w27,[(103,w8),(20023,w27),(131071,w27),(274423,w8),(524287,w27),(2029567,w27),(33548287,w27)]⟩) (offerAt 241780 ⟨5223727,250738969,2147483646,w51,[(103,w5),(991,w51),(16381,w1),(274423,w51),(1048573,w51),(1281463,w51)]⟩)) (branch 307118 (offerAt 258041 ⟨2503,29590,8190,w133,[(31,w95),(103,w4),(313,w133),(2143,w133)]⟩) (offerAt 307118 ⟨41007103,915287896,2147483646,w52,[(103,w5),(991,w52),(16381,w52),(131071,w3),(524287,w25),(2195383,w52),(41007103,w52)]⟩))) (branch 359093 (branch 329357 (offerAt 316911 ⟨198815659,9543151711,2147483646,w28,[(991,w28),(2195383,w28),(33548287,w28),(41007103,w28),(67108351,w10),(108003121,w28)]⟩) (offerAt 329357 ⟨2562943,56014807,2147483646,w53,[(16381,w1),(20023,w53),(34303,w53),(131071,w2),(210943,w53),(2029567,w53)]⟩)) (branch 359261 (offerAt 359093 ⟨1048573,39076609,2147483646,w134,[(313,w26),(991,w0),(2143,w134),(8191,w134),(13183,w26),(131071,w2),(524287,w9)]⟩) (branch 375130 (offerAt 359261 ⟨131071,1515514,524286,w96,[(67,w96),(103,w17),(2503,w96),(7927,w96),(8191,w11)]⟩) (offerAt 375130 ⟨524287,7881490,2147483646,w97,[(103,w97),(991,w0),(16381,w97),(20023,w18),(34303,w97),(131071,w2)]⟩)))))) (branch 453292 (branch 417802 (branch 411327 (branch 410907 (offerAt 390558 ⟨2147483647,36979579918,w29,w12,[(103,w12),(20023,w12),(274423,w12),(524287,w12),(2029567,w12),(33548287,w12),(67108351,w12)]⟩) (offerAt 410907 ⟨8191,94648,131070,w135,[(103,w4),(2143,w135),(2503,w6),(3967,w135),(8191,w54)]⟩)) (branch 416185 (offerAt 411327 ⟨33548287,535033414,2147483646,w136,[(103,w5),(2143,w137),(16381,w136),(2029567,w19),(5128063,w136)]⟩) (offerAt 416185 ⟨108003121,3402502216,2147483646,w55,[(103,w8),(16381,w55),(20023,w55),(274423,w8),(524287,w55),(64946143,w55),(67108351,w10)]⟩))) (branch 428078 (branch 426342 (offerAt 417802 ⟨7927,53323,8190,w138,[(67,w15),(103,w4),(313,w138),(991,w138)]⟩) (offerAt 426342 ⟨8191,63631,131070,w139,[(103,w4),(2143,w139),(2503,w6),(3967,w139)]⟩)) (branch 450954 (offerAt 428078 ⟨2147483647,24445050514,w29,w56,[(16381,w98),(131071,w98),(524287,w56),(41007103,w56),(64946143,w56),(226124551,w56)]⟩) (offerAt 450954 ⟨157,3229,8190,210766408746322987589578573819614873,[(31,w140),(67,w99),(79,628324337696179620218770647386468987),(103,w163)]⟩)))) (branch 516796 (branch 485996 (branch 475111 (offerAt 453292 ⟨131071,979702,524286,w100,[(67,w100),(103,w17),(991,w100),(16381,w100),(20023,w57)]⟩) (offerAt 475111 ⟨8252977,153562027,2147483646,w141,[(103,w5),(2143,w141),(16381,w1),(40063,w141),(2029567,w19)]⟩)) (branch 515025 (offerAt 485996 ⟨524287,8230594,2147483646,w101,[(67,w101),(991,w0),(13183,w101),(131071,w2),(160183,w7),(524221,w101),(524287,w20)]⟩) (offerAt 515025 ⟨8191,65566,131070,w164,[(67,w15),(103,w4),(313,w58),(7927,w164)]⟩))) (branch 572719 (branch 556241 (offerAt 516796 ⟨160183,2452105,524286,w30,[(991,w30),(16381,w30),(20023,w30),(55207,w30),(131071,w30)]⟩) (offerAt 556241 ⟨262111,3128326,524286,w31,[(67,w31),(2503,w31),(7927,w31),(8191,w59),(131071,w31),(210943,w31)]⟩)) (branch 597149 (offerAt 572719 ⟨2029567,54814498,2147483646,w142,[(103,41231469192382755872751703772663),(991,w142),(2143,w142),(16381,w1),(40063,88475856005933045626097203770339)]⟩) (branch 638281 (offerAt 597149 ⟨13183,435298,131070,w143,[(103,w17),(313,w58),(2143,w143),(7927,w143)]⟩) (offerAt 638281 ⟨524287,14596060,2147483646,w60,[(313,w60),(991,w0),(2143,w60),(13183,w60),(524221,w60),(524287,w20)]⟩))))))) (branch 919310 (branch 752577 (branch 671195 (branch 663810 (branch 648081 (offerAt 640052 ⟨67108351,1754845054,2147483646,w61,[(103,2396403977608250980849208105205),(16381,w61),(20023,w61),(131071,w61),(274423,w8),(524287,1279379536813910495649333527196),(64946143,w61)]⟩) (offerAt 648081 ⟨823,12451,8190,w144,[(31,w140),(67,w99),(79,w16),(103,w144),(127,w144)]⟩)) (branch 668157 (offerAt 663810 ⟨524287,8618440,2147483646,w102,[(103,w102),(991,w0),(16381,w102),(34303,w102),(160183,w7),(524287,w20)]⟩) (offerAt 668157 ⟨1048447,21309880,2147483646,w62,[(2503,w62),(7927,w62),(8191,w62),(55207,w62),(131071,w2)]⟩))) (branch 718872 (branch 694309 (offerAt 671195 ⟨8191,74461,131070,w63,[(79,w16),(127,w63),(823,w63),(2143,w63),(7927,w63)]⟩) (offerAt 694309 ⟨991,19420,8190,w145,[(31,w95),(67,w99),(79,w16),(127,w145),(823,w145)]⟩)) (branch 750106 (offerAt 718872 ⟨64946143,1952886775,2147483646,w21,[(16381,w21),(20023,w21),(131071,w3),(274423,w21),(524287,w21),(2029567,w21),(54001663,w21)]⟩) (offerAt 750106 ⟨524287,5668249,2147483646,w64,[(67,w64),(991,w0),(13183,w64),(131071,w64),(160183,w7),(524221,w64)]⟩)))) (branch 850080 (branch 772429 (branch 767228 (offerAt 752577 ⟨13183,132178,131070,w146,[(103,w146),(2143,w146),(2503,w6),(7933,w132),(8191,w54)]⟩) (offerAt 767228 ⟨524287,12909772,2147483646,w147,[(103,w165),(991,w0),(16381,w147),(20023,w18),(34303,w147),(131071,w2),(524287,w20)]⟩)) (branch 823361 (offerAt 772429 ⟨160183,4147921,524286,w65,[(67,w65),(7927,w65),(13183,w65),(131071,w65),(160183,w7)]⟩) (offerAt 823361 ⟨20023,452548,131070,w103,[(67,w15),(103,4432623123078691438014966572952973),(991,w103),(2503,w103),(16381,w103)]⟩))) (branch 859152 (branch 853909 (offerAt 850080 ⟨262111,4163575,524286,w32,[(67,w32),(2503,w32),(7927,w32),(131071,w32),(210943,w32),(262111,730258848481341800026469581979626)]⟩) (offerAt 853909 ⟨131071,2652376,524286,w33,[(103,w17),(313,w33),(991,w33),(2143,w33),(16381,w33),(131071,w33)]⟩)) (branch 890813 (offerAt 859152 ⟨524287,7872484,2147483646,w148,[(991,w0),(16381,w148),(20023,w18),(210943,w148),(274423,w22)]⟩) (branch 915376 (offerAt 890813 ⟨2147483647,56006877133,w29,w34,[(103,w34),(20023,w104),(131071,w34),(274423,w104),(524287,w34),(33548287,w34),(64946143,w34)]⟩) (offerAt 915376 ⟨67108351,1849945378,2147483646,w35,[(103,w25),(991,w35),(131071,w35),(524287,w25),(2195383,w35),(33548287,w35),(41007103,w35)]⟩)))))) (branch 987959 (branch 955409 (branch 929005 (branch 927892 (offerAt 919310 ⟨524287,14593009,2147483646,w105,[(313,w105),(991,w0),(2143,w105),(8191,w59),(13183,w105),(131071,w2)]⟩) (offerAt 927892 ⟨16381,484057,131070,w149,[(103,w17),(313,w58),(991,w149),(2143,w149),(8191,w11)]⟩)) (branch 937342 (offerAt 929005 ⟨8191,84490,131070,w66,[(79,w16),(127,w66),(823,w66),(991,w66),(2143,w66),(8191,w54)]⟩) (offerAt 937342 ⟨33548287,606033427,2147483646,w67,[(103,w5),(991,w67),(16381,w67),(131071,w3),(274423,w8),(2562943,w67),(16777183,w67)]⟩))) (branch 965020 (branch 959007 (offerAt 955409 ⟨226124551,8456091232,2147483646,w13,[(103,w13),(16381,w13),(131071,w13),(274423,w13),(524287,w13),(41007103,w13),(64946143,w13)]⟩) (offerAt 959007 ⟨2147483647,85587967222,w29,w36,[(7927,35013167064302443096639418627),(8191,w36),(524287,19571446306479437249907204465),(28265983,w36),(67108351,w36),(82018303,w36),(2147483647,w36)]⟩)) (branch 980630 (offerAt 965020 ⟨262111,3749887,524286,w106,[(2503,w106),(7927,w106),(8191,w59),(55207,w106)]⟩) (offerAt 980630 ⟨334416799,14045505634,2147483646,w107,[(8191,w150),(131071,w150),(524287,w107),(28265983,w107),(39682561,w107)]⟩)))) (branch 1065792 (branch 1001959 (branch 997962 (offerAt 987959 ⟨524287,9237625,2147483646,w68,[(313,w68),(991,w0),(2143,w68),(13183,w68),(262111,w68),(524287,w20)]⟩) (offerAt 997962 ⟨210943,3061324,524286,w108,[(103,w108),(991,w0),(16381,w108),(20023,w108),(34303,w166)]⟩)) (branch 1042447 (offerAt 1001959 ⟨131071,1500154,524286,w109,[(67,w109),(7927,w109),(13183,w109),(20023,w57)]⟩) (offerAt 1042447 ⟨4194271,126135622,2147483646,w110,[(313,w26),(991,w110),(2143,w110),(13183,w26),(131071,w3),(524287,w9),(1048447,w110)]⟩))) (branch 1080786 (branch 1067647 (offerAt 1065792 ⟨2562943,102840943,2147483646,w69,[(16381,w1),(34303,w69),(131071,w2),(210943,w69),(2029567,w69),(2562943,w69)]⟩) (offerAt 1067647 ⟨524287,7274365,2147483646,w70,[(67,w70),(991,w0),(2503,w70),(13183,w70),(16381,w70),(131071,w2),(524287,w20)]⟩)) (branch 1082641 (offerAt 1080786 ⟨274423,4677574,524286,w111,[(991,w0),(16381,w111),(20023,w18),(34303,w111),(210943,w111)]⟩) (branch 1092245 (offerAt 1082641 ⟨33548287,827229145,2147483646,w37,[(991,w37),(16381,w37),(274423,w37),(524287,w37),(4124737,w37),(4194271,w71)]⟩) (offerAt 1092245 ⟨160183,3858382,524286,w112,[(991,w0),(16381,w112),(55207,w112),(131071,w112),(160183,w7)]⟩)))))))) (branch 1593795 (branch 1367128 (branch 1199114 (branch 1163288 (branch 1147902 (branch 1138165 (offerAt 1125474 ⟨8191,108589,131070,w72,[(79,w16),(127,w72),(823,w72),(2143,w72),(7927,w72),(8191,w54)]⟩) (offerAt 1138165 ⟨2147483647,120359629327,w29,w73,[(103,8143585540018036454133832053),(20023,w104),(131071,8266256165145158761470738205),(274423,w104),(524287,w73),(33548287,w73),(64946143,w73),(2147483647,w73)]⟩)) (branch 1157702 (offerAt 1147902 ⟨131071,1362046,524286,w74,[(67,w74),(103,w17),(991,w74),(16381,w74),(20023,w57),(131071,w74)]⟩) (offerAt 1157702 ⟨5128063,180076081,2147483646,w113,[(991,w113),(16381,w1),(40063,w113),(1765831,w113)]⟩))) (branch 1173592 (branch 1169420 (offerAt 1163288 ⟨2147483647,43772013178,w29,w75,[(7927,31215016106543148849371610553),(8191,w75),(524287,23369597264238731497175012538),(28265983,w75),(67108351,w75),(82018303,w75)]⟩) (offerAt 1169420 ⟨2974865,142793590,2147483646,w114,[(16381,w1),(34303,w114),(160183,w114),(210943,w114),(524287,w9),(2029567,w19)]⟩)) (branch 1176623 (offerAt 1173592 ⟨2096893,41292772,2147483646,w76,[(2503,w76),(7927,w76),(55207,w76),(131071,w2),(1048447,w76)]⟩) (offerAt 1176623 ⟨33548287,989534662,2147483646,w38,[(991,w38),(16381,w38),(34303,w38),(210943,w38),(524287,w38),(1281463,w167)]⟩)))) (branch 1279180 (branch 1224622 (branch 1212071 (offerAt 1199114 ⟨8191,98350,131070,w168,[(67,w15),(103,w4),(313,w58),(7927,w168),(8191,w54)]⟩) (offerAt 1212071 ⟨524287,5617384,2147483646,w115,[(103,w115),(991,w0),(16381,w115),(34303,w115),(160183,w7)]⟩)) (branch 1238559 (offerAt 1224622 ⟨33548287,910682035,2147483646,w77,[(103,w5),(991,w77),(131071,w3),(274423,w8),(2562943,w77),(16777183,w77),(33548287,w77)]⟩) (offerAt 1238559 ⟨8252557,284674582,2147483646,w78,[(313,w169),(991,w78),(2143,w78),(13183,w78),(524287,w9),(1048447,w78),(4194271,w71)]⟩))) (branch 1343489 (branch 1287783 (offerAt 1279180 ⟨8252977,236318542,2147483646,w151,[(2143,w151),(16381,w1),(2029567,w19),(8252977,w151)]⟩) (offerAt 1287783 ⟨2029567,49393315,2147483646,w79,[(103,w79),(991,w79),(16381,w1),(160183,w79),(274423,w22),(1048573,w79)]⟩)) (branch 1346058 (offerAt 1343489 ⟨151247455,7259877901,2147483646,w39,[(16381,w39),(20023,w39),(274423,w39),(64946143,w39),(67108351,w10),(108003121,w39)]⟩) (branch 1361045 (offerAt 1346058 ⟨2029567,35565265,2147483646,w116,[(991,w116),(16381,w1),(20023,w18),(34303,w116),(131071,w2),(210943,w116)]⟩) (offerAt 1361045 ⟨306245487,16537256407,2147483646,w40,[(16381,w98),(131071,w98),(274423,w40),(524287,w40),(2029567,w40),(41007103,w40),(54001663,w40)]⟩)))))) (branch 1452787 (branch 1426264 (branch 1388569 (branch 1377208 (offerAt 1367128 ⟨210943,2389942,524286,w41,[(67,w41),(103,w41),(2503,w41),(7927,w41),(8191,w11),(131071,w41)]⟩) (offerAt 1377208 ⟨8191,130486,131070,w170,[(67,w15),(103,w4),(991,w170),(2503,w6)]⟩)) (branch 1397711 (offerAt 1388569 ⟨16777183,363125914,2147483646,w80,[(103,w5),(991,w80),(16381,w1),(131071,w3),(274423,w80),(524287,w80),(2562943,w80)]⟩) (offerAt 1397711 ⟨2029567,57910513,2147483646,w81,[(991,w81),(16381,w1),(34303,w81),(160183,w81),(210943,w81),(524287,w9)]⟩))) (branch 1443169 (branch 1427146 (offerAt 1426264 ⟨226124551,7846525141,2147483646,w23,[(103,w23),(16381,w23),(274423,w23),(524287,w23),(2029567,w23),(41007103,w23),(67108351,w10)]⟩) (offerAt 1427146 ⟨64946143,1169607868,2147483646,w117,[(103,2299377045133656024403598587787),(16381,w117),(20023,w117),(131071,w3),(274423,w8),(524287,1376406469288505452094943044614),(2029567,w117)]⟩)) (branch 1448853 (offerAt 1443169 ⟨82018303,1702715392,2147483646,w118,[(2503,1383121792986898463768485867660),(7927,982247666694502128244920031055),(8191,1965675689930197845543636971610),(131071,w118),(524287,w118),(28265983,w118)]⟩) (offerAt 1448853 ⟨524287,19622011,2147483646,w171,[(103,w165),(991,w0),(16381,w171),(20023,w18),(131071,w2),(274423,w22)]⟩)))) (branch 1517901 (branch 1461292 (branch 1456861 (offerAt 1452787 ⟨524287,14003575,2147483646,w152,[(991,w0),(16381,w152),(20023,w18),(210943,w152),(274423,w22),(524287,w20)]⟩) (offerAt 1456861 ⟨13183,240355,131070,w172,[(67,w15),(103,w162),(2503,w6),(7927,w172)]⟩)) (branch 1488389 (offerAt 1461292 ⟨2195383,73575091,2147483646,w82,[(103,w82),(16381,w1),(274423,w82),(524287,w9),(1281463,w82),(2029567,w82)]⟩) (offerAt 1488389 ⟨54001663,1007912698,2147483646,w83,[(103,w25),(991,w83),(20023,w83),(131071,w3),(524287,w25),(2195383,w83),(33548287,w83)]⟩))) (branch 1528863 (branch 1525678 (offerAt 1517901 ⟨276366241,12109836760,2147483646,w153,[(2503,w153),(7927,87757987560067185459056993450),(8191,130606705348083732430869781490),(55207,62700948053375028090095527486),(131071,w150),(16777183,w153)]⟩) (offerAt 1525678 ⟨524287,10958017,2147483646,w154,[(103,w154),(991,w0),(16381,w154),(160183,w7),(274423,w22)]⟩)) (branch 1534799 (offerAt 1528863 ⟨262111,3382447,524286,w119,[(67,w119),(991,w0),(8191,w59),(13183,w119),(131071,w119),(160183,w7)]⟩) (branch 1563674 (offerAt 1534799 ⟨4124737,100206913,2147483646,w155,[(103,w5),(991,w155),(16381,w1),(20023,11064176252224739530411219999016),(131071,w2),(274423,w155),(524287,w9)]⟩) (offerAt 1563674 ⟨8191,81859,131070,w156,[(103,w4),(2143,w156),(2503,w6),(7933,w156)]⟩))))))) (branch 1849470 (branch 1698361 (branch 1631637 (branch 1611638 (branch 1607816 (offerAt 1593795 ⟨313,7408,8190,w173,[(31,w140),(67,w99),(103,w163),(157,w173)]⟩) (offerAt 1607816 ⟨34303,538453,131070,w84,[(67,w84),(991,w84),(2503,w84),(8191,w11),(13183,w84)]⟩)) (branch 1615320 (offerAt 1611638 ⟨131071,2476420,524286,w42,[(67,w42),(991,w42),(2503,w42),(13183,w42),(16381,w42)]⟩) (offerAt 1615320 ⟨8252557,284502685,2147483646,w43,[(313,w169),(991,w43),(2143,w43),(8191,w43),(13183,w43),(1048573,w43),(4194271,w71)]⟩))) (branch 1649907 (branch 1638091 (offerAt 1631637 ⟨524287,15349690,2147483646,w120,[(991,w0),(16381,w120),(34303,w120),(160183,w7),(210943,w120)]⟩) (offerAt 1638091 ⟨4194271,139159795,2147483646,w174,[(2503,5507217594952775358345017893570),(7927,5211671002282839019755966106431),(55207,16051442890215052740188056751002),(2096893,w174),(4194271,w71)]⟩)) (branch 1685712 (offerAt 1649907 ⟨2503,28048,8190,w175,[(31,w95),(67,w176),(103,w4),(2503,w175)]⟩) (offerAt 1685712 ⟨131071,1454113,524286,w121,[(991,w121),(16381,w121),(20023,w57),(55207,w121)]⟩)))) (branch 1800449 (branch 1749426 (branch 1745555 (offerAt 1698361 ⟨16381,173608,131070,w122,[(2143,w122),(2503,w6),(7933,w132),(8191,w122),(13183,w122)]⟩) (offerAt 1745555 ⟨131071,1632574,524286,w85,[(103,w17),(313,w85),(991,w85),(2143,w85),(16381,w85)]⟩)) (branch 1750294 (offerAt 1749426 ⟨16777183,700568989,2147483646,w44,[(991,w44),(2143,w44),(524287,w44),(1048447,w44),(4194271,w71),(8252557,w44)]⟩) (offerAt 1750294 ⟨82018303,3000400189,2147483646,w123,[(7927,w177),(8191,w177),(131071,w123),(524287,w123),(28265983,w123),(82018303,691476484815443338565329411582)]⟩))) (branch 1815604 (branch 1809843 (offerAt 1800449 ⟨16777183,349627708,2147483646,w157,[(103,w5),(16381,w1),(1281463,w167),(2029567,w19),(2195383,w157),(16777183,w157)]⟩) (offerAt 1809843 ⟨197749883,9491994445,2147483646,w86,[(16381,w86),(160183,86439415899141487458152981083),(1048573,178263875684510432881925356082),(2029567,w86),(2195383,w86),(54001663,w86)]⟩)) (branch 1833048 (offerAt 1815604 ⟨262111,3846643,524286,w124,[(313,w124),(991,w0),(2143,w124),(8191,w59),(13183,w124)]⟩) (branch 1841924 (offerAt 1833048 ⟨2503,21400,8190,w178,[(31,w95),(67,w176),(103,w4),(313,w178)]⟩) (offerAt 1841924 ⟨178942169,7515571177,2147483646,w87,[(2503,w87),(524287,w87),(28265983,w87),(67108351,w10),(129860113,w87)]⟩)))))) (branch 2000439 (branch 1941247 (branch 1859277 (branch 1854090 (offerAt 1849470 ⟨54001663,862564843,2147483646,w158,[(103,w137),(2143,w137),(2029567,w19),(5128063,w158),(33548287,w158)]⟩) (offerAt 1854090 ⟨164016583,5839783816,2147483646,w125,[(7927,w125),(524287,w125),(28265983,w125),(67108351,w10),(164016583,324169171610695740056400264551)]⟩)) (branch 1905260 (offerAt 1859277 ⟨4194271,161918509,2147483646,w126,[(991,w126),(16381,w1),(131071,w3),(274423,w126),(524287,w9),(4124737,w126)]⟩) (offerAt 1905260 ⟨524221,4626154,524286,w88,[(67,w88),(991,w0),(13183,w88),(131071,w88),(160183,w7),(262111,w88)]⟩))) (branch 1963360 (branch 1945160 (offerAt 1941247 ⟨16777183,243786442,2147483646,w127,[(103,w5),(16381,w1),(524287,w127),(1281463,w127),(2029567,w19),(2195383,w127)]⟩) (offerAt 1945160 ⟨524287,8083297,2147483646,w89,[(313,w89),(991,w0),(2143,w89),(13183,w89),(524221,w89)]⟩)) (branch 1963913 (offerAt 1963360 ⟨8191,172393,131070,w159,[(103,w4),(313,w58),(991,w159),(2143,w159)]⟩) (branch 1986915 (offerAt 1963913 ⟨536866807,19514688076,2147483646,w24,[(16381,w24),(524287,w24),(2029567,w24),(41007103,w24),(67108351,w24),(226124551,w24)]⟩) (offerAt 1986915 ⟨8191,60862,131070,w90,[(79,w16),(127,w90),(823,w90),(991,w90),(2143,w90)]⟩))))) (branch 2035250 (branch 2027235 (branch 2001468 (offerAt 2000439 ⟨2029567,41917369,2147483646,w128,[(103,w128),(991,w128),(16381,w1),(274423,w22),(524287,w9),(1281463,w128)]⟩) (offerAt 2001468 ⟨1281463,24929023,2147483646,w91,[(103,w91),(991,w0),(16381,w91),(160183,w91),(274423,w22),(524287,w91)]⟩)) (branch 2031918 (offerAt 2027235 ⟨160183,2349067,524286,w45,[(67,w45),(991,w45),(8191,w11),(13183,w45),(20023,w45),(131071,w45)]⟩) (offerAt 2031918 ⟨131071,1496641,524286,w129,[(67,w129),(991,w129),(8191,w11),(13183,w129),(20023,w57)]⟩))) (branch 2051266 (branch 2046226 (offerAt 2035250 ⟨34303,859744,131070,w130,[(991,w130),(2503,w130),(8191,w11),(13183,w130),(34303,w166)]⟩) (offerAt 2046226 ⟨67108351,2478963013,2147483646,w92,[(103,2453046155113517959411973891096),(16381,w92),(131071,w92),(274423,w8),(524287,1222737359308643517086567741304),(2029567,w92),(41007103,w92)]⟩)) (branch 2075318 (offerAt 2051266 ⟨3967,44032,8190,w160,[(31,w160),(103,w4),(2143,w160),(2503,w6)]⟩) (branch 2089843 (offerAt 2075318 ⟨160183,2565934,524286,w46,[(67,w46),(7927,w46),(13183,w46),(20023,w46),(131071,w46)]⟩) (offerAt 2089843 ⟨164016583,3612012259,2147483646,w47,[(2503,w47),(7927,w47),(8191,w47),(524287,w47),(28265983,w47),(67108351,w10)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    19 start (by decide +kernel)
end OMA.Closed257Single.R0006

namespace OMA.Closed257Single.R0007
open OMA.Closed257Single.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
def start : State := ⟨13,[5,13],2,166147491299328,95332589587235⟩
def frontier : List State := [⟨103,[17,61,79,103],0,49366380621222924779520,24937112035458883925665⟩,⟨313,[13,17,61,127,313],0,3014356769698599069737287680,1510972787008539775765729885⟩,⟨103,[31,67,79,103],0,54143772294244498145280,27389942727471233164255⟩]
private def hint (q : ℕ) : ℕ :=
  let branch (cut left right : ℕ) := if q<cut then left else right
  (branch 40826943 (branch 63415 (branch 3903 (branch 471 (branch 155 (branch 95 (branch 51 (branch 33 (branch 25 3 5) (branch 35 3 (branch 39 5 3))) (branch 63 (branch 57 3 3) (branch 77 3 (branch 93 7 3)))) (branch 123 (branch 117 (branch 115 5 5) (branch 119 3 (branch 121 7 11))) (branch 135 (branch 129 3 (branch 133 3 7)) (branch 141 3 (branch 143 3 11))))) (branch 253 (branch 207 (branch 169 (branch 159 5 3) (branch 187 13 (branch 205 11 5))) (branch 235 (branch 231 3 3) (branch 243 5 (branch 247 3 13)))) (branch 315 (branch 259 (branch 255 11 3) (branch 267 7 (branch 309 3 3))) (branch 411 (branch 319 3 (branch 375 11 3)) (branch 415 3 (branch 441 5 3)))))) (branch 1263 (branch 831 (branch 543 (branch 507 (branch 495 3 3) (branch 511 3 (branch 535 7 5))) (branch 627 (branch 625 3 5) (branch 639 3 (branch 805 3 5)))) (branch 1071 (branch 975 (branch 973 3 7) (branch 1015 3 (branch 1023 5 3))) (branch 1251 (branch 1081 3 (branch 1083 23 3)) (branch 1255 3 (branch 1261 5 13))))) (branch 2511 (branch 1981 (branch 1645 (branch 1585 3 5) (branch 1647 5 (branch 1947 3 3))) (branch 2047 (branch 1983 7 (branch 2031 3 3)) (branch 2163 23 (branch 2167 3 11)))) (branch 3325 (branch 2527 (branch 2523 3 3) (branch 3291 7 (branch 3295 3 5))) (branch 3483 (branch 3327 5 (branch 3481 3 59)) (branch 3895 3 (branch 3901 5 47))))))) (branch 15855 (branch 7807 (branch 5047 (branch 4285 (branch 4063 (branch 3963 3 3) (branch 4081 17 (branch 4095 7 3))) (branch 4335 (branch 4287 5 3) (branch 5005 3 (branch 5007 5 3)))) (branch 6651 (branch 6591 (branch 6583 7 29) (branch 6601 3 (branch 6603 7 3))) (branch 7045 (branch 6655 3 (branch 6963 5 3)) (branch 7791 5 (branch 7803 3 3))))) (branch 10095 (branch 8655 (branch 8571 (branch 8127 37 3) (branch 8575 3 (branch 8653 5 17))) (branch 10015 (branch 8671 3 (branch 10011 13 3)) (branch 10045 5 (branch 10047 5 3)))) (branch 13303 (branch 13167 (branch 12661 3 11) (branch 13203 3 (branch 13207 3 47))) (branch 14091 (branch 13311 53 (branch 13927 3 19)) (branch 15615 3 (branch 15853 3 83)))))) (branch 31707 (branch 20091 (branch 17151 (branch 16383 (branch 16255 3 5) (branch 16405 3 (branch 17143 5 7))) (branch 17311 (branch 17307 3 3) (branch 17343 7 (branch 20031 3 3)))) (branch 26623 (branch 20191 (branch 20095 3 5) (branch 26335 61 (branch 26607 5 3))) (branch 31167 (branch 27855 79 (branch 31165 3 5)) (branch 31213 3 (branch 31215 7 3))))) (branch 40047 (branch 32767 (branch 32511 (branch 31711 3 19) (branch 32761 3 (branch 32763 181 3))) (branch 34615 (branch 32811 7 (branch 34287 3 3)) (branch 34623 5 (branch 40045 3 5)))) (branch 53215 (branch 40191 (branch 40183 3 11) (branch 40383 3 (branch 52671 3 3))) (branch 62335 (branch 53247 5 (branch 62331 3 3)) (branch 62427 5 (branch 62431 3 149)))))))) (branch 1109983 (branch 260095 (branch 124671 (branch 69231 (branch 65535 (branch 65023 (branch 63423 5 3) (branch 65523 7 (branch 65527 3 7))) (branch 68605 (branch 68575 3 5) (branch 68607 5 (branch 68833 3 17)))) (branch 80367 (branch 69375 (branch 69373 3 173) (branch 80091 3 (branch 80095 3 5))) (branch 105343 (branch 80767 3 (branch 84553 17 7)) (branch 106431 7 (branch 124663 3 7))))) (branch 138751 (branch 130047 (branch 124863 (branch 124855 3 5) (branch 126831 3 (branch 126847 3 7))) (branch 137667 (branch 131047 3 (branch 131055 7 3)) (branch 138463 3 (branch 138747 13 3)))) (branch 210687 (branch 160735 (branch 160191 89 3) (branch 161535 5 (branch 209041 3 7))) (branch 251713 (branch 212863 3 (branch 249711 7 3)) (branch 253663 7 (branch 253695 29 3)))))) (branch 550671 (branch 418083 (branch 276927 (branch 262141 (branch 262095 5 3) (branch 262143 11 (branch 275335 3 5))) (branch 277503 (branch 277495 3 5) (branch 320383 3 (branch 321471 7 3)))) (branch 507327 (branch 422401 (branch 421375 3 5) (branch 425727 7 (branch 503427 3 3))) (branch 524191 (branch 507391 3 (branch 520191 67 3)) (branch 524223 19 (branch 524283 3 3))))) (branch 901345 (branch 640767 (branch 554991 (branch 553855 3 5) (branch 555007 3 (branch 635761 71 7))) (branch 842751 (branch 642943 3 (branch 836167 7 71)) (branch 844803 3 (branch 851455 3 5)))) (branch 1040383 (branch 998847 (branch 998845 5 5) (branch 1014655 3 (branch 1014783 5 3))) (branch 1048575 (branch 1048383 17 (branch 1048567 3 13)) (branch 1101343 3 (branch 1107711 137 3))))))) (branch 8321547 (branch 2563071 (branch 2029311 (branch 1285887 (branch 1271523 (branch 1110015 7 3) (branch 1275841 3 (branch 1281535 7 5))) (branch 1802691 (branch 1702911 3 3) (branch 1997691 3 (branch 1997695 3 5)))) (branch 2097147 (branch 2096767 (branch 2080767 3 3) (branch 2097135 233 (branch 2097145 3 5))) (branch 2215423 (branch 2097151 3 (branch 2202687 7 3)) (branch 2220031 7 (branch 2551683 11 3))))) (branch 4194291 (branch 3964177 (branch 2722465 (branch 2571775 3 5) (branch 3379213 5 (branch 3379215 251 3))) (branch 4160773 (branch 3995383 7 (branch 3995391 7 3)) (branch 4161535 113 (branch 4193535 5 3)))) (branch 5103367 (branch 4194303 (branch 4194295 3 5) (branch 4405375 3 (branch 4440063 5 3))) (branch 6758427 (branch 5143551 131 (branch 5444931 3 3)) (branch 7990767 3 (branch 7990783 3 59)))))) (branch 16917987 (branch 10889863 (branch 8388607 (branch 8387071 (branch 8323071 3 3) (branch 8388583 7 (branch 8388591 7 3))) (branch 8878501 (branch 8810751 47 3) (branch 8880127 1553 (branch 10287103 241 83)))) (branch 16646143 (branch 15981535 (branch 13516855 109 5) (branch 15981567 5 (branch 16643095 3 5))) (branch 16777167 (branch 16706497 113 (branch 16774143 61 3)) (branch 16777215 3 (branch 16917985 3 5))))) (branch 31963071 (branch 20574207 (branch 17757003 (branch 17621503 3 17) (branch 17760255 3 (branch 20413471 3 13))) (branch 27033727 (branch 21779727 3 (branch 27033711 3 3)) (branch 27246591 7 (branch 28843071 3 3)))) (branch 33554367 (branch 33292287 (branch 33286191 3 3) (branch 33412995 3 (branch 33554335 3 5))) (branch 35243007 (branch 33554431 3 (branch 33835971 31 3)) (branch 35514007 3 (branch 35520511 229 13))))))))) (branch 8182546431 (branch 536870911 (branch 216269823 (branch 115372285 (branch 67108863 (branch 66584575 (branch 43559455 (branch 41148415 3 5) (branch 54067455 5 (branch 54483205 3 5))) (branch 67096573 (branch 66825991 5 199) (branch 67096575 397 (branch 67108735 3 5)))) (branch 82296831 (branch 71028015 (branch 70486015 3 5) (branch 71041023 3 (branch 81653887 3 7))) (branch 108986365 (branch 87118911 3 (branch 108134911 3 89)) (branch 108986367 5 (branch 114470941 3 13))))) (branch 134193147 (branch 133144765 (branch 126853441 (branch 115372287 5 3) (branch 127852285 11 (branch 127852287 5 3))) (branch 133168897 (branch 133144767 5 3) (branch 133169151 109 (branch 133651983 3 3)))) (branch 142056031 (branch 134217471 (branch 134193151 3 1381) (branch 134217727 3 (branch 140972031 7 3))) (branch 164563525 (branch 142082047 13 (branch 163307775 139 3)) (branch 164593663 5 (branch 174237823 13 41)))))) (branch 284163553 (branch 266289535 (branch 230744575 (branch 217972735 (branch 217972731 3 3) (branch 228941883 5 (branch 230744571 3 3))) (branch 255704571 (branch 253706883 5 3) (branch 255704575 3 (branch 266289531 5 3)))) (branch 268386303 (branch 266338303 (branch 266337795 5 3) (branch 267303967 7 (branch 268386295 7 5))) (branch 270687265 (branch 268434943 3 (branch 268435455 7 3)) (branch 281944063 5 (branch 284112063 103 3))))) (branch 507413767 (branch 345753181 (branch 326615551 (branch 284164095 79 3) (branch 329127051 211 (branch 329187327 3 3))) (branch 435945463 (branch 348475647 23 (branch 432539647 3 227)) (branch 435945471 79 (branch 457883767 3 11)))) (branch 532675591 (branch 511409151 (branch 511409143 7 7) (branch 532579063 3 (branch 532579071 19 3))) (branch 536772591 (branch 532676607 7 (branch 534607935 3 3)) (branch 536772607 3 (branch 536869887 7 3))))))) (branch 2121725245 (branch 1073545215 (branch 871890927 (branch 653231103 (branch 563888127 (branch 541374531 233 3) (branch 568224127 3 (branch 568327107 19 3))) (branch 658374655 (branch 658254103 3 13) (branch 691506363 5 (branch 696951295 3 5)))) (branch 1022818287 (branch 922978285 (branch 871890943 3 7) (branch 922978287 5 (branch 1014827535 3 3))) (branch 1065351183 (branch 1022818303 3 (branch 1065158127 13 3)) (branch 1065353215 3 (branch 1073545183 5 1483))))) (branch 1393902591 (branch 1136654215 (branch 1073741823 (branch 1073739775 3 5) (branch 1082749063 3 (branch 1127776255 11 5))) (branch 1306462207 (branch 1136656381 5 (branch 1136656383 7 3)) (branch 1316749311 683 (branch 1383012727 3 67)))) (branch 1743781887 (branch 1730158591 (branch 1661080897 3 7) (branch 1743462591 7 (branch 1743781855 3 5))) (branch 2029655071 (branch 1831535071 3 (branch 1845956607 211 3)) (branch 2045636575 701 (branch 2045636607 5 3)))))) (branch 4260632575 (branch 2273312767 (branch 2147479423 (branch 2130706431 (branch 2130316287 5 3) (branch 2138431743 3 (branch 2147090431 3 7247))) (branch 2255139507 (branch 2165498127 17 3) (branch 2255552511 3 (branch 2272896511 3 149)))) (branch 2787805183 (branch 2633016415 (branch 2612924415 11 3) (branch 2633498623 5 (branch 2766025455 7 3))) (branch 3487563775 (branch 3322161795 23 (branch 3486925183 3 7)) (branch 3691913215 5 (branch 4091273215 5 5))))) (branch 5225848831 (branch 4294967295 (branch 4276863487 (branch 4261404481 5 3931) (branch 4294180863 13 (branch 4294958847 3 3))) (branch 4545793023 (branch 4330996255 3 (branch 4527460957 5 41)) (branch 4546625535 3 (branch 5017203457 3 7)))) (branch 6919367161 (branch 5266997247 (branch 5266032831 7 3) (branch 5575610367 3 (branch 6644323591 3 3911))) (branch 7326140287 (branch 6973850367 7 (branch 6975127551 3 3)) (branch 7383826431 79 (branch 8118620287 3 31)))))))) (branch 137413787647 (branch 18109843831 (branch 11064101823 (branch 8661992511 (branch 8553726975 (branch 8521265151 (branch 8486900983 3 11) (branch 8522808963 3 (branch 8522825727 3 3))) (branch 8589917695 (branch 8588361727 3 11) (branch 8589934587 5 (branch 8589934591 3 7)))) (branch 9093233185 (branch 9022210047 (branch 9020558031 3 3) (branch 9054921915 3 (branch 9091586047 3 47))) (branch 10451697663 (branch 9093251071 5 (branch 10034406915 199 3)) (branch 10532065663 3 (branch 10533994495 7 5))))) (branch 16365092863 (branch 13947700735 (branch 13288647183 (branch 11151220735 3 5) (branch 13838734323 3 (branch 13841268735 3 3))) (branch 14767652863 (branch 13950255103 5 (branch 14652280575 10939 3)) (branch 16237240575 6911 (branch 16362096325 3 5)))) (branch 17176723455 (branch 17045617927 (branch 16973801967 7 3) (branch 17045651455 13 (branch 17107453951 5 7))) (branch 17179869183 (branch 17179835391 3 (branch 17179869175 3 5)) (branch 17323985023 3 (branch 18044420095 443 5)))))) (branch 34359738367 (branch 26577294367 (branch 20899567801 (branch 18186466371 (branch 18183172095 12323 3) (branch 18186502143 3 (branch 20068813831 3 11))) (branch 21064131327 (branch 20903395327 7 28163) (branch 21067988991 3 (branch 22302441471 3 3)))) (branch 34091235855 (branch 27900510207 (branch 27895401471 13 3) (branch 32474481151 3 (branch 32730185727 7 3))) (branch 34353446911 (branch 34091302911 3 (branch 34214907903 3 3)) (branch 34359670783 7 (branch 34359738351 33773 3))))) (branch 68719341567 (branch 42135977983 (branch 36373004287 (branch 34647970047 31 3) (branch 40137627663 23 (branch 41806790655 3 3))) (branch 55801020415 (branch 53154588735 11 (branch 55800910657 3 29)) (branch 65460371455 5 (branch 68429815807 5 19)))) (branch 84271955967 (branch 68719476735 (branch 68719476703 3 17) (branch 80275255327 3 (branch 84256525311 53 3))) (branch 110730149871 (branch 89193431091 3 (branch 89209765887 3 3)) (branch 130896770607 3 (branch 130920742911 3 3))))))) (branch 642202042623 (branch 290983461951 (branch 168543911935 (branch 145491730975 (branch 137438953407 (branch 137438683135 19 5) (branch 137438953471 3 (branch 138591880191 223 3))) (branch 160550510655 (branch 145492017151 5 13) (branch 168513050623 3 (branch 168543580417 167887 331)))) (branch 274877366271 (branch 261793541215 (branch 178419531775 5 5) (branch 261841485823 5 (branch 274827575295 41 3))) (branch 277183760383 (branch 274877906815 3 (branch 274877906943 5 3)) (branch 290930753533 59 (branch 290930753535 7 3))))) (branch 523587082431 (branch 337087823871 (branch 321101021311 (branch 290984034303 3 3) (branch 337026101247 7 (branch 337087160835 3 3))) (branch 356839063551 (branch 356773724365 3 (branch 356773724367 5 3)) (branch 442920599485 3 (branch 442920599487 5 3)))) (branch 549755813631 (branch 549654069445 (branch 523682971647 3 3) (branch 549655150591 5 (branch 549754732543 18719 17))) (branch 581861507067 (branch 549755813887 3 (branch 554367520767 7 3)) (branch 581861507071 3 (branch 581968068607 13 89)))))) (branch 1348351295487 (branch 1047365943295 (branch 713547448735 (branch 674174321671 (branch 674052202495 3 5) (branch 674175647743 43 (branch 713547448731 13 3))) (branch 885841198971 (branch 713678127103 5 116803) (branch 885841198975 3 (branch 1047174164863 5 229)))) (branch 1108735041535 (branch 1099509465087 (branch 1099310301183 5 3) (branch 1099511627263 3 (branch 1099511627775 7 3))) (branch 1284404085247 (branch 1163723014135 5 (branch 1163936137215 5 3)) (branch 1348104404991 19 (branch 1348348643343 3 3))))) (branch 2696697286687 (branch 2198620602367 (branch 1771682397943 (branch 1427094897463 3 31) (branch 1771682397951 19 (branch 2094731886591 3 3))) (branch 2199023255551 (branch 2199018930175 7 (branch 2199023254527 5 3)) (branch 2327446028271 13367 (branch 2568808170495 3 3)))) (branch 4398037860351 (branch 2854189794927 (branch 2696702590975 37 5) (branch 3543364795887 3 (branch 4189463773183 3 13))) (branch 4654892056543 (branch 4398046509055 3 (branch 4398046511103 5 3)) (branch 5393394573375 167 (branch 5393405181951 3 3))))))))))
private def pick (s : State) : Option Offer :=
  let i := s.den%4194303
  let branch (cut : ℕ) (left right : Option Offer) := if i<cut then left else right
  let offerAt (key : ℕ) (o : Offer) := if i=key then some o else none
  let w0 : ℕ := 872072591136937405311783964712794375
  let w1 : ℕ := 255659201854008662276237366416410839
  let w2 : ℕ := 6608047472258043313862666773279058406
  let w3 : ℕ := 2511343176350063278828282097331404829
  let w4 : ℕ := 550841819908286957385323012061858268
  let w5 : ℕ := 4334983090440387760771649899934080591
  let w6 : ℕ := 19620167048390218746193570659087150
  let w7 : ℕ := 21242422569019207310216732955271242
  let w8 : ℕ := 457522665331603049554178021703754258
  let w9 : ℕ := 271899657399674182075689813134066496
  let w10 : ℕ := 103084640457208474927280030388586061
  let w11 : ℕ := 1995147718624117341647364624860870838
  let w12 : ℕ := 8533299073022769041529738490889427
  let w13 : ℕ := 85854010933828351195142177691311975
  let w14 : ℕ := 1266685403964184274357409944281449
  let w15 : ℕ := 628324337696179620218770647386468987
  let w16 : ℕ := 400424293965186655828928426987347
  let w17 : ℕ := 330636383386476093613623413269
  let w18 : ℕ := 98285012842646122708115785314532287
  let w19 : ℕ := 532107232115463975412822920218641852
  let w20 : ℕ := 24916561594105595320153024783583668
  let w21 : ℕ := 2596475286622014875841085487422540
  let w22 : ℕ := 41545982319645128315389038509163586
  let w23 : ℕ := 964685977226613624984406621983303
  let w24 : ℕ := 29114446098524106863973748427329772
  let w25 : ℕ := 383395152165324337365443011433
  let w26 : ℕ := 359888174973031803540766726790498
  let w27 : ℕ := 348828760961933029748341666193453018
  let w28 : ℕ := 3407642911158275926506604346100
  let w29 : ℕ := 386367439596410137417626989070
  let w30 : ℕ := 558646778250125941668827614032346
  let w31 : ℕ := 343745951124468609169365130486551
  let w32 : ℕ := 921768508234012023061320170471726
  let w33 : ℕ := 209400087764868046471243907395055
  let w34 : ℕ := 555964704167400062025830265018840
  let w35 : ℕ := 56286662152187050032945797160308
  let w36 : ℕ := 27897155975804908142306856696761
  let w37 : ℕ := 2370793535340368724967948439234509
  let w38 : ℕ := 417140622567507341420841075286823402
  let w39 : ℕ := 8616124034216070068463651918945413048
  let w40 : ℕ := 14624164295976898530776569500903291
  let w41 : ℕ := 90314477185584263334060256620611389
  let w42 : ℕ := 2754285770304609709407993002082360
  let w43 : ℕ := 9828075353211037895857686889430880
  let w44 : ℕ := 620953224308281867633895269036073379
  let w45 : ℕ := 4414349870221227902308146245814949
  let w46 : ℕ := 513044051133585265334072017495013
  let w47 : ℕ := 3619582358763964658189419458595685
  let w48 : ℕ := 759064105052827857477119424876
  let w49 : ℕ := 172482446816158152323735715
  let w50 : ℕ := 2132088351358162809410838985039322
  let w51 : ℕ := 1794209036038213383779567641
  let w52 : ℕ := 943917800058081729440706261946652459
  let w53 : ℕ := 23095826987541213117275230422626546
  let w54 : ℕ := 10883289364685476899025302078319231
  let w55 : ℕ := 3275347157826766868126271584258348
  let w56 : ℕ := 1830104804453889851687540914248818
  let w57 : ℕ := 527786554627184490029101906677
  let w58 : ℕ := 1301271001609707317259558728228559127
  let w59 : ℕ := 2878382396556745588423063842258233
  let w60 : ℕ := 978527376803602979873934483012699258
  let w61 : ℕ := 928464848351810268658593744697866880
  let w62 : ℕ := 785146878584597502502186481723768421
  let w63 : ℕ := 714878922102811898032299595444891201
  let w64 : ℕ := 5407444431711203404870203603006082
  let w65 : ℕ := 7862318373298001798994909635
  let w66 : ℕ := 608161383062994623017842482347
  let w67 : ℕ := 4069268042942251947303352655466749
  let w68 : ℕ := 15589974202636114145937353160387054
  let w69 : ℕ := 161318092062714159187619442815400
  let w70 : ℕ := 888465709976340635674607330109055383
  let w71 : ℕ := 1230677638050410356106237278234243080
  let w72 : ℕ := 30642266269332594638755029935323567
  let w73 : ℕ := 9884602022365353109275816108168893
  let w74 : ℕ := 16632404659120116499505088588482732
  let w75 : ℕ := 30943199683635397241372611387811968
  let w76 : ℕ := 26818191409052168077168279299385
  let w77 : ℕ := 3743706901087947713705170361592486
  let w78 : ℕ := 6114138297025217203546394886924234
  let w79 : ℕ := 8157216548307906256987800875736075
  let w80 : ℕ := 24481626455695418069957524186608743
  let w81 : ℕ := 171556535691401469517004298086383517
  let w82 : ℕ := 386245592418772376235385479491223850
  let w83 : ℕ := 951838788590037660037411489319631361
  let w84 : ℕ := 17026888512431246608124823989580597
  let w85 : ℕ := 256236722079019927306757987523921846
  let w86 : ℕ := 50565772631092720627591144577125821
  let w87 : ℕ := 1143806275364499036851679352711825921
  let w88 : ℕ := 1800447024279426370936090251212583894
  let w89 : ℕ := 80350027608249932340820450397111739
  let w90 : ℕ := 211651308730800859347285367575125872
  let w91 : ℕ := 679206922931586706542254623286402842
  let w92 : ℕ := 4651780111289503403417241150931201
  let w93 : ℕ := 32818861640636395183813917869679145
  let w94 : ℕ := 698533172286334635369469358222
  let w95 : ℕ := 1363857182047849552959417264255584014
  let w96 : ℕ := 26359066340364728569144785424049593
  let w97 : ℕ := 2305843009213693950
  let w98 : ℕ := 94667510619262335085095175248787930
  let w99 : ℕ := 1423775593811458006122906307245892099
  let w100 : ℕ := 7341028550615130755247707453197024
  let w101 : ℕ := 13226277735804004384794444302604634
  let w102 : ℕ := 32448018205486646654274302224827712
  let w103 : ℕ := 46058793573489234361582919251728237
  let w104 : ℕ := 594899242868773537523382180824769601
  let w105 : ℕ := 6495425802109995866675089857062080
  let w106 : ℕ := 48842022955564766172560368047647067
  let w107 : ℕ := 322084587715038772800165269694054152
  let w108 : ℕ := 660742460040657210608494383362656722
  let w109 : ℕ := 25994230931249638175119184525044
  let w110 : ℕ := 131637279273090314686024993203778806
  let w111 : ℕ := 972235334059824181323927449805052033
  let w112 : ℕ := 108060453134626377727333949644893050
  let w113 : ℕ := 25772133707647038132752196586515144
  let w114 : ℕ := 390232072157039522320383724119000243
  let w115 : ℕ := 444523013613244237052089624339344496
  let w116 : ℕ := 13975019146149783887835546998469
  let w117 : ℕ := 1155457952193339434510609872433847917
  let w118 : ℕ := 43783114632133101320557720976810115
  let w119 : ℕ := 4314936526961045167329744012373189
  let w120 : ℕ := 78569006446764826475034543392234637
  let w121 : ℕ := 169479483927490954659669982643564
  let w122 : ℕ := 233315209656351514281128707262676
  let w123 : ℕ := 233309816195364047626585263923049854
  let w124 : ℕ := 190741237063306313600546304614219850
  let w125 : ℕ := 1446476183861227154455695844609664828
  let w126 : ℕ := 3569747052509844992006441655977473850
  let w127 : ℕ := 908466804527066790070936739707355
  let w128 : ℕ := 209791841504894243812191496567058084
  let w129 : ℕ := 268361488107995633646194485356284079
  let w130 : ℕ := 51695004469569079143695344843413325
  let w131 : ℕ := 2832434991710424800278807384850675
  let w132 : ℕ := 1816818411110541846299497056088372
  let w133 : ℕ := 5542870566059169315752709801628386
  let w134 : ℕ := 12215984887385814752769649941777679
  let w135 : ℕ := 5988436648620795338188618601851
  let w136 : ℕ := 127637797044613077068032485908390177
  let w137 : ℕ := 291837364426190791992602579272528484
  let w138 : ℕ := 48573601730203192272268161791701979
  let w139 : ℕ := 186660651081151104477989362277437308
  let w140 : ℕ := 57383198468960955052845633630989581
  let w141 : ℕ := 921696565156031538452683091178
  let w142 : ℕ := 64920798802048738617451990352335823
  let w143 : ℕ := 485424203881509933613943805180839104
  let w144 : ℕ := 176921592933676938841180158468330
  let w145 : ℕ := 269183527472582094454891287325066
  let w146 : ℕ := 1063382396627932698323045648224275661
  let w147 : ℕ := 25317686612919047912159116657249970
  let w148 : ℕ := 363355437181995155860517466558214855
  let w149 : ℕ := 1115679891544060535945490516169731841
  let w150 : ℕ := 2056086809189960504310420588711590402
  let w151 : ℕ := 634855162165929969148086954163746664
  let w152 : ℕ := 6922780789374994170634630089754002
  let w153 : ℕ := 176907911058455140869963403915658026
  let w154 : ℕ := 1011240317744245062298290066662015488
  let w155 : ℕ := 18696833347304311179306297111635617
  let w156 : ℕ := 9419581091237050891719712316450332
  let w157 : ℕ := 14143662118996569411171478757710970
  let w158 : ℕ := 10383167805963489616702253640453680
  let w159 : ℕ := 7293588402549318689601856337622296
  let w160 : ℕ := 150901271361835238786418894648234241
  (branch 1907942 (branch 996958 (branch 605176 (branch 287845 (branch 174685 (branch 124660 (branch 80086 (offerAt 32338 ⟨79,523,126,w11,[(5,w58),(13,w2),(31,w58),(47,w58)]⟩) (offerAt 80086 ⟨2503,27799,8190,w80,[(31,w81),(127,28811851212965332391972924525695738),(541,w18),(823,w80),(2503,w80)]⟩)) (branch 129835 (offerAt 124660 ⟨127,1762,8190,w82,[(5,w19),(13,w82),(17,w3),(61,w0),(127,w82)]⟩) (offerAt 129835 ⟨59,427,126,w11,[(13,w2),(31,6888764231440742822005127788841716747),(59,1593828416491515051350700737385331202)]⟩))) (branch 257071 (branch 204355 (offerAt 174685 ⟨524287,12091048,2147483646,w35,[(127,172448157829386362293875154511964),(271,w35),(1663,230346535754456106646923535394277),(5023,w35),(15607,w35),(16381,w35)]⟩) (offerAt 204355 ⟨524287,24395488,2147483646,w36,[(127,w121),(271,w36),(1663,w122),(5023,w36),(16381,w36),(499423,w36)]⟩)) (branch 267007 (offerAt 257071 ⟨127,2917,8190,w123,[(5,w19),(17,w3),(61,w0),(103,w4),(127,w123)]⟩) (offerAt 267007 ⟨8191,287062,131070,w37,[(127,w37),(823,w37),(2503,w7),(4327,w37),(7927,w37)]⟩)))) (branch 506851 (branch 401419 (branch 357650 (offerAt 287845 ⟨271,3568,8190,w124,[(17,w38),(31,w8),(103,w4),(127,w124),(157,w125)]⟩) (offerAt 357650 ⟨61,421,126,w126,[(5,w39),(13,w2),(31,1616543310788306239730995759770870364)]⟩)) (branch 413770 (offerAt 401419 ⟨127,715,8190,w83,[(67,w83),(79,w5),(103,w83)]⟩) (offerAt 413770 ⟨4327,46537,8190,w40,[(127,w40),(313,w40),(541,w40),(823,w40),(991,w13)]⟩))) (branch 515959 (branch 508645 (offerAt 506851 ⟨3301,39970,8190,w84,[(13,w84),(127,w84),(157,w41),(271,w6),(1951,w20)]⟩) (offerAt 508645 ⟨16381,247093,131070,w42,[(127,w42),(541,w43),(823,w42),(2503,w7),(7927,w42),(16381,w42)]⟩)) (branch 580474 (offerAt 515959 ⟨103,1096,126,w44,[(5,w44),(13,w44),(31,w44),(67,w44)]⟩) (offerAt 580474 ⟨8191,154171,131070,w45,[(127,w45),(823,w45),(991,w45),(2503,w7),(4327,w45)]⟩))))) (branch 838672 (branch 647611 (branch 626152 (branch 608764 (offerAt 605176 ⟨31,307,126,14486658736670387484400911729432161177,[(13,w2),(29,2216823237269957416699508843203701704)]⟩) (offerAt 608764 ⟨16381,236440,131070,w59,[(127,w12),(157,w12),(271,w6),(1663,w59),(15607,w59),(16381,w59)]⟩)) (branch 633742 (offerAt 626152 ⟨127,2656,8190,w85,[(5,587022905388122416379131620361589645),(31,512438338604261490520486721846702051),(67,w85),(103,w4),(127,w85)]⟩) (offerAt 633742 ⟨20023,537280,131070,w14,[(127,w14),(823,w14),(991,w14),(2503,w14),(4327,w14),(16381,w14)]⟩))) (branch 741934 (branch 736828 (offerAt 647611 ⟨103,781,126,w11,[(13,871401707864118984541292208532056880),(47,981202693360822333108841973901868919),(61,w0),(79,w5)]⟩) (offerAt 736828 ⟨823,13459,8190,w86,[(31,w8),(103,w86),(127,w86),(313,w9),(541,w18)]⟩)) (branch 799825 (offerAt 741934 ⟨131071,1326523,524286,w46,[(127,w46),(1663,w46),(5023,w46),(8191,w21),(15607,w127),(34687,w46)]⟩) (offerAt 799825 ⟨103,595,126,w87,[(13,w87),(61,w87),(71,w88),(79,w5)]⟩)))) (branch 884488 (branch 846745 (branch 845135 (offerAt 838672 ⟨541,8470,8190,w89,[(31,w8),(103,w4),(127,w89),(271,w89),(313,w9)]⟩) (offerAt 845135 ⟨71,496,126,w11,[(5,w39),(13,w2),(61,1372106318229590578481349223515194402)]⟩)) (branch 873149 (offerAt 846745 ⟨157,3244,8190,w128,[(13,w1),(31,w8),(67,w90),(79,w15),(127,w128)]⟩) (offerAt 873149 ⟨127,2536,8190,w129,[(29,w60),(47,w91),(61,w0),(103,w4),(127,w129)]⟩))) (branch 934858 (branch 892423 (offerAt 884488 ⟨487,13165,8190,w130,[(13,w1),(17,w38),(127,w10),(157,w41),(487,w130)]⟩) (offerAt 892423 ⟨131071,1699609,524286,w16,[(127,w16),(823,w16),(991,w16),(4327,w16),(16381,w16),(20023,w131),(131071,w16)]⟩)) (branch 937802 (offerAt 934858 ⟨16381,188023,131070,w47,[(127,w47),(541,w43),(823,w47),(2503,w7),(7927,w47),(8191,w47)]⟩) (offerAt 937802 ⟨103,733,126,w61,[(13,w61),(29,w60),(31,w61),(47,w61)]⟩)))))) (branch 1515493 (branch 1294003 (branch 1074859 (branch 1041187 (branch 1028767 (offerAt 996958 ⟨15607,146302,131070,w92,[(127,w12),(157,w12),(271,w6),(1663,w92),(1951,w92),(8191,w22)]⟩) (offerAt 1028767 ⟨34687,705478,131070,w23,[(127,w23),(271,w23),(1663,w23),(1951,w132),(5023,w23),(16381,w23)]⟩)) (branch 1050088 (offerAt 1041187 ⟨2503,20737,8190,w93,[(13,w10),(127,w10),(313,w93),(991,w13),(2143,w93)]⟩) (offerAt 1050088 ⟨8191,122782,131070,w133,[(487,w24),(631,w133),(1741,w134),(8191,w22)]⟩))) (branch 1269232 (branch 1116259 (offerAt 1074859 ⟨57686143,1775099998,2147483646,w25,[(127,w25),(271,w94),(1663,w25),(5023,w25),(499423,w135),(524287,w25),(33548287,w25)]⟩) (offerAt 1116259 ⟨131071,1891045,524286,w26,[(127,w26),(1663,w26),(5023,w26),(8191,w21),(15607,w127),(34687,w26),(131071,w26)]⟩)) (branch 1284343 (offerAt 1269232 ⟨487,5332,8190,w136,[(13,w1),(61,w27),(79,w15),(127,w136),(271,w62)]⟩) (offerAt 1284343 ⟨79,499,126,w95,[(5,w95),(13,w2),(61,w95),(71,w88)]⟩)))) (branch 1428139 (branch 1364314 (branch 1349893 (offerAt 1294003 ⟨103,952,126,w63,[(5,w63),(17,w3),(31,w63),(103,w63)]⟩) (offerAt 1349893 ⟨8191,125857,131070,w64,[(127,w64),(541,w43),(823,w64),(991,w64),(2503,w7),(8191,w22)]⟩)) (branch 1394053 (offerAt 1364314 ⟨157,2332,8190,w137,[(17,w3),(31,w8),(79,w15),(103,w4),(127,w137)]⟩) (offerAt 1394053 ⟨57686143,896584003,2147483646,w48,[(127,w28),(271,w48),(1663,w48),(5023,w48),(16381,w28),(499423,w135),(524287,w48)]⟩))) (branch 1459534 (branch 1428898 (offerAt 1428139 ⟨631,14011,8190,w138,[(13,w1),(67,243754110051394532948993014018047710),(79,133515034631615955233997772920761604),(487,w138)]⟩) (offerAt 1428898 ⟨2503,25819,8190,w96,[(13,w10),(127,w10),(991,w13),(2143,w96),(2503,w96)]⟩)) (branch 1471471 (offerAt 1459534 ⟨271,3646,8190,w139,[(13,w1),(17,w38),(61,w0),(79,w15),(127,w139)]⟩) (offerAt 1471471 ⟨1663,11860,8190,w140,[(13,118318259162781918106859600260307265),(61,w27),(67,272586369424621822401299334204443556),(631,w140)]⟩))))) (branch 1640245 (branch 1552063 (branch 1525912 (branch 1516459 (offerAt 1515493 ⟨2147483647,86560312306,w97,w65,[(127,106469341759780510488634617712),(271,9357068313871155580397116406),(1663,46818539169344807349517259985),(5023,w65),(16381,14058480025609157546833326503),(499423,w65),(16777183,w65)]⟩) (offerAt 1516459 ⟨63926143,1119052858,2147483646,w66,[(127,w28),(5023,w66),(16381,w28),(499423,w66),(524287,w66),(57686143,w141)]⟩)) (branch 1540747 (offerAt 1525912 ⟨8191,167245,131070,w67,[(127,w67),(271,w6),(1663,w67),(1951,w20),(5023,w67)]⟩) (offerAt 1540747 ⟨66572383,1761444325,2147483646,w29,[(127,w29),(5023,w29),(16381,w29),(524287,w29),(57686143,w141),(63926143,w29)]⟩))) (branch 1560688 (branch 1553443 (offerAt 1552063 ⟨541,10483,8190,w142,[(13,w1),(79,w15),(127,w10),(487,w142),(541,w18)]⟩) (offerAt 1553443 ⟨541,7189,8190,w98,[(13,w1),(79,w15),(127,w10),(271,w98),(487,w98)]⟩)) (branch 1562965 (offerAt 1560688 ⟨1951,43654,8190,w68,[(61,w68),(127,w68),(157,w41),(271,w6),(1663,w68)]⟩) (offerAt 1562965 ⟨127,1402,8190,w143,[(17,w3),(31,w143),(79,w5),(103,w4)]⟩)))) (branch 1777624 (branch 1676470 (branch 1649491 (offerAt 1640245 ⟨79,478,126,w99,[(5,w99),(13,w2),(67,w99)]⟩) (offerAt 1649491 ⟨131071,1218238,524286,w30,[(127,w30),(823,w30),(991,w30),(4327,w30),(16381,w30),(20023,w131)]⟩)) (branch 1694824 (offerAt 1676470 ⟨8191,92707,131070,w100,[(67,w101),(487,w24),(631,w100),(1663,w100)]⟩) (offerAt 1694824 ⟨1663,20974,8190,w102,[(313,w9),(487,w102),(541,w18),(1663,w102)]⟩))) (branch 1822474 (branch 1784386 (offerAt 1777624 ⟨1663,14776,8190,w103,[(61,w27),(67,w90),(631,w103),(1663,w103)]⟩) (offerAt 1784386 ⟨127,1144,8190,w104,[(5,w104),(13,w104),(17,w3),(61,w0)]⟩)) (branch 1872844 (offerAt 1822474 ⟨131071,1979848,524286,w31,[(127,w31),(823,w31),(2503,w31),(4327,w31),(7927,w31),(8191,w21)]⟩) (branch 1885747 (offerAt 1872844 ⟨262111,4218775,524286,w69,[(127,w144),(823,w145),(2503,w69),(4327,w144),(7927,w69),(131071,w69),(262111,730258848481341800026469581979626)]⟩) (offerAt 1885747 ⟨103,766,126,w70,[(5,w70),(13,w70),(17,w3),(31,w70)]⟩)))))))) (branch 3101734 (branch 2468590 (branch 2096266 (branch 1980346 (branch 1972618 (branch 1916521 (offerAt 1907942 ⟨61,553,126,w71,[(13,w2),(31,w71),(47,w71),(59,w71)]⟩) (offerAt 1916521 ⟨8191,104776,131070,w105,[(13,6718707269010919107967242091207335),(487,w24),(631,w105),(2143,w105),(8191,w22)]⟩)) (branch 1978000 (offerAt 1972618 ⟨79,640,126,w11,[(5,w146),(13,w2),(47,1077193037742729189999718693747978309),(61,w146)]⟩) (offerAt 1978000 ⟨178386862183,3945704310232,w97,w49,[(271,328899845560025991017671283),(5023,w49),(16381,w49),(499423,w49),(16777183,328899845560025991017671283),(2147483647,w49),(6920634367,2048718542720325664397393298)]⟩))) (branch 2034028 (branch 1983244 (offerAt 1980346 ⟨2143,22210,8190,w72,[(67,w72),(127,w72),(313,w9),(991,w13),(1663,w72)]⟩) (offerAt 1983244 ⟨61,523,126,2313954179053928955630277149254938955,[(13,w2),(29,1620077462039518931242471252622627244),(31,w58)]⟩)) (branch 2090332 (offerAt 2034028 ⟨2143,16864,8190,40356068183223252308274977162211601,[(13,107327617843379231859422725831303794),(67,w106),(127,98841663071037717995137334945868328),(313,w9),(991,w13)]⟩) (offerAt 2090332 ⟨67,394,126,1727321659497149560727789885440447774,[(5,w39),(13,w2),(17,w3)]⟩)))) (branch 2173408 (branch 2137183 (branch 2113378 (offerAt 2096266 ⟨34687,738325,131070,w32,[(127,w32),(271,w32),(1663,w32),(5023,w32),(8191,w21),(15607,w32)]⟩) (offerAt 2113378 ⟨127,2113,8190,w107,[(5,w19),(13,w107),(61,w0),(67,w107)]⟩)) (branch 2142703 (offerAt 2137183 ⟨1951,26881,8190,w147,[(13,105751415550055898258757311855665791),(61,30651236798613894575113679591409430),(127,100417865364361051595802748921506331),(157,w41),(271,w147)]⟩) (offerAt 2142703 ⟨8191,68851,131070,w73,[(13,w73),(487,w24),(631,w73),(2143,w73)]⟩))) (branch 2410285 (branch 2281876 (offerAt 2173408 ⟨127,1030,8190,w108,[(13,w108),(17,w3),(31,w108),(79,w5)]⟩) (offerAt 2281876 ⟨2503,40918,8190,w74,[(127,w74),(991,w13),(1663,w74),(2143,w74),(2503,w7)]⟩)) (branch 2429812 (offerAt 2410285 ⟨991,12013,8190,56652354436183878042682861472033333,[(13,w1),(31,w81),(67,249735648430498062464082135825645316),(127,w10),(313,w9)]⟩) (offerAt 2429812 ⟨2503,21994,8190,w75,[(31,w81),(127,w75),(313,w75),(541,w18),(823,w75)]⟩))))) (branch 2665171 (branch 2554702 (branch 2517235 (branch 2508541 (offerAt 2468590 ⟨1048573,26181376,2147483646,w109,[(127,w121),(271,w76),(1663,w122),(5023,w109),(15607,w76),(16381,w109),(524287,27043264923104703563791791050683)]⟩) (offerAt 2508541 ⟨313,5170,8190,w110,[(31,w8),(103,w4),(127,w110),(157,w110),(271,w62)]⟩)) (branch 2554495 (offerAt 2517235 ⟨16381,319201,131070,w50,[(127,w50),(823,w50),(991,w50),(2503,w7),(4327,w50),(8191,w21)]⟩) (offerAt 2554495 ⟨157,1873,8190,w148,[(13,w148),(17,w3),(61,w0),(79,w15)]⟩))) (branch 2596930 (branch 2571745 (offerAt 2554702 ⟨79,610,126,w11,[(13,w2),(31,w149),(47,w149),(79,w5)]⟩) (offerAt 2571745 ⟨47,331,126,w150,[(5,w39),(13,w2),(47,w150)]⟩)) (branch 2654476 (offerAt 2596930 ⟨271,2770,8190,245691239654107193836371557712468023,[(13,w1),(17,w38),(61,w0),(157,w125)]⟩) (offerAt 2654476 ⟨487,8029,8190,84763324678275865852129681761556411,[(13,w1),(17,w38),(61,w27),(127,w10),(157,w41)]⟩)))) (branch 2915572 (branch 2690218 (branch 2679983 (offerAt 2665171 ⟨6920634367,379311841693,w97,w51,[(127,11242736026455884745982459525),(271,12783189533970705956715137987),(1663,5220330256137763760097589222),(5023,w51),(16381,15379474084189276566281986709),(499423,w51),(16777183,w51),(2147483647,w51)]⟩) (offerAt 2679983 ⟨103,1072,126,w151,[(13,w151),(29,w60),(47,w91),(61,w0)]⟩)) (branch 2853679 (offerAt 2690218 ⟨103,700,126,w111,[(61,w111),(71,w88),(79,w5),(103,w111)]⟩) (offerAt 2853679 ⟨16381,181789,131070,w77,[(127,w12),(157,w12),(271,w6),(1663,w77),(8191,w77),(15607,w77)]⟩))) (branch 2988436 (branch 2939308 (offerAt 2915572 ⟨313,6298,8190,w112,[(13,w1),(31,w8),(67,247247742091789111064055176197491821),(127,w112),(157,w112)]⟩) (offerAt 2939308 ⟨8191,98308,131070,w152,[(271,w6),(1951,w20),(3301,w113),(5023,w152),(8191,w22)]⟩)) (branch 3012034 (offerAt 2988436 ⟨487,5812,8190,117096478637625073456082108544999385,[(13,w1),(61,w27),(271,w62),(313,w9)]⟩) (offerAt 3012034 ⟨127,1744,8190,w114,[(13,w114),(31,w8),(67,w114),(79,w5)]⟩)))))) (branch 3739501 (branch 3537400 (branch 3393121 (branch 3319429 (branch 3138281 (offerAt 3101734 ⟨127,1288,8190,w11,[(47,885105300894556194109323181279041900),(61,w0),(79,w5),(103,w4),(127,528388768510774011589091005328832627)]⟩) (offerAt 3138281 ⟨103,721,126,w52,[(13,w52),(47,w52),(59,w52),(61,w52)]⟩)) (branch 3379045 (offerAt 3319429 ⟨313,3847,8190,w153,[(13,w1),(61,w0),(157,w153),(271,w62)]⟩) (offerAt 3379045 ⟨631,7804,8190,87207167329815085459603948598607948,[(13,w1),(61,w27),(67,239137280697344427629858139288802627),(79,124281375923515744595728023462271438)]⟩))) (branch 3436729 (branch 3408554 (offerAt 3393121 ⟨127,1531,8190,w115,[(13,w115),(17,w3),(31,w8),(79,w5),(127,w115)]⟩) (offerAt 3408554 ⟨127,1486,8190,457984343096821619735362863299822627,[(29,w60),(47,w91),(61,w0),(103,w4)]⟩)) (branch 3441145 (offerAt 3436729 ⟨127,1630,8190,417524376590108544126840009118734002,[(5,w19),(17,w3),(61,w0),(103,w4)]⟩) (offerAt 3441145 ⟨2503,29467,8190,w53,[(127,w53),(313,w53),(991,w13),(1663,w53),(2143,w53)]⟩)))) (branch 3668017 (branch 3609712 (branch 3574867 (offerAt 3537400 ⟨103,673,126,2458969520986660083110911480038210775,[(13,w154),(29,1475062120106787803761836921839355425),(61,w154)]⟩) (offerAt 3574867 ⟨2143,36400,8190,w155,[(13,w106),(67,w106),(487,w24),(631,w155)]⟩)) (branch 3642142 (offerAt 3609712 ⟨7927,62533,8190,w54,[(127,w54),(313,11324720386438474210668509060195778),(823,w54),(991,w54),(4327,w54)]⟩) (offerAt 3642142 ⟨103,811,126,2475325991456981124323089271862868890,[(29,1458705649636466762549659130014697310),(61,w0),(103,839167366019576975248765986268232335)]⟩))) (branch 3697135 (branch 3692098 (offerAt 3668017 ⟨8191,111310,131070,w78,[(127,w78),(541,w43),(823,w78),(2503,w7),(7927,w78)]⟩) (offerAt 3692098 ⟨8191,72250,131070,w156,[(487,w24),(631,w156),(1741,w134)]⟩)) (branch 3704518 (offerAt 3697135 ⟨1689607,48698662,2147483646,w116,[(127,50349314348396234764535453423509),(271,w76),(1663,114185040077256794385994178042621),(5023,w116),(15607,w76),(16381,20286124708599206022385489104170),(1048573,w116)]⟩) (offerAt 3704518 ⟨16381,207784,131070,w55,[(67,w101),(631,w55),(1663,w55),(8191,w55),(15583,w55)]⟩))))) (branch 3905308 (branch 3785524 (branch 3768481 (branch 3750265 (offerAt 3739501 ⟨262111,3250069,524286,w33,[(127,w33),(823,w145),(2503,w33),(4327,w33),(7927,w33),(8191,649116964274299081661562579689115),(131071,w33)]⟩) (offerAt 3750265 ⟨103,589,126,w117,[(13,w117),(67,w117),(79,w5)]⟩)) (branch 3782557 (offerAt 3768481 ⟨132,4795,8190,141932165556178712602033204351102487,[(5,w19),(61,w0),(67,w90),(103,w4)]⟩) (offerAt 3782557 ⟨5023,48118,8190,w157,[(157,w157),(271,w6),(1951,w20),(3301,w113)]⟩))) (branch 3867772 (branch 3789388 (offerAt 3785524 ⟨8191,65545,131070,w158,[(271,w6),(1951,w20),(3301,w113),(5023,w158)]⟩) (offerAt 3789388 ⟨127,940,8190,w11,[(47,907504357429761206224764600946232193),(61,w0),(79,w5),(103,724005036001996730773137462620783429)]⟩)) (branch 3902755 (offerAt 3867772 ⟨8191,83431,131070,w79,[(127,w79),(541,w43),(823,w79),(991,w79),(2503,w7)]⟩) (offerAt 3902755 ⟨1663,15544,8190,w118,[(13,w118),(313,w9),(487,w118),(541,w18)]⟩)))) (branch 4032613 (branch 3970996 (branch 3916555 (offerAt 3905308 ⟨34687,1224115,131070,w34,[(127,w34),(1663,w34),(1951,w132),(5023,w34),(16381,w34),(34687,w34)]⟩) (offerAt 3916555 ⟨16381,371872,131070,w56,[(127,w56),(271,w6),(1663,w56),(1951,w56),(5023,w56),(8191,w21)]⟩)) (branch 4012051 (offerAt 3970996 ⟨63926143,1289469631,2147483646,w57,[(127,w28),(271,w94),(5023,w57),(16381,w28),(499423,w57),(524287,w57),(54493183,w57)]⟩) (offerAt 4012051 ⟨15583,157723,131070,w119,[(67,w101),(487,5214496023428069615910033353127575),(631,w119),(1663,w119),(8191,w22)]⟩))) (branch 4070540 (branch 4050691 (offerAt 4032613 ⟨8191,93310,131070,w159,[(127,w12),(157,w12),(271,w6),(1663,w159),(1951,w20)]⟩) (offerAt 4050691 ⟨66572383,2058347986,2147483646,w17,[(127,w17),(271,w94),(5023,w17),(16381,w17),(524287,w17),(54493183,w17),(63926143,w17)]⟩)) (branch 4139494 (offerAt 4070540 ⟨47,283,126,w126,[(5,w39),(13,w2)]⟩) (branch 4157917 (offerAt 4139494 ⟨541,8662,8190,w120,[(13,w1),(271,w120),(313,w9),(487,w120)]⟩) (offerAt 4157917 ⟨127,4510,8190,w160,[(5,w19),(13,w1),(61,w0),(67,225827332978184680534512703695821226),(127,w160)]⟩)))))))))
theorem localResult (saved : ∀t∈frontier,Certified t) : Certified start :=
  certified_walk hint pick (fun t => decide (t∈frontier)) (fun t ok => saved t (of_decide_eq_true ok))
    22 start (by decide +kernel)
end OMA.Closed257Single.R0007

namespace OMA.Closed257Single
open Search
theorem done0000 : Certified R0000.start := by
  apply R0000.localResult
  intro t ht
  simp [R0000.frontier] at ht
theorem done0001 : Certified R0001.start := by
  apply R0001.localResult
  intro t ht
  simp [R0001.frontier] at ht
theorem done0002 : Certified R0002.start := by
  apply R0002.localResult
  intro t ht
  simp only [R0002.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact done0000
  · exact done0001
theorem done0003 : Certified R0003.start := by
  apply R0003.localResult
  intro t ht
  simp [R0003.frontier] at ht
theorem done0004 : Certified R0004.start := by
  apply R0004.localResult
  intro t ht
  simp [R0004.frontier] at ht
theorem done0005 : Certified R0005.start := by
  apply R0005.localResult
  intro t ht
  simp [R0005.frontier] at ht
theorem done0006 : Certified R0006.start := by
  apply R0006.localResult
  intro t ht
  simp only [R0006.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact done0004
  · exact done0005
theorem done0007 : Certified R0007.start := by
  apply R0007.localResult
  intro t ht
  simp only [R0007.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact done0002
  · exact done0003
  · exact done0006
end OMA.Closed257Single

namespace OMA.Closed257Single
open Search
theorem bound {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P) (no19 : 19∉P)
    (closed : ∀p∈P,¬257∣p+1)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*∏p∈P,p := by
  apply finish _ pr base no19 closed ledger strict
  exact sound_certificate (show Certified initial from done0007)
end OMA.Closed257Single

namespace OMA.Closed257Single
open Finset Search

theorem closed257 {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (base : ({5,7,11,13,23,137,547} : Finset ℕ)⊆P) (no19 : 19∉P)
    (mem : 257∈P) (closed : ∀p∈P,¬257∣p+1)
    (ledger : ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p)) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p) := by
  obtain ⟨b,L⟩ := ledger
  have rules := (ledger_facts pr L).1
  have h43 := rules.step 43 (by norm_num) (by decide) 257 mem (by decide)
  apply bound pr _ no19 closed ⟨b,L⟩ strict
  intro p hp
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)

end OMA.Closed257Single

#print axioms OMA.Closed257Single.closed257
