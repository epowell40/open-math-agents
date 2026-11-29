import DayFermatPaths

/-! An elementary bound on each remaining denominator in an exact product of abundancy ratios. -/
namespace OMA.FermatPaths.DenominatorBound
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000

private theorem spread (S : Finset ℕ) (v : ℕ → ℕ) (b : ℕ) (lower : ∀i∈S,b≤v i) :
    (b+1)*(∏i∈S,(v i+1)) ≤ (b+1)*(∏i∈S,v i)+S.card*(∏i∈S,(v i+1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T fresh ih =>
    have low := lower a (mem_insert_self ..)
    have prev := ih (fun i hi => lower i (mem_insert_of_mem hi))
    let X := ∏i∈T,v i
    let Y := ∏i∈T,(v i+1)
    change (b+1)*Y≤(b+1)*X+T.card*Y at prev
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh]
    change (b+1)*((v a+1)*Y)≤(b+1)*(v a*X)+(T.card+1)*((v a+1)*Y)
    have lift := Nat.mul_le_mul_left (v a) prev
    have tail := Nat.mul_le_mul_right Y low
    nlinarith only [lift,tail,Nat.zero_le (T.card*Y)]

theorem integer_gap {S : Finset ℕ} {v : ℕ → ℕ} {A P b : ℕ}
    (nonempty : S.Nonempty) (pos : ∀i∈S,0<v i) (ap : 0<A)
    (low : ∀i∈S,b≤v i)
    (balance : A*(∏i∈S,(v i+1))=2*P*(∏i∈S,v i)) :
    A<2*P ∧ (b+1)*(2*P-A)≤2*P*S.card := by
  let X := ∏i∈S,v i
  let Y := ∏i∈S,(v i+1)
  have xp : 0<X := Finset.prod_pos pos
  have less : X<Y := Finset.prod_lt_prod_of_nonempty pos (fun i _ => Nat.lt_succ_self (v i)) nonempty
  change A*Y=2*P*X at balance
  have a : A<2*P := by
    have strict := Nat.mul_lt_mul_of_pos_left less ap
    rw [balance] at strict
    exact (Nat.mul_lt_mul_right xp).mp strict
  have up := spread S v b low
  change (b+1)*Y≤(b+1)*X+S.card*Y at up
  have scaled := Nat.mul_le_mul_left (2*P) up
  have eq := congrArg (fun w : ℕ => (b+1)*w) balance
  change (b+1)*(A*Y)=(b+1)*(2*P*X) at eq
  have div : ((b+1)*(2*P))*Y ≤ ((b+1)*A+2*P*S.card)*Y := by nlinarith only [eq,scaled]
  have yp : 0<Y := xp.trans less
  have cleared := (mul_le_mul_iff_left₀ yp).mp div
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le a.le
  have dd : 2*P-A=d := by omega
  rw [dd]
  constructor
  · exact a
  · nlinarith only [cleared,congrArg (fun w : ℕ => (b+1)*w) hd]

private theorem first_bound {S : Finset ℕ} {v : ℕ → ℕ} {A P b : ℕ}
    (nonempty : S.Nonempty) (pos : ∀i∈S,0<v i) (ap : 0<A)
    (low : ∀i∈S,b≤v i)
    (balance : A*(∏i∈S,(v i+1))=2*P*(∏i∈S,v i)) : b≤2*S.card*P := by
  obtain ⟨apos,gap⟩ := integer_gap nonempty pos ap low balance
  have d : 1≤2*P-A := by omega
  have lim := Nat.mul_le_mul_left (b+1) d
  rw [Nat.mul_one] at lim
  nlinarith only [lim,gap]

theorem factor_bound (k : ℕ) {S : Finset ℕ} {v : ℕ → ℕ} {A P C : ℕ}
    (card : S.card≤k+1) (cap : 2*S.card≤C) (pos : ∀i∈S,0<v i) (ap : 0<A) (pp : 0<P)
    (balance : A*(∏i∈S,(v i+1))=2*P*(∏i∈S,v i)) (i : ℕ) (mem : i∈S) :
    v i≤(C*P)^(2^k) := by
  induction k generalizing S A P with
  | zero =>
    obtain ⟨a,ma,least⟩ := Finset.exists_min_image S v ⟨i,mem⟩
    have eq : a=i := Finset.card_le_one.mp (by omega : S.card≤1) a ma i mem
    subst a
    simpa using (first_bound ⟨i,mem⟩ pos ap least balance).trans (Nat.mul_le_mul_right P cap)
  | succ k ih =>
    obtain ⟨a,ma,least⟩ := Finset.exists_min_image S v ⟨i,mem⟩
    have vb := (first_bound ⟨i,mem⟩ pos ap least balance).trans (Nat.mul_le_mul_right P cap)
    have cp : 0<C*P := (pos a ma).trans_le vb
    by_cases eq : a=i
    · subst a
      exact vb.trans (Nat.le_self_pow (by positivity) (C*P))
    let T := S.erase a
    have ct : T.card=S.card-1 := Finset.card_erase_of_mem ma
    have csmall : T.card≤S.card := by omega
    have bal : (A*(v a+1))*(∏j∈T,(v j+1))=2*(P*v a)*(∏j∈T,v j) := by
      rw [←Finset.mul_prod_erase S (fun j => v j+1) ma,←Finset.mul_prod_erase S v ma] at balance
      dsimp [T]
      nlinarith only [balance]
    have sub := ih (S:=T) (A:=A*(v a+1)) (P:=P*v a) (by omega)
      ((Nat.mul_le_mul_left 2 csmall).trans cap)
      (fun j hj => pos j (Finset.mem_of_mem_erase hj)) (by positivity)
      (Nat.mul_pos pp (pos a ma)) bal (Finset.mem_erase.mpr ⟨Ne.symm eq,mem⟩)
    have base : C*(P*v a)≤(C*P)^2 := by
      simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_left (C*P) vb
    calc
      _≤_ := sub
      _≤((C*P)^2)^(2^k) := Nat.pow_le_pow_left base _
      _=_ := by rw [←pow_mul,pow_succ' 2 k]

end OMA.FermatPaths.DenominatorBound
#print axioms OMA.FermatPaths.DenominatorBound.factor_bound
