import DaySparseSimple

/-! Finite certificates for prime factors forbidden in the component of
a sole large repeated odd prime. -/
namespace OMA.FermatPaths

structure SingleCase (n z : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  only : Only n z
  member_z : z∈n.primeFactors
  large : 2100≤z
  high : 9<padicValNat 2 n

theorem selected_case {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (idx : t∈listed)
    (level : padicValNat 2 n%(2*2^t)=2^t) (only : Only n z) : SingleCase n z := by
  have large := repeat_lower h idx level only
  have any : ∃p : ℕ,p.Prime ∧ 2<p ∧ p^2∣n := by
    by_contra! absent
    have zero := repeat_lower h idx level (z:=0) (fun p pr gt sq => False.elim (absent p pr gt sq))
    omega
  obtain ⟨p,pr,gt,sq⟩ := any
  have eq := only p pr gt sq
  subst p
  have mem := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self z (by decide : 2≠0)).trans sq,h.2.ne'⟩
  have low : 10≤t := by simp only [listed,Finset.mem_insert,Finset.mem_singleton] at idx; omega
  have power := Nat.pow_le_pow_right (n:=2) (by decide) low
  have le := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at le
  exact ⟨h,only,mem,by omega,by omega⟩

def Absent (z p : ℕ) := ∀{n : ℕ}, SingleCase n z → p∉n.primeFactors

theorem absent_terminal {z p : ℕ} (gt : 2<p) (not5 : p≠5) (different : p≠z)
    (res : p%3=2) : Absent z p := by
  intro n C mem
  have five := (singleton_five_chain C.perfect C.only (Nat.prime_of_mem_primeFactors C.member_z) C.large C.high).1
  exact (unique_small_residue C.perfect C.only C.large five mem gt res).elim not5 different

theorem absent_parent {z p q : ℕ} (gt : 2<p) (different : p≠z) (prime : q.Prime)
    (odd_prime : 2<q) (shift : q∣p+1) (absent : Absent z q) : Absent z p := by
  intro n C mem
  have simple := simple_at C.perfect C.only mem gt different
  exact absent C (member C.perfect mem prime odd_prime (show q∣component n p by rwa [simple]))

def Missing (z p : ℕ) := ∀{n : ℕ}, SingleCase n z → ¬p∣component n z

theorem absent_component {z p : ℕ} (prime : p.Prime) (gt : 2<p) (absent : Absent z p) :
    Missing z p := by
  intro n C div
  exact absent C (member C.perfect C.member_z prime gt div)

theorem five_missing (z : ℕ) : Missing z 5 := by
  intro n C
  exact no_five_in_repeated_component C.perfect C.only C.member_z C.large C.high

def iterSquare (p z : ℕ) : ℕ → ℕ
  | 0 => z%p
  | j+1 => let v := iterSquare p z j; v*v%p

theorem iter_spec (p z j : ℕ) : iterSquare p z j=z^(2^j)%p := by
  induction j with
  | zero => simp [iterSquare]
  | succ j ih =>
    rw [iterSquare,ih,pow_succ,show 2^j*2=2^j+2^j by omega,pow_add]
    exact (Nat.mul_mod _ _ _).symm

theorem no_power_layer {n z p j : ℕ} (C : SingleCase n z) (absent : Missing z p)
    (hit : (iterSquare p z j+1)%p=0) : (n.factorization z)%(2*2^j)≠2^j := by
  intro level
  have div : p∣z^(2^j)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [iter_spec,Nat.mod_add_mod] using hit
  have larger := div.trans (layer_divisor (z:=z) level)
  exact absent C (by simpa only [component,Nat.add_comm 1] using larger)

end OMA.FermatPaths
#print axioms OMA.FermatPaths.selected_case
#print axioms OMA.FermatPaths.no_power_layer
