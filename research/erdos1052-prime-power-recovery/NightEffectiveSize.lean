import NightSparseCount

/-! An explicit size bound from the integer gap between the partial product
of unitary abundancy factors and 2. -/
namespace OMA.PerfectRecovery.Sparse
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_primeFactors_le)

private theorem tail_weight (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (low : ∀i∈s, m ≤ f i + 1) :
    m*(∏i∈s,(f i+1)) ≤ m*(∏i∈s,f i)+s.card*(∏i∈s,(f i+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := ih (fun j hj => low j (mem_insert_of_mem hj))
    have hm := low i (mem_insert_self i s)
    simp only [prod_insert hi,card_insert_of_notMem hi]
    let U := ∏j∈s,(f j+1)
    let V := ∏j∈s,f j
    change m*U ≤ m*V+s.card*U at h
    change m*((f i+1)*U) ≤ m*(f i*V)+(s.card+1)*((f i+1)*U)
    calc
      _ = f i*(m*U)+m*U := by ring
      _ ≤ f i*(m*V+s.card*U)+(f i+1)*U := Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hm)
      _ ≤ _ := by nlinarith [Nat.zero_le (s.card*U)]

private theorem whole_envelope (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (kpos : 0<k)
    (A B : ℕ) (apos : 0<A) (bpos : 0<B) (positive : ∀i∈s, 0<f i) (small : s.card≤k)
    (balance : A*(∏i∈s,(f i+1)) = 2*B*(∏i∈s,f i)) :
    B*(∏i∈s,f i) ≤ (2*k*B)^(2^s.card) := by
  classical
  induction s using Finset.strongInductionOn generalizing A B with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,least⟩ := s.exists_min_image f ne
      let t := s.erase i
      have fi := positive i hi
      let U := ∏p∈s,(f p+1)
      let V := ∏p∈s,f p
      have vp : 0<V := prod_pos positive
      have up : 0<U := prod_pos (fun p _ => Nat.succ_pos (f p))
      have lt : V<U := Finset.prod_lt_prod positive (fun p _ => Nat.le_succ _) ⟨i,hi,Nat.lt_succ_self _⟩
      change A*U=2*B*V at balance
      have gap : A+1≤2*B := by
        by_contra! bad
        have hle : 2*B ≤ A := by omega
        have hu := Nat.mul_le_mul_right U hle
        have hv := Nat.mul_lt_mul_of_pos_left lt (by omega : 0<2*B)
        omega
      have weight := tail_weight s f (f i) (fun p hp => (least p hp).trans (Nat.le_succ _))
      change f i*U ≤ f i*V+s.card*U at weight
      have first : f i ≤ 2*k*B := by
        have ws := Nat.mul_le_mul_left (2*B) weight
        have gs := Nat.mul_le_mul_right (f i*U) gap
        have eq : f i*(A*U)= f i*(2*B*V) := congrArg (f i * ·) balance
        have tail := Nat.mul_le_mul_left (2*B*U) small
        apply Nat.le_of_mul_le_mul_right (c := U) _ up
        nlinarith [ws,gs,eq,tail]
      have splitU := Finset.mul_prod_erase s (fun p => f p+1) hi
      have splitV := Finset.mul_prod_erase s f hi
      have step : (A*(f i+1))*(∏p∈t,(f p+1)) = 2*(B*f i)*(∏p∈t,f p) := by
        change (A*(f i+1))*(∏p∈s.erase i,(f p+1))=2*(B*f i)*(∏p∈s.erase i,f p)
        calc
          _ = A*U := by dsimp [U]; rw [mul_assoc,splitU]
          _ = 2*B*V := balance
          _ = _ := by dsimp [V]; rw [←splitV]; ring
      have ct : t.card+1=s.card := Finset.card_erase_add_one hi
      have rest := ih t (Finset.erase_ssubset hi) (A*(f i+1)) (B*f i) (by positivity) (by positivity)
        (fun p hp => positive p (mem_of_mem_erase hp)) (by omega) step
      have bas : 2*k*(B*f i) ≤ (2*k*B)^2 := by nlinarith [Nat.mul_le_mul_left (2*k*B) first]
      calc
        B*(∏p∈s,f p) = (B*f i)*(∏p∈t,f p) := by dsimp [t]; rw [mul_assoc,splitV]
        _ ≤ _ := rest
        _ ≤ ((2*k*B)^2)^(2^t.card) := Nat.pow_le_pow_left bas _
        _ = (2*k*B)^(2^s.card) := by rw [←pow_mul,←ct,pow_succ]; congr 1; omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst s
      simp only [prod_empty,card_empty,pow_zero,pow_one,mul_one]
      exact Nat.le_mul_of_pos_left B (by omega)

/-- A fixed upper bound on the count of distinct primes gives an explicit size bound. -/
theorem size_from_factor_count {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (kp : 0<k) (hk : n.primeFactors.card≤k) : n≤(2*k)^(2^k) := by
  let f (p : ℕ) := p^n.factorization p
  have prod : (∏p∈n.primeFactors,f p) = n := prod_primeFactors_pow_self h.2.ne'
  have bal : 1*(∏p∈n.primeFactors,(f p+1))=2*1*(∏p∈n.primeFactors,f p) := by
    simpa only [one_mul,mul_one,prod,f,Nat.add_comm 1] using (prod_eq_two_mul h)
  have bound := whole_envelope n.primeFactors f k kp 1 1 (by decide) (by decide)
    (fun p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos) hk bal
  simp only [one_mul,mul_one,prod] at bound
  exact bound.trans (Nat.pow_le_pow_right (by omega : 0<2*k) (Nat.pow_le_pow_right (by decide) hk))

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.size_from_factor_count
