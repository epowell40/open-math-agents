import NightCurveReduction

/-
Portions copyright (c) 2026 Lean FRO, LLC. Authors: Kim Morrison.
HexECPP and HexECPPTheory, Apache License 2.0.
Sources c3127662195cab3c24c729c4bd5f0e8324835c79 and 2911ff9bb39ce993181c03d4c035279744d700bf.
Adapted to Lean 4.33.1 with its standard binary length. The final primality step uses
the elementary bound of two affine points per x-coordinate instead of Hasse's theorem.
-/
namespace Hex.ECPP
/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)



/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((Nat.log2 q + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (Nat.log2 q + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (Nat.log2 q + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self)] using hrep



private def curveCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem curveCode_injective (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (curveCode p a b) := by
  intro P Q eq
  cases P with
  | zero => cases Q <;> simp_all [curveCode]
  | some x y h =>
    cases Q with
    | zero => simp [curveCode] at eq
    | some x' z k =>
      have pair : (x, decide (y.val ≤ (-y).val)) = (x', decide (z.val ≤ (-z).val)) := Option.some.inj eq
      have xx := congrArg Prod.fst pair
      change x = x' at xx
      subst x'
      have signs := congrArg Prod.snd pair
      change decide (y.val ≤ (-y).val) = decide (z.val ≤ (-z).val) at signs
      have ys := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
      have zs := (WeierstrassCurve.Affine.equation_iff _ _).mp k.1
      simp [shortCurve] at ys zs
      have square : y^2 = z^2 := ys.trans zs.symm
      have same : y=z := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with same|neg
        · exact same
        · rw [neg,neg_neg] at signs
          have val : (-z).val = z.val := by
            by_cases le : (-z).val ≤ z.val <;> by_cases ge : z.val ≤ (-z).val <;> simp_all <;> omega
          exact neg.trans (ZMod.val_injective p val)
      subst z
      rfl

theorem natPrime_of_large_step {n a b x y discrInv q : ℕ} {inverses : List ℕ}
    (hq : q.Prime) (large : 4*n < (q-1)^2)
    (h : checkStep n a b x y discrInv inverses q = true) : n.Prime := by
  obtain ⟨hn3, hmod, _, _, hcurve, hdisc, hsize, hreplay⟩ := checkStep_facts h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpDiv : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hpDiv hmod
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic hpPrime hp3 hpDiv hdisc
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hpPrime hp3 hpDiv hdisc hcurve
  have hzero : q • P = 0 := replay_zero hpDiv (by omega) _ P hP hreplay
  letI : Fintype (shortCurve p a b).toAffine.Point := Fintype.ofInjective _ (curveCode_injective p a b)
  have order := prime_order_le_card hq hP0 hzero
  have card := Fintype.card_le_of_injective _ (curveCode_injective p a b)
  simp only [Fintype.card_option,Fintype.card_prod,ZMod.card,Fintype.card_bool] at card
  have small : q-1 ≤ 2*p := by omega
  have sq := Nat.pow_le_pow_left small 2
  nlinarith [sq, hpSq]
end Hex.ECPP
#print axioms Hex.ECPP.natPrime_of_large_step
