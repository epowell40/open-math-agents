import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT127.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,43,47,61,127,137,257,547}

def cost (p : ℕ) : ℕ :=
  if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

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

structure Conditions (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  fixed : core ⊆ P
  closedEnds : ∀ p ∈ P, ¬257 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  hasThirteen : 13 ∈ P
  no37 : 37 ∉ P
  noOther : 103 ∉ P

theorem budget {a P} (C : Conditions a P) : ∑ p ∈ P \ core, cost p ≤ 1 := by
  have divcost (p : ℕ) : 3^(cost p) ∣ p+1 := by
    unfold cost
    split <;> (first | assumption | skip)
    split <;> (first | assumption | skip)
    split <;> simp_all
  have hd : 3^(∑ p ∈ P, cost p) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divcost p)
  have h7 : ∑ p ∈ P, cost p ≤ 7 := by
    by_contra! h
    have hm : 3^8 ∣ 2^(a+1)*2187*(∏ p ∈ P, p) :=
      C.balance ▸ (((Nat.pow_dvd_pow 3 h).trans hd).mul_left ((2^a+1)*2188))
    have hd' : 2187*3 ∣ 2187*(2^(a+1)*(∏ p ∈ P, p)) := by
      convert hm using 1 <;> ring
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2187) hd'
    rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hp
    · have := Nat.prime_three.dvd_of_dvd_pow h2
      norm_num at this
    · obtain ⟨p,hpP,hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hp
      exact (C.primes p hpP).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.primes p hpP).1).mp hdiv).symm
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 6 := by decide
  omega

def ab (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def loss (p : ℕ) : ℚ := 1/((p:ℚ)+1)
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def upper : ℚ := 4374/2188
def lower : ℚ := upper*((2:ℚ)^64/((2:ℚ)^64+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

theorem divisors {a P} (C : Conditions a P) : Divisors P := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(C.primes p hp).1,(C.primes p hp).2.1⟩
  have eqn : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*(∏ p ∈ P, p) := C.balance
  obtain ⟨step,_,single,_,_,sq,_,_⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have pr := C.primes p hp
    have := pr.1.two_le
    exact ⟨pr.1,by omega⟩
  all_goals intro q pr gt
  · exact step q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact single q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact sq q pr (by omega) (by simpa using (show q ≠ 3 by omega))

theorem mass_interval {a P} (C : Conditions a P) (ha : 64 ≤ a) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (C.primes p hp).1.pos
  have castBal : ((2:ℚ)^a+1)*2188*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*2187*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.balance
    push_cast at h
    exact h
  have mass : (∏ p ∈ P, ab p) = upper*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    simp only [ab,Finset.prod_div_distrib,upper]
    rw [pow_succ] at castBal
    have hp : 0 < (2:ℚ)^a+1 := by positivity
    field_simp
    linarith
  have grow : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 0 < (2:ℚ)^a+1 := by positivity
  rw [mass]
  constructor
  · unfold lower
    apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  · have lt : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := by
      apply (div_lt_iff₀ hp).2; linarith
    simpa using mul_lt_mul_of_pos_left lt (by norm_num [upper] : 0 < upper)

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
  two : b ≤ 2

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
      by_cases h27 : 27 ∣ p+1 <;> by_cases h9 : 9 ∣ p+1 <;> simp [cost,h27,h9,hd] at hz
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

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2*(F.length+b)+4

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

theorem exact_three {p : ℕ} (h : cost p≤2) :
    (p+1).factorization 3 = cost p := by
  have nz : p+1 ≠ 0 := by omega
  have no27 : ¬27∣p+1 := by
    intro hd
    simp [cost,hd] at h
  have not3 : ¬3≤(p+1).factorization 3 := fun hh =>
    no27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h9 : 9∣p+1
  · have ge : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
    simp [cost,no27,h9]; omega
  · have lt : ¬2≤(p+1).factorization 3 := fun hh =>
      h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h3 : 3∣p+1
    · have ge : 1≤(p+1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
      simp [cost,no27,h9,h3]; omega
    · simp [cost,no27,h9,h3,Nat.factorization_eq_zero_of_not_dvd h3]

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

def lowNum : ℕ := 4374*2^64
def lowDen : ℕ := 2188*(2^64+1)
def above (s : State) : Bool := decide (4374*s.den ≤ 2188*s.num)
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget*lowNum*s.den/(lowNum*s.den-lowDen*s.num)+1)
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget<k ∧ s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget))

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

def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def smallFactors : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

def keep (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  (decide (547<q) || decide (q≠13 ∧ q∉core ∧ q≠37 ∧ q≠103)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have h : s.cut<p ∧ p≠13 ∧ p∉core ∧ p≠37 ∧ p≠103 :=
    ⟨H.pref.cut p hp,fun eq => pQ (eq ▸ H.pref.init (by decide : 13∈core)),fun pc => pQ (H.pref.init pc),fun eq => C.no37 (eq ▸ pP),fun eq => C.noOther (eq ▸ pP)⟩
  obtain ⟨_,h13,hcore,h37,hother⟩ := h
  simp [keep,h13,hcore,h37,hother,no]

def massCut (s : State) : ℕ :=
  max s.cut (2188*s.num/(4374*s.den-2188*s.num))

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

def initial : State := ⟨3,[13,19,47,61,127],1,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

theorem start {a P} (C : Conditions a P) : Fits C core initial := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · decide
    · intro p hp
      exact (D.prime p (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq pr gt dv
      obtain ⟨pP,pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3<s) (ht : t∈core) (hd : s∣t+1) (h : s∣p+1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 31 61 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT127.Search

namespace OMA.SuppliersT127.Search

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
    by_cases h : 27∣p+1 <;> by_cases k : 9∣p+1 <;> simp [cost,h,k,dv] at hz
  · have := pr.two_le
    have hm : q ∈ parents p := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,by omega⟩
    simpa [hp.1] using hm

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {P Q F x b M} (D : Divisors P) (S : Prefix P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 4/(M:ℚ) := by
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
  have bm := mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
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

end OMA.SuppliersT127.Search


namespace OMA.SuppliersT127.Search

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

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (2*unit≤(z.1-1)*payment s o z.1 z.2)

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

def offerOK (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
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
    (pool s o:ℚ)/unit + 4/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+4*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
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
       else decide (2*unit≤(p-1)*payment s o p (cost p)))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+pathWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · omega
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+pathWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have pay : 2*unit ≤ (p-1)*payment s o p (cost p) := by
      by_cases small : p≤o.h
      · simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · exact far_payment s o (by omega) nthree ntick nz
    have bound := ordinary_price (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2 pay
    rwa [payment_quotient,sub] at bound
  have ppos (p : ℕ) (hp : p∈P\Q) : 0≤pathWeight p := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).2
    unfold pathWeight
    exact one_div_nonneg.mpr (by linarith)
  have upperBound := priced_loss D S pathWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    ppos (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => ordinary_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersT127.Search


namespace OMA.SuppliersT127.Search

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

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && (branches factor s k).all (smartWalk factor pick stop d)
    | some o => offerOK factor s o && (branches factor s o.k).all (smartWalk factor pick stop d)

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
        exact branch_sound factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))

end OMA.SuppliersT127.Search

namespace OMA.SuppliersT127.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23,31,173,19,53] else [23,37,317,17,389,47,16883,353,19,967,113]) else (if r < 3 then [43,1453,2381,359,71,149,7607,4951,103] else (if r < 4 then [31,1427,23167,167,353] else [23,991,3761,31,211,53,97,37,419,43,76717,263,113,107,131]))) else (if r < 7 then (if r < 6 then [229,89,31,181,19,41,193,557,71,17,29] else [67,19,103,257,61,769,2029,859]) else (if r < 8 then [17,359,31,12553,191,317,67,59] else (if r < 9 then [37,251,139,709,59] else [59,97,3529,17,61,613,461,1933,185089])))) else (if r < 15 then (if r < 12 then (if r < 11 then [19,83,101,137,4861,733,53,97,2969] else [23,457,461,587,61,31,73,167,53281,449,5813,1871]) else (if r < 13 then [19,4787,1117,41,41113,101] else (if r < 14 then [53,19,17,23,157,229,263,43,1543,19603,127,113171,313,59,29,354911] else [409,37,311,23,229,41,2377,17,499]))) else (if r < 17 then (if r < 16 then [37,1637,109,17,158993,929] else [17,43,6131,3089,29,5857,31,10267,89,19,431]) else (if r < 18 then [37,353,67,17,23917,251,36683,24251,53,81817,29] else (if r < 19 then [37,139,107,31,17,71,859,151,2143,79] else [97,37,79,103,311,73,233,359,39679,43,121421,991,181399])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [17,157,661,193,37,127,3457,43,2791,29,163,139,41,44633,20809,8731,23,137] else [23,41,43,251,397,17,4903,59]) else (if r < 23 then [17,37,47,359,137,5527,97,23] else (if r < 24 then [23,313,17,31,41,2797] else [23,59,2239,43,1607,409,3931,107,3209,19,397]))) else (if r < 27 then (if r < 26 then [29,37,17,3637,41597,59,14561,19,3797] else [23,17,61,29,43,47,103,853,19,101,4519,311197,4813]) else (if r < 28 then [17,23,19,29,83,47,199,7019,113,268013] else (if r < 29 then [37,17,71,79,233,283,29,101,227,46103] else [43,3457,2221,67,263,2447])))) else (if r < 35 then (if r < 32 then (if r < 31 then [53,17449,59,113,73,653,19] else [37,23,17,499,137,79,110321,6983,227]) else (if r < 33 then [17,31,41,73,19,3833,113,193,57527,197] else (if r < 34 then [19,23,1373,211,2437,11059,17,4937,47,709,281,421,5800591] else [31,191,337,61,163,89,17,439,173,37,1423,2351]))) else (if r < 37 then (if r < 36 then [23,157,11113,17,131,43] else [17,181,19,137,67,29,59,131,31,2297,909071]) else (if r < 38 then [31,17,29,19,23,18671,227,103] else (if r < 39 then [23,379,1667,97,19,103,281,17,2339] else [37,17,89,101,557,8893,61])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [43,41,79,37,31,12637,17,109,113,83,59,571,193] else [23,19,59,127,17,277,31,43,47,199]) else (if r < 43 then [19,421,73,283,47,71] else (if r < 44 then [53,19,131,71,31,151,109,229,3571] else [19,23,313,73,1747,127,3391,71,227,43,17,47,1215649,116741]))) else (if r < 47 then (if r < 46 then [37,29,47,31,599,439,41,17,19] else [17,19,29,31,23,131,269,13627,2731,13417,13367,137]) else (if r < 48 then [23,17,19,179,419,223,107] else (if r < 49 then [17,53,23,29,31,7727,47,19] else [17,313,23,727,1483,109,97,43,61,27827])))) else (if r < 55 then (if r < 52 then (if r < 51 then [17,139,47,19,107,43,101,3257,29] else [19,691,29,107,23,4229,37,653,223,139]) else (if r < 53 then [29,17,37,3371,107,563,269,5867,251,281,163] else (if r < 54 then [19,71,2129,283,1907,5849,39181,79,193,227,523,73,2797] else [47,227,1201,1531,1019,97,359,19,23,223]))) else (if r < 57 then (if r < 56 then [23,59,47,31,317,1489,29,71,593,18637,149,277,19,877,41,62903] else [53,71,337,23,593,101,47,5743,73,37]) else (if r < 58 then [37,17,101,43,73,4703,367,151,163,241,31,1861,47,14293] else (if r < 59 then [37,59,1697,1171,23,2903,97,17,41,19] else [17,313,59,19,653,157,12239,43,3823,22283])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [691,83,907,113,223211,17,19] else [19,103,107,7937,163633,17,179]) else (if r < 63 then [47,7841,4423,8431,83,101,331613] else (if r < 64 then [31,163,16097,14983,146203] else [23,41,17,61,127,691,29,19,59,181,1087]))) else (if r < 67 then (if r < 66 then [19,29,23,1019,227,1621,17,107,997,81049,47,223] else [47,197,61,3109,907,1171,71,167,23,17]) else (if r < 68 then [31,12251,2803,61,3677,37,74381,71,1553,373] else (if r < 69 then [29,149,607,359,8819,23,643,3109,67213,7433,17,37] else [19,53,41,2347,599,97,257,173,1103,1237])))) else (if r < 75 then (if r < 72 then (if r < 71 then [83,23,19,127,47,61,1447,79,359,71,271] else [17,277,31,1987,61,7577,421,4643]) else (if r < 73 then [17,31,29,281,113,37,23,19,59,211,151,163,349381,797] else (if r < 74 then [43,467,31,83,823,59,193,29,811] else [19,29,23,317,857,71,4013,1361,677,5741,17,181,3643,601]))) else (if r < 77 then (if r < 76 then [179,53,59,23,829,17,55717,31] else [53,19,1999,28627]) else (if r < 78 then [31,29,6569,173,89,13933,19] else (if r < 79 then [31,17,107,41,571,13967,71,23,67,15731,1801,3617,269,89] else [17,127,59,19,1723,71,281,29,202757,331,61])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [101,191,47,401,20123,8563] else [29,53,97,67,25307,14303,17,31,113683,179,23,653,37]) else (if r < 83 then [17,373,83,1153,101,31,4421,2897] else (if r < 84 then [19,83,67,37,241,293,157,163,1087] else [17,181,23,113,7817,79,83,229,73,1187,101,157]))) else (if r < 87 then (if r < 86 then [17,29,79,89,19,223,47,167,491,563,63709,53] else [23,199,487,709,43,181,353,449,37,137]) else (if r < 88 then [79,1229,263,163,88289,3947,109,37,9931,17,59,599] else (if r < 89 then [43,61,79,31,197,19] else [19,59,1367,58579,9403,2089,439,1292113])))) else (if r < 95 then (if r < 92 then (if r < 91 then [31,599,2347,19,409,1009,17,1699,271,29,601,218711,41] else [19,41,37,53,23,97,515839,89,197]) else (if r < 93 then [37,17,23,29,1013,179,59,3673,163,607,47,67931,13807,347731] else (if r < 94 then [17,23,22619,10069,463,29,37,4691] else [31,1171,36943,17]))) else (if r < 97 then (if r < 96 then [41,17,23,2143,433,83,71,69431,197,73,367,29,9091,8677] else [109,131,19,971,227,137,6247,17,443,17351,167,53,37]) else (if r < 98 then [17,61,1249,337,11587,76963,677,1621,4993,31,283] else (if r < 99 then [19,941,109,2357,23789,149,59] else [103,449,1061,2473,17,9001,79,113,2719,3361,373,15923,455263,3271])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [17,227,4271,73,4591,145601,521] else [29,41,19,71,1609,347,17,37,9631,23]) else (if r < 103 then [211,53,761,499,71,103,19,43,47,271,7129] else (if r < 104 then [23,367,47,33343,111833,622529,19] else [53,19,17,23,139,113,409,21871,131,43,59,67]))) else (if r < 107 then (if r < 106 then [47,4999,43,19,739,67,89,29,233,137,811] else [17,1451,19,479,97,1571,31,29,53,4519,47]) else (if r < 108 then [23,37,17,29,3823,233,293,263,181,5639,73,19,89,283,53] else (if r < 109 then [37,193,3041,31,1153,461,331,500009,103,79,29] else [73,29,67,1567,23,17,53,79,89519,31,311,41,587,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [359,443,199,71,3163,41,617,110501,107,19] else [701,19,79]) else (if r < 113 then [19,59,29,317,73,797,83,1949] else (if r < 114 then [19,17,73,61,43,2767,29,14965453] else [19,61,29,233,43,17,47,1987,2411,24023]))) else (if r < 117 then (if r < 116 then [43,881,29,103,17,1009,443,32801] else [17,41,23,79,67,691,2161,43,19,37]) else (if r < 118 then [43,41,113,37,31,29,55163,313,7817,106121,21139] else (if r < 119 then [17,41,2659,239,19,79,89,73,523] else [953,19,661,2503,103,41947,4271,43,4093,79,71])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [17,23,97,71,691,4099,2693,41,39863,787,211,193373,29] else [23,37,29,19,199,151,17]) else (if r < 123 then [17,29,53,43,3557,167,79,83,317] else (if r < 124 then [29,1171,31,73,859,5233,19] else [19,53,149,73,31,41,4357,14557,607]))) else (if r < 127 then (if r < 126 then [89,79,1637,83,641,37,19,1103,97] else [43,59,4007,73,17,1877,18077,307,109,107,67,61]) else (if r < 128 then [47,73,17,131,29,71,9013,331,42487,53,2557,23] else (if r < 129 then [37,29,157,67,17,19,37273,41,503,3929,761] else [97,131,73351,17,239,233])))) else (if r < 135 then (if r < 132 then (if r < 131 then [43,199,29,5939,15017,17,37] else [23,7919,19,137,17,571,29,9277,73,1181]) else (if r < 133 then [29,43,89,239,1747,887,263,4793,173,45757,179,109,53,137,45569,61,38287,317,17] else (if r < 134 then [29,421,53,59,31,17,443,41,547,167,337,19] else [61,181,89,3371,31,421,28387,47,79,29]))) else (if r < 137 then (if r < 136 then [17,53,211,101,1783,149,257,23,1069,241,163,1607,61,443,79,557] else [113,347,1289,373,2549,17,31,10193,101,23,19]) else (if r < 138 then [151,79,191,19,89,1009,97,131,22807,28933] else (if r < 139 then [23,47,31,25033,431,73,17,7331,41,199,109] else [23,29,19,37,61,3301,31,17,701,41])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [2213,53,461,31,311,3581,59] else [89,29,1259,71,2011,18457,17]) else (if r < 143 then [53,19,131,1031,17,271,61,73,599,191,357509,5863733,4243] else (if r < 144 then [29,19,3169,1091,41,7529,47,743,2477,53,401,23,534637,83,17,5641] else [19,37,89,29,653,61,569,1117]))) else (if r < 147 then (if r < 146 then [19,83,17,31,9967,29,37,47,101] else [19,647,17,2099,181,29,449,29879,421,47,43]) else (if r < 148 then [19,29,37,617,1213,53,20563,173,181,5477] else (if r < 149 then [17,23,139,61,131,73,1277,3181,109,967,751] else [41,23,1123,97,29,179,17,401,47309,3433,239,13343303])))) else (if r < 155 then (if r < 152 then (if r < 151 then [197,439,19,31,23,37] else [29,53,619,3049,1459,281,17,56957,63347]) else (if r < 153 then [17,41,97,31,36383,73,37,6917] else (if r < 154 then [17,31,1109,919,23,73,409,2767,163,29,149,144611,19] else [1097,79,29,47,809,97,151,17,557,83,523]))) else (if r < 157 then (if r < 156 then [79,19,251,83,41,359,17,211,293,827,37] else [23,13913,37,61,491,193,223,17]) else (if r < 158 then [103,31,571,7699,113,29,337,631,83,22643,619,743,271,137,19] else (if r < 159 then [59,3449,211,251,67,43,19,2251] else [109,79,31,55793,23,47807,3359])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,1429,1129,29,163,823,29983] else [17,19,15683,25121,131,223,1049,1847,13649]) else (if r < 163 then [31,53,1117,59,233,17,97973,1499,29] else (if r < 164 then [19,37,3499,1063,137,29,83,23,307,7247,46549,31,1667,71,113,79] else [109,3659,1201,103,337,23,1721,84551,41,17]))) else (if r < 167 then (if r < 166 then [67,281,6113,101,37,47,31,19,97,96907,17,4729,10457] else [17,9157,337,5351,127,11173,349,6863,43]) else (if r < 168 then [53,17,83,1873,19,43,37,8941,757,23] else (if r < 169 then [251,29,107,1061,43,541,101,193,227,17,4549,1511,23] else [283,4561,37,67,156329,25981])))) else (if r < 175 then (if r < 172 then (if r < 171 then [181,131,29,263,19,4373,23,89,151,331,41,61] else [41,19,227,83,23,113,31,17,163,97,7019,4723,467]) else (if r < 173 then [67,31,17,37,131,41,199,179,97,14447,349] else (if r < 174 then [19,37,3463,31,12641,53,67,41,17,1753] else [17,1931,79,23,7949,751,46219,3761,61,31]))) else (if r < 177 then (if r < 176 then [23,17,79,37,179,31,9887,73,59] else [23,47,67,59,1453,19,1259,593,137,44699,31,40063,163,9439]) else (if r < 178 then [23,1709,251,29,53,15289,35731,67,839999,181,151] else (if r < 179 then [37,619,17,2251,19,199,277,103,61,67,683] else [53,59,23,181,29,373,31,281,977,37,1187,2617])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [29,73,167,2549,557,271,3929,17,19,173] else [23,953,73,43,4507,89,173,157,401,694091,107]) else (if r < 183 then [19,167,107,2659,677,6547,17,9817,84499,79,679961,1741,274147,47] else (if r < 184 then [59,191,829,31,887,1559,113,73,277,491,19,71,1787,131023,38317] else [23,19,761,1451,181,17,5849,1493,809,1471,2767,139,41,719]))) else (if r < 187 then (if r < 186 then [23,181,17,229,21841] else [43,313,3041,619,283,12289]) else (if r < 188 then [83,41,23,1249,6689,89,17,11047,207463,4969,431,199,719] else (if r < 189 then [17,173,29347,43,103,9643,2969] else [17,23,1429,47])))) else (if r < 195 then (if r < 192 then (if r < 191 then [23,31,17,61,2953,37,227,4129,601,20849,5483,167] else [19,73,541,563,17,31,53,25153,1277]) else (if r < 193 then [17,31,19,37,139,6211,2351,353,379] else (if r < 194 then [43,397,197,11731,3797,19,173] else [19,67,73,1051,109,42017,193741,47]))) else (if r < 197 then (if r < 196 then [139,53,1039,1447,17,173,599,37] else [23,233,109,19,31,2837,1321,1201]) else (if r < 198 then [173,83,1777,79,43,761,419,3527,101,19,37,1153,303307] else (if r < 199 then [61,23,3109,37,31,467] else [17,769,59,557,37,47,211,1571,41])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [41,43,769,6563,31,23201,7741,4801,2971] else [31,197,29,19,17,79,113,491,853,89527,23]) else (if r < 203 then [17,43,2063,29,577,107,71,593] else (if r < 204 then [17,173,23,107,2971,29,31,37,20107,433,151,19,175211,67,83] else [17,43,61,19,191,181]))) else (if r < 207 then (if r < 206 then [71,19,37,14639,419,1151,16073,3079,33479,17,839,563,41,661] else [29,31,1433,1039,73,43,101,131,211,37,241,23,97]) else (if r < 208 then [19,113,37,239,12721,307,71,53,31] else (if r < 209 then [23,19,67,401,2273,131,17,47,57947,37,43,193,223,107] else [29,107,3911,19,241,17,2269,491,23,29851,499,193,53,103,71,2617067])))) else (if r < 215 then (if r < 212 then (if r < 211 then [103,13687,101,1361,29,2157709] else [739,797,4219,157,18049,3623,1109,577,137,23,71,3779]) else (if r < 213 then [37,263,17,61,419,433,23,1429,19,11519,357667,259627] else (if r < 214 then [23,173,2939,19,37,7741,29,761,47,193,199,61,17,294103] else [103,19,1933,4297,1607,23,17551,37,149,47,73,75709,277,17]))) else (if r < 217 then (if r < 216 then [23,257,37,17,241,47,281,337,41,79,1723] else [29,19,23,73,4993,547,5861,7043,53,419,283,401,569,236507,31,89,107]) else (if r < 218 then [103,17,743,89,19,29,10993,41,67,23,37,26141,407179] else (if r < 219 then [67,79,41,23,17,53,47,109,709] else [23,19,31,67,17,47,163,107,43,673,112997,1553,241861])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [113,17,5197,10867,29,359,103,4271,439] else [977,34883,103553]) else (if r < 223 then [19,47,31,17,1607,2971,137,53,89,29,59,5653,283,41] else (if r < 224 then [31,59,17,293,199,9007,73,109,43,479,2633,1583,19,35617,5939] else [97,2287,29,4451,701,1097,197,2339,503,53,107227]))) else (if r < 227 then (if r < 226 then [113,151,997,101,701,269,19,6359] else [23,17,19,83,1499,1601,73,359,31,4583,2297]) else (if r < 228 then [71,23,167,109,3389,29,13441,43,8089,988591,1951,47] else (if r < 229 then [23,547,233,53,47,7873,7901,97,167,353,13159] else [29,53,863,239,353,4591,5197,619,31,43,3457,37])))) else (if r < 235 then (if r < 232 then (if r < 231 then [19,71,317,23,4201,311,14177,47,17,3821,1613,37,2053] else [17,701,277,47,61,73,5749,859,101,563,10289,3793,100279,1721]) else (if r < 233 then [109,31,61,47,41,1123,43,127,338777] else (if r < 234 then [19,43,41,1153,31,4523,61,5821,9439,157,37,1201,829,709,397,67,59119,89,457] else [43,19,353,71,41,359,17,461,79,383,157,1487]))) else (if r < 237 then (if r < 236 then [97,103,23,84347,193,331] else [8191,21401,4789,349,10429,43,179]) else (if r < 238 then [17,67,97,4903,163,131,3463,71,83299,77509] else (if r < 239 then [277,823,9887,62143,105761,19,73523] else [17,43,29,23,73,19,71,47,1693,37657,61357,107,37,103])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [17,89,73,23,109,22907,16619,431,37,227,61] else [29,17,73,809,31,163,2237,89,23269,19,210437,41,67,184993]) else (if r < 243 then [23,17,109,131,313,1637,103,157,227,797,19] else (if r < 244 then [89,1619,83,31] else [53,691,1483,29,37223,73,271,19,79]))) else (if r < 247 then (if r < 246 then [103,2297,109,491,37,73,89,18719] else [71,17,89,5827,149,491,163,103,37517,31,131,47,179,5003,41]) else (if r < 248 then [23,31,1361,1867,3359,394039] else (if r < 249 then [41,271,101,139,89,6793,503,48121,2731,1392851,72229,31] else [137,47,4507,977,269,7703,31])))) else (if r < 255 then (if r < 252 then (if r < 251 then [199,1699,109,18289,3491] else [17,1777,8521,6473,1823,137,4201,79,13267,19]) else (if r < 253 then [19,17,83,23,29,53,2617,157,61] else (if r < 254 then [29,967,67,3677,619,23,239] else [53,113,887,1459,29,67,61,47]))) else (if r < 257 then (if r < 256 then [37,733,409,31,2803,30307,151] else [41,19,12889,17,5119,51913]) else (if r < 258 then [71,19,23,881,383,271,79,41,479,47,163,9433,193,127,107,17,67,233,181] else (if r < 259 then [47,29,83,19,41,23,593,173,3041,54493,17] else [29,223,73,193,20399,42331,2029,17,787,53,37])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [151,23,29,13553,59] else [173,83,47,29,887,1039,67,74887,223,1399,17,109]) else (if r < 263 then [17,359,61,59,8893,74713,73,29,49603,16561,149] else (if r < 264 then [17,719,19,7039,2087,21019,43,2801,2843,41,29] else [719,67,3253,3469,13469,17,23957,19]))) else (if r < 267 then (if r < 266 then [43,179,17,41,59,6269,701,29,19,107,109,3251,227,47,103] else [23,89,2521,353]) else (if r < 268 then [31,139,19,167,311,59,743,71,151,257,439] else (if r < 269 then [73,17,1499,37,103,131,3359,41,31,1367,9377,61,12143,19,47] else [47,73,461,859,159161,6247,41,37,137])))) else (if r < 275 then (if r < 272 then (if r < 271 then [53,47,2371,211,557,16189,137] else [43,19,373,587,23,953,25111,73,367,37]) else (if r < 273 then [29,1381,6203,137,71,421621] else (if r < 274 then [23,4073,73,29,47,31,43,521] else [37,17,29,31,52489,69779,2269,19,821]))) else (if r < 277 then (if r < 276 then [73,1889,19,47,37,293,191,67,61,23,953,31,29] else [37,181,79,41,1627,109,7577,12959,17,631]) else (if r < 278 then [101,157,43,5039,2179,31643,29,211,14759,41] else (if r < 279 then [19,37,59,151,467,167,293,29,79,2381,2251] else [17,79,37,131,379,71,4133,449,19,149,1543,23])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [23,137,2039,647,181,24169,73,62591] else [17,43,127,3499,131,61,71,2371,19,83,113,107,118147,67,31]) else (if r < 283 then [37,53,157,389,2777,7211,139,23,47,271,359,1571] else (if r < 284 then [577,31,19,157,83,647] else [19,29,17,199,1223,31,4243,643,307,2311,149,37]))) else (if r < 287 then (if r < 286 then [71,19,97,233,37,53,163,1831,17,151] else [269,19,499,1553,4603,541,23,26083,390821,16061]) else (if r < 288 then [23,19,43,17,73,47,239,31,103,397,8461,151] else (if r < 289 then [53,2617,449,401,673,1321,257,6091,19,127703,163] else [79,277,89,43,157,149,23,4787,131])))) else (if r < 295 then (if r < 292 then (if r < 291 then [41,109,181,71,11959,337,4157,73063,113,23,59,191,17,37,503,211] else [17,29,89,2903,13789,359,19,167]) else (if r < 293 then [67,17,2531,47,23,397,19,181,37] else (if r < 294 then [19,23,1433,11287,43,67,2347,215899,853] else [19,47,4451,1223,41,31,401,149,17]))) else (if r < 297 then (if r < 296 then [271,379,43,29,17,97,53,47,41,71] else [277,23,337,349,113,47,179,2371,33863,486443]) else (if r < 298 then [17,389,163,31,53,127,173,29] else (if r < 299 then [19,113,367,43,23,347,71,131] else [23,17,1307,1033,17551,19,313,572879,2861])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [53,41,2797,163,29,21407,47,67,127,1277] else [167,103,47,839,43,29,4547]) else (if r < 303 then [37,23,2423,43,2297,17,149,29,13691] else (if r < 304 then [17,19] else [17,41,29,389,7069,263,53,61,239,10667,31,19,59,167]))) else (if r < 307 then (if r < 306 then [19,31,199,1151,43,103,50647,59,977,37] else [109,59,41,19,1777,2551,9311,23,17,1847,5779]) else (if r < 308 then [607,19,157,53,4817,1777,83,79,23,463,6637,61,17] else (if r < 309 then [23,19,227,6571,53,163,79] else [23,269,61,29,149,17])))) else (if r < 315 then (if r < 312 then (if r < 311 then [73,23,47,383,5867,313,61,514639,31,83] else [19,29,17,41,101,31,269,2791,67,3191,103]) else (if r < 313 then [41,67,149,73,401,19,17,113,4253,23,1303,97,26993,1153,59,197,101,5323,373] else (if r < 314 then [19,29,127,2707,79,17,31,43,23,151] else [31,19,89,773,839,59,83,53,17]))) else (if r < 317 then (if r < 316 then [19,23,181,59,71,389,37,27191,17,139,373,25793] else [113,311,53,59,31,239,27917,67,109,137,1447,2161,29,43,23,97,17,79,83]) else (if r < 318 then [19,71,191,23,29,181,43,31,183497] else (if r < 319 then [17,41,23,193,101,67,173,677,20879,172001,37,28559,421] else [31,23,419,61,33617,71,45263,1249,29,330427,101,59])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [43,31,41,19,53,4133,47,83,5171,29] else [331,89,15217,23]) else (if r < 323 then [37,83,23,409,241] else (if r < 324 then [19,4999,43711,103,89,79] else [19,53,577,3257,167,307,829,23,127]))) else (if r < 327 then (if r < 326 then [19,29,197,97,887,23,41] else [43,919,23,74857,479]) else (if r < 328 then [17,443,109,53,10253,59,37,2953,1039,29,161221,139,19] else (if r < 329 then [227,127,53,271,431,197,79,19] else [23,113,6761,6199,167,29,19,43,17,157,242989,101])))) else (if r < 335 then (if r < 332 then (if r < 331 then [19,17,23,37,29,1597,1429,431,61,59,98443,20897,7057] else [103,19,59,17,191,43,23,983]) else (if r < 333 then [37,31,41,8689,131,191] else (if r < 334 then [149,53,433,709,2897,4831,59,23,29,179] else [2663,67,2551,743,239,71,19,367]))) else (if r < 337 then (if r < 336 then [41,619,83,5167,67,20431,6829,23,17477,5179,367,43,1171,1613,80447] else [37,787,919,59,997,33601,1747,1259,631,31]) else (if r < 338 then [43,44279,23] else (if r < 339 then [47,3923,37,739,53,409,17,19] else [227,1091,61,61417,19,449,67])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [37,23,101,15391,53,12391,17,8017,137,1601,16661,6217,151,317] else [71,2521,17,97,3557,347,41491,661]) else (if r < 343 then [29,47,79,23] else (if r < 344 then [29,19,1693,67,23,599,12211,149,47,3469,3931] else [29,19,31,131,157,191,4643,9007,211,227,41,499507,71]))) else (if r < 347 then (if r < 346 then [19,103] else [37,19,23,3803,107,1523,67,127,137,321449,2447]) else (if r < 348 then [19,1097,839,1123,191,79,20479,41,929,47,129229] else (if r < 349 then [113,17,59,653,571,23291,21101,47] else [31,17,59,41023,213589])))) else (if r < 355 then (if r < 352 then (if r < 351 then [61,31,4919,541,353,229,53,19,71,277,37,17] else [71,967,541,3533,23,1801,89,941,31,797,19,620909,53]) else (if r < 353 then [43,29,709,31,41,19,67,9241,191,211,79,1979,43649,17] else (if r < 354 then [31,59,19,17,37,367,1459,1979,83,97,5651,23,61,107,43,422339] else [19,23,17,127,751,61,349,4241,523,37,293,1597,22787,11897,647,167,317]))) else (if r < 357 then (if r < 356 then [41,2411,15377,127,6329,31,647,97,113,197] else [43,2357,23,89,20333]) else (if r < 358 then [19,17,37,59,103,191,409,4079,653,3449,231431,15641,197,173] else (if r < 359 then [19,61,929,419,41,47,29,379] else [19,23,67,743,53,17,29,1759])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [23,373,17,26711,64853,59,463,107] else [83,331,17,67,2447,41,3347,239,29,107]) else (if r < 363 then [19,277,67,113,71,311,673,7607,313,491,181,53,1571,137,29] else (if r < 364 then [37,4861,2423,17,1693,13729,59,29,307,113,43,1013] else [23,179,19,47,79,8273,661]))) else (if r < 367 then (if r < 366 then [19,109,89,23,67,257,5059,3187,1019] else [19,2113,313,17,27647,31,29,37,4507,239,45823]) else (if r < 368 then [17,41,37,5749,43,10459,103,127,191,53,6091,139] else (if r < 369 then [23,271,73,3083,3907,29,21587,9349,97,17] else [29,43,23,1657,397,1249,47,58733,1451])))) else (if r < 375 then (if r < 372 then (if r < 371 then [17,23,137,2731,1321,53,11933,3389,367,157483] else [43,887,47,653,1381,4003,617,223,41,743]) else (if r < 373 then [107,53,41,683,61,22147,19] else (if r < 374 then [20231,71,587,23,883,101,61,19,419,6947] else [313,19,211,71,2351,6133,1697,23]))) else (if r < 377 then (if r < 376 then [31,17,211,59,8807,563,47,149,1289,53,4236803] else [23,281,2971,467,1123,61,17,29,2557,47]) else (if r < 378 then [17,727,24907,59,331,47,167,19] else (if r < 379 then [17,19,23,73,31,569,37,133073,1571,137] else [157,23,5059,8513,17,83,29,12457,3469,5023])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [389,23,83,41,67,181,29,3709,2099,37,31,89,1481,51991,541,8147,17] else [17,293,1021,15299,19]) else (if r < 383 then [17,43,1009,19,431,239,22441,211,373,2339] else (if r < 384 then [19,31,23,113,337,41,317,59,38039,29,17,149,1129663] else [23,19,8573,182803,101,401,29]))) else (if r < 387 then (if r < 386 then [61,3121,257,47,19,163,17209] else [31,53,61,23,2053,1129,97,67,139,761,24407,29,2797,379,461,709]) else (if r < 388 then [17,43,23,503,19,103,31,887,163,61,89,1399,233,491] else (if r < 389 then [101,1009,47,179,131,23,617,19,151] else [17,1721,1601,27457,29,113,991,2837])))) else (if r < 395 then (if r < 392 then (if r < 391 then [223,239,23,4861,569,157,6781] else [17,19,31,151,37,43,191,113,41,1381,761,107,463]) else (if r < 393 then [23,29,131,43,37,281,3371,120349,2729] else (if r < 394 then [17,97,58271,109,101,11593,73,1907377] else [31,29,53,41,8377,19,13751,61,379,23,1425607,17,59]))) else (if r < 397 then (if r < 396 then [31,137,19,223,5153,2347,17,771227] else [19,31,59,1697,197,23,881,283]) else (if r < 398 then [17,23,19,1601,71,83,769,113,47,53,157] else (if r < 399 then [23,151,43,31,29,12437,613,389,17,111439,853,59093] else [43,257,3319,167,51539,163,521,251])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [17,23,2819,131,73,317,561083,31,37537] else [137,19,17,29,313,499,101,41,31,67,23,139]) else (if r < 403 then [601,317,1231,59,43,1307,47,107,2833,53,4451,21991,229,17] else (if r < 404 then [19,41,23,37,43,1321] else [17,103,23,1423,139,2713,31,43,61,8369,37,89]))) else (if r < 407 then (if r < 406 then [397,97,631,269,17,1201,19,83,613,47] else [89,173,53,41,37,43,359,42643,139]) else (if r < 408 then [19,59,47,137,97,41,17,163,43,33773,9829,3326593] else (if r < 409 then [17,311,29,101,19,149,21383,383,2879,349,109,65099] else [29,73,47,829,337,983,17,59167,31013,109])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,29,19,787,71,149,461,31,1109,167,37,47] else [23,953,709,691,139,47,7937,19,127,59,251,41,1303,523]) else (if r < 413 then [23,19,107,97,271,47,17041,15919,61,1471,37,109] else (if r < 414 then [127,17,35393,53,31,29,37] else [103,31,29,67,463,163,47,2719,17,137,11213,101,271]))) else (if r < 417 then (if r < 416 then [17,229,1871,103,22091,193] else [19,23,823,16481,61,101,173,29,1657,307,569,677,4139]) else (if r < 418 then [269,449,19,53,2797,863,31,397,5639,180751,107] else (if r < 419 then [19,37,359,4451,29,17,569,1987,35923,257,947] else [17,29,31,19937,89,173,127,41,1713797,67])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [73,127,271,20681,29,487,223] else [23,41,547,101,137,709,41443,83,6659]) else (if r < 423 then [17,43,409,379,29,7213,37,1129,6373,38287,18133] else (if r < 424 then [31,47,43,29,89] else [89,101,419,151,61,6143,17,71]))) else (if r < 427 then (if r < 426 then [23,53,1019,59,593,137,397,953,677,521,37,17,79559,43,263,1543] else [17,23,29,31,3049,223,421,53,4817,109,587,34589,35081,19,397,1861,12539]) else (if r < 428 then [19,47,3299,23,1657,53,109,577,953,36713,103,113,59] else (if r < 429 then [47,337,673,41,17,29,10369,599,43,397] else [43,29,31,127,571,19,991,191,23,67,17,223,41,59159])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,17,31,41,1213,2027,23,331,103,184553,53] else [19,17,29,37,163,11587,58153,43,4861,192121,8933,3209]) else (if r < 433 then [17,193,28729,83,1013] else (if r < 434 then [41,3593,3709,53,19,89,29,43,804409] else [71,839,571,179,487,167,67,19]))) else (if r < 437 then (if r < 436 then [23,97,53,71,251,83,3259] else [113,41,457,73,821,157,83,37,36847,47,59]) else (if r < 438 then [19,31,193,17,1619,29,19597,23] else (if r < 439 then [53,23,17,503,31,19,171271,8779] else [17,47,19,12799,1867,27823,20101])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,23,47,37,89,14503] else [17,29,557,113,587,53,23,2593,23039]) else (if r < 443 then [23,17,29,3037,37,71] else (if r < 444 then [313,2423,17,23,156041,71,79,53] else [47,1321,23,17387,421,17,29,41,379]))) else (if r < 447 then (if r < 446 then [23,17,29,211,367] else [149,41,3539,17,79,439,3137,3833,168943,3571]) else (if r < 448 then [19,29,71,53,199,23,37,2293] else (if r < 449 then [23,17,6661,139,1721,47] else [107,179,151,19,5651,2089,691,16529,47,233,338993,59,739,83])))) else (if r < 455 then (if r < 452 then (if r < 451 then [23,571,89,103,2113,79,31,37,27737,59,67] else [167,439,67,19,17,173,88513,127]) else (if r < 453 then [463,1499,31,37,367,59,331,17,479,587] else (if r < 454 then [29,23,7211,19,17,59,5003,1997,479,2389,736639] else [29,113,23,167,53,79,17]))) else (if r < 457 then (if r < 456 then [17,967,19,73,113,23,13729,17093,223,18583,1823,103] else [487,127,491,1609,21269,17,883,173,65699,23,26627,137,6142573]) else (if r < 458 then [71,131,149,1543,23,17,281,233] else (if r < 459 then [31,47,37,19,167,10651,109537,29,145177] else [23,19,53,37,1621,1193,971,11813,73,71,14767,4751,107,313,571,967,47,1967107,1762793,89])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [37,467,907,23,5939,14923,73,59,31,29,19,3253,137,4363,67] else [17,37,23,853,877,137,1481,239,19,821,251,37951,29,41]) else (if r < 463 then [41,17,31,131,2693,28711,2677,149,1789,2003,47819,185123,257,11353,2351] else (if r < 464 then [83,37,2903,743,101,29,43,601,53,233341,41] else [67,23,17,31,157]))) else (if r < 467 then (if r < 466 then [19,31,5689,34061,8039,61,12487,251,2531,89,103] else [23,317,347,41,31,45181,389,17,101,787,29,19]) else (if r < 468 then [19,103,1447,733,101,61,1319,23,3217,37579,821,43,29,151,73,27397] else (if r < 469 then [283,937,137,181,79,389,17,3299,311,613] else [29,59,1069,17,2693,2113,41,23,367,239,37,31,191089,19])))) else (if r < 475 then (if r < 472 then (if r < 471 then [17,97,31,19,151,59,23,9319,37,1213,89,431,29] else [23,31,199,251,1103,53,89,26119,3911,47,3559,6793,461]) else (if r < 473 then [17,23,167,1531,61,31,239,389,19,35771] else (if r < 474 then [331,15643,23,31,29,107,19319] else [29,41,1409,97,23,15319,19,71,701,61,83]))) else (if r < 477 then (if r < 476 then [31,113,23,12979,269,373,17,157] else [31,23,103,29,1579,6131,3109,257,659,157,17,193,389]) else (if r < 478 then [17,23,881,977,11471,41,2267,79,4177,829,18379] else (if r < 479 then [307,17,113,599,61,3313,227,379,23,215393,1013,9161] else [67,17,29,433,107,41,173,34919,353,60521,14969,179])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [31,19,613,227,2281,229,59,190759,212909,37] else [31,23,17,587,1549,263,331,3259,37,1013,311027,59]) else (if r < 483 then [47,19,59,2953,8317,68311] else (if r < 484 then [19,23,29,41,71,17,421,463,10939,103] else [61,73,1381,19,23,29,151]))) else (if r < 487 then (if r < 486 then [23,73,127,227,257] else [17,43,13513,31,139,223,101,251,71,163,449,97]) else (if r < 488 then [53,43,23,31,397,12919,10957,97,5881,5851,223,1879] else (if r < 489 then [29,139,179,353,5791,23,59,787,43,167,61] else [19,17,103,23,149,503,163])))) else (if r < 495 then (if r < 492 then (if r < 491 then [17,67,761,43,2153,227,37,241,3739,29] else [17,3931,283,10499,4253,347,97,29,16903]) else (if r < 493 then [19,17,191,11731,229,1051,79,311,53,151,316321,1381] else (if r < 494 then [17,23,769,1123,23039,12611,127] else [29,1171,19,43,503]))) else (if r < 497 then (if r < 496 then [43,5821,7237,17,23,41,61] else [17,23,41,1487,53,139,5107]) else (if r < 498 then [17,109,89,229,19,53,36947,31,2393] else (if r < 499 then [17,71,2113,31,647,89,97,53197,23,24097,37397,11699,61,23743,1607] else [41,43,401,19,659,191,59,113,61])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [37,67,17,29,19,79,1063,31,103,10111,73,1193,31657,43] else [29,59,461,1087,641,19,17,67,1187]) else (if r < 503 then [17,31,2647,83,73,53,179897] else [149,41,197,17,2137,89,23,3733])) else (if r < 506 then (if r < 505 then [881,23,37,3229,277,16693,59,941,17,53,2131,7951] else [37,17,19,941,719,23,7417,41,1087,43,131,947]) else (if r < 507 then [43,41,19,349,449,16061,347,166457,97] else (if r < 508 then [23,1871,37,53,190031,326581,137] else []))))
private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else 
  let r := q%509
  tryFactors q (if r < 260 then (if r < 120 then (if r < 60 then (if r < 20 then divisors0 r else (if r < 40 then divisors1 r else divisors2 r)) else (if r < 80 then divisors3 r else (if r < 100 then divisors4 r else divisors5 r))) else (if r < 180 then (if r < 140 then divisors6 r else (if r < 160 then divisors7 r else divisors8 r)) else (if r < 220 then (if r < 200 then divisors9 r else divisors10 r) else (if r < 240 then divisors11 r else divisors12 r)))) else (if r < 380 then (if r < 320 then (if r < 280 then divisors13 r else (if r < 300 then divisors14 r else divisors15 r)) else (if r < 340 then divisors16 r else (if r < 360 then divisors17 r else divisors18 r))) else (if r < 440 then (if r < 400 then divisors19 r else (if r < 420 then divisors20 r else divisors21 r)) else (if r < 480 then (if r < 460 then divisors22 r else divisors23 r) else (if r < 500 then divisors24 r else divisors25 r)))))

/-- Reconstruct a search boundary from its increasing prime prefix. -/
private def follow : State → List ℕ → State
  | s,[] => s
  | s,p::ps => follow (advance s (p,cost p)) ps

/-- Expand small rational upper approximations. Zero denotes the common
fallback price. All expanded prices are checked independently by offerOK. -/
private def quoteOffer (s : State) (k h cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Offer :=
  let fallback := (2*unit+h-1)/h
  let denom := h*scale
  let expand := fun a => if a=0 then fallback else (a*unit+denom-1)/denom
  ⟨k,h,if cutoff=0 then h else cutoff,expand three,
    s.free.map fun p => (p,expand ((overrides.lookup p).getD 0))⟩


private def proofsFor : List State → Prop
  | [] => True
  | s::ss => impossible s ∧ proofsFor ss

private theorem fromFront (front : List State) (proved : proofsFor front) (t : State) (mem : t∈front) : impossible t := by
  induction front with
  | nil => simp at mem
  | cons s rest ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst t; exact @proved.1
    · exact @ih proved.2 h

private theorem replay (front : List State) (proved : proofsFor front) (pick : State → Option Offer) (s : State)
    (done : smartWalk witness pick (fun t => front.contains t) 32 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 32 s done C ha Q fit

private def state0 : State := follow initial [113,8191,28927,101503,131071,524287]
private def state1 : State := follow initial [113,8191,28927,131071,183487,366973,524287,1048447,2096893,4194271]
private def state2 : State := follow initial [113,8191,28927,131071,183487,366973]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3844 then some (quoteOffer s 14810623 104854903 0 2 0 [(127,6),(131071,8),(366973,9),(524287,25)]) else 
  if tag=15 then some (quoteOffer s 7405303 674465113 0 2 0 [(13,48),(127,27),(8191,27),(366973,58),(524287,161),(4194271,81)]) else 
  if tag=1082 then some (quoteOffer s 14810623 261046897 0 2 0 [(13,10),(127,10),(131071,22),(366973,23),(524287,63)]) else none
private def state3 : State := follow initial [113,8191,28927,131071,262111,499711,524221,524287,925663,1048573,7405303]
private def state4 : State := follow initial [113,8191,28927,131071,262111,499711]
private def pick4 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=556 then some (quoteOffer s 24067237 209341419 0 2 0 [(13,8),(47,5),(127,9),(131071,17),(499711,14)]) else 
  if tag=3803 then some (quoteOffer s 24067237 240762143 0 2 0 [(47,6),(127,10),(131071,20),(499711,16)]) else none
private def state5 : State := follow initial [113,8191,28927,131071,262111,524221,524287,625663,925663,1048573,4194271,7405303,7995391,15990781,33554167]
private def state6 : State := follow initial [113,8191,28927,131071,262111,524221,524287]
private def pick6 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2977 then some (quoteOffer s 4194271 89524665 0 2 0 [(13,14),(61,45),(127,5),(131071,13),(925663,49)]) else 
  if tag=1573 then some (quoteOffer s 7405303 61051155 0 2 0 [(13,6),(61,31),(127,5),(925663,6),(4194271,8)]) else none
private def state7 : State := follow initial [113,8191,28927,131071]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2554 then some (quoteOffer s 524287 3036375 0 2 0 [(13,6),(47,16),(61,6),(127,6),(8191,12),(28927,14)]) else 
  if tag=3099 then some (quoteOffer s 524287 7305849 0 2 0 [(13,9),(47,39),(127,8),(8191,28),(28927,32),(131071,7)]) else 
  if tag=4048 then some (quoteOffer s 805687 4020537 0 4 0 [(13,9),(47,9),(127,9),(8191,31),(28927,35),(524287,31)]) else 
  if tag=4040 then some (quoteOffer s 925663 5032849 0 2 0 [(13,6),(47,6),(127,6),(8191,20),(131071,5),(524287,20)]) else 
  if tag=912 then some (quoteOffer s 625663 8622101 0 2 0 [(61,5),(8191,33),(28927,38),(131071,9),(524287,33)]) else 
  if tag=3316 then some (quoteOffer s 805687 9248221 0 2 0 [(13,7),(61,5),(8191,38),(28927,40),(131071,9),(524287,36)]) else 
  if tag=2905 then some (quoteOffer s 925663 6015785 0 2 0 [(8191,23),(131071,6),(524287,23)]) else 
  if tag=2652 then some (quoteOffer s 925663 11649093 0 2 0 [(13,13),(47,13),(127,13),(8191,45),(131071,12),(524287,45),(925663,7)]) else 
  if tag=1458 then some (quoteOffer s 805687 8637973 0 4 0 [(8191,66),(28927,75),(131071,17),(524287,66)]) else none
private def state8 : State := follow initial [113,8191,28927]
private def pick8 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1621 then some (quoteOffer s 499711 1642243 524286 2 0 [(47,9),(8191,7),(28927,8)]) else 
  if tag=2303 then some (quoteOffer s 366973 3989833 524286 2 0 [(8191,16),(28927,18)]) else 
  if tag=3973 then some (quoteOffer s 524221 4084121 524286 2 0 [(13,7),(47,22),(61,7),(127,7),(28927,18)]) else 
  if tag=2273 then some (quoteOffer s 499711 3660401 524286 2 0 [(13,5),(47,20),(8191,14),(28927,16)]) else 
  if tag=2759 then some (quoteOffer s 770047 8283193 0 2 0 [(8191,32),(28927,36),(524287,32)]) else 
  if tag=3848 then some (quoteOffer s 524287 3403027 0 2 0 [(8191,13),(28927,15),(524287,13)]) else 
  if tag=2070 then some (quoteOffer s 770047 29869897 0 2 0 [(8191,114),(28927,130),(524287,114)]) else 
  if tag=1807 then some (quoteOffer s 524287 3060705 0 2 0 [(47,16),(28927,14),(524287,12)]) else 
  if tag=1760 then some (quoteOffer s 524287 3036551 0 2 0 [(13,6),(47,16),(61,6),(127,6),(28927,14),(524287,12)]) else 
  if tag=3892 then some (quoteOffer s 524287 7306361 0 2 0 [(13,9),(47,39),(127,8),(28927,32),(524287,28)]) else none
private def state9 : State := follow initial [113,8191,31231]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4039 then some (quoteOffer s 376063 3512505 524286 2 0 [(13,5),(47,19),(113,8),(262111,27)]) else 
  if tag=1003 then some (quoteOffer s 524287 3200227 0 2 0 [(47,17),(113,7),(8191,13),(524287,13)]) else 
  if tag=3775 then some (quoteOffer s 524287 5442059 0 16 0 [(13,36),(8191,170),(131071,42),(524287,167)]) else 
  if tag=3943 then some (quoteOffer s 524287 9212357 0 2 0 [(13,11),(47,49),(127,9),(113,20),(31231,6),(131071,9),(524287,36)]) else 
  if tag=1566 then some (quoteOffer s 770047 5902827 0 2 0 [(13,7),(47,7),(127,7),(113,13),(131071,6),(524287,23)]) else 
  if tag=1663 then some (quoteOffer s 770047 7302199 0 4 0 [(13,9),(113,32),(31231,9),(131071,14),(524287,56)]) else none
private def state10 : State := follow initial [113]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1684 then some (quoteOffer s 131071 2796117 524286 4 0 [(13,11),(61,45),(127,9),(8191,86),(42487,11)]) else 
  if tag=2507 then some (quoteOffer s 524287 3573745 0 2 0 [(47,19),(113,8),(6343,6),(524287,14)]) else none
private def state11 : State := follow initial [151,487,3301]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1259 then some (quoteOffer s 288767 1602379 524286 4 17 [(47,17),(147073,11)]) else 
  if tag=3539 then some (quoteOffer s 524287 6480873 0 2 0 [(131071,7),(144383,45),(147073,23),(524287,25)]) else none
private def state12 : State := follow initial [151,487,4831,8191,262111,524221]
private def state13 : State := follow initial [151,487,4831,8191,262111,524287,100650623]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2539 then some (quoteOffer s 4261412863 64092345241 0 256 0 [(47,2034),(127,823),(487,2164),(4831,2569),(524287,3910),(100650623,5095),(109051903,801)]) else none
private def state14 : State := follow initial [151,487,4831,8191,262111,524287]
private def state15 : State := follow initial [151,487,4831,8191,524287,770047,1048447]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1093 then some (quoteOffer s 3241471 36163425 0 16 134 [(13,69),(4831,76),(524287,69),(770047,117),(2096893,43)]) else none
private def state16 : State := follow initial [151,487,4831,8191,524287,770047]
private def pick16 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3544 then some (quoteOffer s 4620281 52496127 0 2 7 [(127,6),(4831,8),(524287,13),(1620733,17)]) else none
private def state17 : State := follow initial [151,487,4831,8191,524287,810367,1048447]
private def pick17 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2925 then some (quoteOffer s 12581357 130034545 0 2 14 [(47,5),(127,14),(4831,22),(524287,32),(1620733,41)]) else none
private def state18 : State := follow initial [151,487,4831,8191,524287]
private def state19 : State := follow initial [151,487,4831,8191]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1642 then some (quoteOffer s 810367 12537589 0 4 40 [(13,29),(47,48),(127,19),(487,16),(4831,24),(8191,96)]) else 
  if tag=3521 then some (quoteOffer s 810367 8100597 0 2 0 [(13,7),(487,5),(8191,32)]) else none
private def state20 : State := follow initial [151,487,4831,9661,131071]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3544 then some (quoteOffer s 524287 2157325 0 2 11 [(13,6),(47,12),(487,6),(9661,5)]) else 
  if tag=2864 then some (quoteOffer s 524287 3278205 0 2 0 [(13,10),(487,7),(9661,7),(144383,23)]) else 
  if tag=2569 then some (quoteOffer s 524287 2706355 0 2 14 [(13,8),(47,15),(487,6),(9661,6),(524287,11)]) else 
  if tag=2758 then some (quoteOffer s 524287 7458229 0 2 0 [(13,24),(47,39),(487,14),(9661,15),(131071,8),(524287,29)]) else 
  if tag=2678 then some (quoteOffer s 524287 7314065 0 2 38 [(47,38),(9661,8),(131071,7),(524287,28)]) else none
private def state21 : State := follow initial [151,487,4831,9661]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=978 then some (quoteOffer s 202591 1610051 524286 2 0 [(144383,12)]) else none
private def state22 : State := follow initial [151,487,4831,15583,18047]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1151 then some (quoteOffer s 8038783 85814869 0 4 0 [(13,9),(127,18),(4831,18),(18047,38),(4194271,21)]) else none
private def state23 : State := follow initial [151,487,4831,15583,39103]
private def state24 : State := follow initial [151,487,4831]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1356 then some (quoteOffer s 1048573 6371541 0 2 0 [(15583,13),(117307,7),(131071,7),(154591,21)]) else 
  if tag=1811 then some (quoteOffer s 1048573 47189965 0 2 0 [(15583,95),(117307,51),(131071,46),(154591,153)]) else none
private def state25 : State := follow initial [151,487,5843,8191]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1647 then some (quoteOffer s 131071 2120301 524286 2 0 [(13,17),(47,12),(151,17),(5843,23),(8191,33)]) else 
  if tag=2615 then some (quoteOffer s 251263 3095289 524286 2 0 [(47,17),(8191,48)]) else 
  if tag=769 then some (quoteOffer s 524287 5557667 0 16 0 [(8191,170),(131071,43),(524287,170)]) else none
private def state26 : State := follow initial [151,487,6143,8191,24571,131071,786271]
private def state27 : State := follow initial [151,487,6143,8191,24571,131071,1048447]
private def state28 : State := follow initial [151,487,6143,8191,24571,131071]
private def state29 : State := follow initial [151,487,6143,8191,24571,202591,524287]
private def state30 : State := follow initial [151,487,6143,8191,24571,262111,524221,524287]
private def state31 : State := follow initial [151,487,6143,8191,24571,262111,524287]
private def state32 : State := follow initial [151,487,6143,8191,24571,262111]
private def state33 : State := follow initial [151,487,6143,8191,24571,524287]
private def pick33 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2263 then some (quoteOffer s 810367 10900353 0 2 0 [(13,13),(47,15),(127,8),(151,14),(487,8),(8191,42),(524287,42)]) else 
  if tag=1146 then some (quoteOffer s 810367 13243721 0 2 0 [(13,12),(127,5),(151,9),(487,9),(8191,51),(24571,5),(524287,51)]) else 
  if tag=1848 then some (quoteOffer s 1048447 6592617 0 2 0 [(13,7),(47,9),(127,6),(151,8),(487,5),(524287,26)]) else 
  if tag=57 then some (quoteOffer s 1048447 5896603 0 2 0 [(47,7),(151,7),(524287,23),(810367,15)]) else 
  if tag=2088 then some (quoteOffer s 1048573 7822265 0 2 0 [(13,9),(47,11),(127,7),(151,10),(487,6),(1048447,15)]) else 
  if tag=3679 then some (quoteOffer s 1048573 6988357 0 2 0 [(47,8),(151,8),(810367,18),(1048447,14)]) else 
  if tag=96 then some (quoteOffer s 1048573 18558581 0 4 0 [(47,41),(151,41),(524287,9),(810367,92),(1048447,71)]) else 
  if tag=1050 then some (quoteOffer s 1241551 9615531 0 2 0 [(13,8),(47,10),(151,12),(487,7),(1048447,19)]) else 
  if tag=2544 then some (quoteOffer s 1048573 17152029 0 2 0 [(47,19),(127,6),(151,19),(24571,6),(810367,43),(1048447,33)]) else none
private def state34 : State := follow initial [151,487,6143,8191,24571]
private def pick34 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2902 then some (quoteOffer s 770047 7786693 0 4 0 [(13,41),(47,22),(127,13),(151,19),(487,37),(8191,60),(24571,80)]) else 
  if tag=719 then some (quoteOffer s 770047 27176869 0 2 0 [(13,72),(127,9),(151,17),(487,63),(8191,104),(24571,139)]) else none
private def state35 : State := follow initial [151,487,6143,8191,28387,131071,262111,524287]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=585 then some (quoteOffer s 25161727 461541141 0 2 0 [(13,26),(127,12),(6143,26),(28387,14),(4194271,56)]) else none
private def state36 : State := follow initial [151,487,6143,8191,28387,131071,524287,810367,1048447]
private def state37 : State := follow initial [151,487,6143,8191,28387,131071]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1226 then some (quoteOffer s 524287 30474373 0 2 0 [(13,78),(127,22),(487,74),(6143,78),(8191,121),(28387,9),(131071,30)]) else 
  if tag=2956 then some (quoteOffer s 1048447 15442269 0 16 0 [(13,77),(127,81),(487,77),(6143,315),(28387,35),(131071,118),(524287,472)]) else 
  if tag=230 then some (quoteOffer s 1048573 18243629 0 4 0 [(127,25),(6143,93),(28387,11),(131071,35),(524287,9),(810367,91)]) else 
  if tag=2011 then some (quoteOffer s 1048573 18926853 0 4 0 [(13,24),(127,26),(487,24),(6143,97),(28387,11),(131071,37),(524287,10),(1048447,73)]) else 
  if tag=3540 then some (quoteOffer s 1572607 24441465 0 2 0 [(13,16),(127,18),(487,16),(6143,15),(28387,7),(131071,24),(1048447,47)]) else 
  if tag=318 then some (quoteOffer s 1572607 30334725 0 2 0 [(13,19),(127,9),(487,19),(28387,9),(131071,29),(1048447,58)]) else none
private def state38 : State := follow initial [151,487,6143,8191,39103]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=191 then some (quoteOffer s 524287 26882869 0 2 0 [(127,18),(6143,69),(8191,103),(131071,26),(147073,92),(524287,103)]) else none
private def state39 : State := follow initial [151,487,6143,8191,50647,101293]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2359 then some (quoteOffer s 524287 2835087 0 2 0 [(47,15),(6143,8),(8191,11),(101293,14)]) else 
  if tag=3037 then some (quoteOffer s 770047 7413793 0 2 0 [(47,9),(127,5),(151,9),(6143,19),(8191,29),(101293,37),(131071,8),(524287,29)]) else 
  if tag=4002 then some (quoteOffer s 810343 5734305 0 2 0 [(47,7),(151,7),(6143,15),(131071,6),(524287,22)]) else 
  if tag=3050 then some (quoteOffer s 770047 8428069 0 4 0 [(127,11),(6143,43),(8191,65),(101293,84),(131071,17),(524287,65)]) else 
  if tag=3100 then some (quoteOffer s 524287 2835241 0 2 0 [(47,15),(6143,8),(101293,14),(524287,11)]) else 
  if tag=2368 then some (quoteOffer s 810343 13933577 0 4 0 [(47,31),(127,18),(151,31),(6143,71),(131071,27),(524287,107)]) else 
  if tag=1637 then some (quoteOffer s 1048573 20866233 0 2 0 [(47,24),(127,14),(151,23),(6143,54),(131071,20),(524287,5)]) else 
  if tag=1501 then some (quoteOffer s 1048573 19444317 0 2 0 [(47,22),(127,13),(151,22),(6143,50),(131071,19)]) else 
  if tag=3940 then some (quoteOffer s 1572607 27775149 0 2 0 [(47,32),(127,17),(151,30),(6143,19),(131071,27)]) else none
private def state40 : State := follow initial [151,487,6143,15583,24571,28387,56773,131071]
private def state41 : State := follow initial [151,487,6143]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=549 then some (quoteOffer s 131071 3190057 524286 2 0 [(47,17),(6143,9),(8191,49)]) else 
  if tag=2530 then some (quoteOffer s 524287 2810319 0 2 0 [(13,7),(487,7),(6143,8),(8191,11),(524287,11)]) else 
  if tag=1119 then some (quoteOffer s 524287 4064035 0 2 0 [(6143,11),(8191,16),(524287,16)]) else 
  if tag=1156 then some (quoteOffer s 524287 4002309 0 2 0 [(13,10),(487,10),(6143,11),(524287,16)]) else 
  if tag=2175 then some (quoteOffer s 524287 10159109 0 2 0 [(13,26),(127,7),(487,26),(6143,26),(524287,39)]) else none
private def state42 : State := follow initial [151,487,7247,8191,15583,131071,463807,1994623,4194271,33554167]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2515 then some (quoteOffer s 2147483647 9010468861 0 2 0 [(13,6),(127,9),(463807,6),(1994623,9),(98554111,12)]) else 
  if tag=2719 then some (quoteOffer s 2147483647 24426599065 0 2 0 [(13,16),(127,23),(463807,16),(1994623,24),(98554111,31)]) else 
  if tag=1014 then some (quoteOffer s 2147483647 11666481623 0 2 0 [(13,8),(127,11),(463807,8),(1994623,12),(98554111,15)]) else none
private def state43 : State := follow initial [151,487,7247,8191,15583,131071,524287,1048447,16777183,67108351]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2424 then some (quoteOffer s 3154110403 21912740191 0 2 0 [(13,5),(127,21),(7247,5),(15583,5),(1048447,11)]) else 
  if tag=1033 then some (quoteOffer s 2147483647 13654333521 0 2 0 [(13,9),(47,13),(127,13),(1048447,7),(16777183,9)]) else 
  if tag=819 then some (quoteOffer s 2147483647 28747119577 0 16 0 [(47,45),(127,216),(7247,39),(15583,39),(1048447,108)]) else 
  if tag=1559 then some (quoteOffer s 3154110403 78790326641 0 2 0 [(13,8),(47,14),(127,74),(15583,14),(1048447,39)]) else 
  if tag=2691 then some (quoteOffer s 3154110403 64717264809 0 4 0 [(13,31),(47,29),(127,122),(7247,28),(15583,31),(1048447,61),(536866807,17)]) else 
  if tag=1077 then some (quoteOffer s 3154110403 23866736351 0 2 0 [(13,6),(127,23),(7247,6),(15583,6),(1048447,12)]) else none
private def state44 : State := follow initial [151,487,7247,8191,15583,131071,524287,1048573]
private def state45 : State := follow initial [151,487,7247,8191,15583,131071,524287]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1580 then some (quoteOffer s 4194271 75381039 0 2 0 [(13,11),(127,5),(7247,11),(131071,12),(524287,18)]) else 
  if tag=531 then some (quoteOffer s 16777183 136884531 0 2 0 [(13,8),(127,7),(7247,19),(8191,7),(1994623,5),(4194271,17)]) else 
  if tag=3628 then some (quoteOffer s 27046681 343919825 0 2 0 [(13,19),(47,8),(127,6),(7247,47),(8191,7),(1994623,10),(4194271,41)]) else none
private def state46 : State := follow initial [151,487,7247,8191,15583,131071]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2956 then some (quoteOffer s 109051903 959405709 0 2 0 [(13,5),(1994623,16),(4194271,5),(98554111,20)]) else none
private def state47 : State := follow initial [151,487,7247,8191,15583,262111]
private def state48 : State := follow initial [151,487,7247,8191,16381,131071,463807,524287]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=877 then some (quoteOffer s 4194271 67994371 0 2 0 [(16381,9),(524287,17),(810367,11),(4194271,9)]) else none
private def state49 : State := follow initial [151,487,7247,8191,16381,131071,524287]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=477 then some (quoteOffer s 4194271 83097743 0 2 0 [(7247,12),(16381,10),(810367,13),(4194271,10)]) else none
private def state50 : State := follow initial [151,487,7247,8191]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1572 then some (quoteOffer s 524287 3803795 0 4 0 [(13,9),(47,40),(127,9),(8191,30),(15583,16)]) else 
  if tag=1845 then some (quoteOffer s 625663 24938317 0 256 0 [(13,3195),(47,16582),(127,2712),(8191,12179),(15583,6885),(524287,12177)]) else 
  if tag=2967 then some (quoteOffer s 524287 3054135 0 2 0 [(13,8),(47,16),(487,8),(524287,12)]) else 
  if tag=405 then some (quoteOffer s 1048447 5533933 0 2 0 [(13,6),(47,6),(127,6),(15583,12),(524287,22)]) else 
  if tag=3746 then some (quoteOffer s 524287 7475661 0 2 0 [(13,21),(47,39),(127,8),(487,17),(16381,5),(524287,29)]) else 
  if tag=3538 then some (quoteOffer s 625663 4530603 0 16 0 [(8191,139),(15583,73),(524287,139)]) else 
  if tag=3858 then some (quoteOffer s 1048573 7829725 0 256 0 [(13,1019),(47,1192),(127,1019),(15583,2010),(1048447,1912)]) else none
private def state51 : State := follow initial [151,487,8191,15583,16381,28387]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=513 then some (quoteOffer s 195071 1331733 524286 2 9 [(13,7),(15583,7),(16381,6),(56773,12)]) else 
  if tag=2951 then some (quoteOffer s 524287 46752913 0 2 0 [(13,20),(15583,96),(16381,6),(48767,60),(56773,15),(131071,45),(524287,179)]) else none
private def state52 : State := follow initial [151,487,8191]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3707 then some (quoteOffer s 18047 169259 131070 4 15 [(13,20),(47,28),(127,14),(151,21),(487,15)]) else none
private def state53 : State := follow initial [151,487]
private def state54 : State := follow initial [151,563,1663,131071,499711]
private def state55 : State := follow initial [151,563,1663,131071,524287,3405823,4194271,7995391]
private def pick55 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1923 then some (quoteOffer s 36896767 2439961401 2147483646 2 0 [(127,5),(563,67),(7995391,39),(33554167,10)]) else none
private def state56 : State := follow initial [151,563,1663,131071,524287,3405823,4716031]
private def state57 : State := follow initial [151,563,1663,131071,524287,3405823]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2522 then some (quoteOffer s 9224191 74625577 0 2 0 [(61,10),(127,5),(151,5),(563,9),(131071,5),(524287,18)]) else 
  if tag=2262 then some (quoteOffer s 16777183 885289441 0 2 0 [(61,111),(127,28),(151,36),(563,128),(4194271,106)]) else 
  if tag=2859 then some (quoteOffer s 15990781 100745421 0 16 0 [(127,41),(151,47),(563,102),(131071,57),(524287,193)]) else none
private def state58 : State := follow initial [151,563,1663,131071,524287,4194271,4716031]
private def state59 : State := follow initial [151,563,1663,131071,524287,4194271]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=60 then some (quoteOffer s 9224191 66963959 0 2 0 [(61,13),(151,5),(563,8),(1663,9),(524287,16),(4194271,8)]) else 
  if tag=1247 then some (quoteOffer s 12984703 601740745 0 2 0 [(61,76),(151,18),(1663,58),(524287,144),(4194271,72)]) else 
  if tag=71 then some (quoteOffer s 9224191 164254449 0 2 0 [(61,21),(151,9),(563,22),(524287,40),(4194271,20)]) else 
  if tag=3395 then some (quoteOffer s 15990781 87266247 0 2 0 [(151,6),(563,11),(1663,7),(524287,21),(4194271,11)]) else 
  if tag=93 then some (quoteOffer s 9224191 167757053 0 2 0 [(61,30),(127,6),(151,7),(1663,23),(524287,40),(4194271,20)]) else 
  if tag=146 then some (quoteOffer s 15990781 236748581 0 2 0 [(127,5),(151,9),(1663,21),(524287,57),(4194271,29)]) else 
  if tag=839 then some (quoteOffer s 15990781 617152321 0 2 0 [(127,13),(151,35),(563,80),(1663,55),(524287,148),(4194271,74)]) else none
private def state60 : State := follow initial [151,563,1663,131071,524287]
private def pick60 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=26 then some (quoteOffer s 4716031 114799317 0 2 0 [(61,58),(151,5),(1663,16),(131071,7),(524287,28)]) else 
  if tag=2147 then some (quoteOffer s 9224191 56739567 0 256 0 [(563,788),(1663,534),(524287,1732),(4716031,3080)]) else 
  if tag=3550 then some (quoteOffer s 7995391 110607417 0 2 0 [(127,6),(151,7),(563,48),(1663,9),(131071,8),(524287,27),(7995391,28)]) else 
  if tag=1486 then some (quoteOffer s 9224191 421450225 0 2 0 [(127,15),(1663,31),(131071,36),(524287,101),(4716031,179)]) else none
private def state61 : State := follow initial [151,563,2251,8191,31231]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2010 then some (quoteOffer s 524287 6451067 0 2 0 [(13,5),(151,5),(2251,5),(8191,26),(131071,7)]) else 
  if tag=190 then some (quoteOffer s 524287 4370005 0 2 0 [(8191,17),(251263,9),(524287,17)]) else 
  if tag=72 then some (quoteOffer s 2096893 14709427 0 2 0 [(13,12),(151,12),(2251,11),(31231,7),(131071,15)]) else 
  if tag=2738 then some (quoteOffer s 1048573 14708807 0 2 0 [(13,12),(151,12),(2251,11),(31231,7),(131071,15)]) else 
  if tag=1898 then some (quoteOffer s 2096893 35675269 0 2 0 [(13,31),(151,30),(2251,24),(31231,14),(131071,35),(524287,9)]) else none
private def state62 : State := follow initial [151,563,2251,8191,72031,131071]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4030 then some (quoteOffer s 294751 4292101 524286 4 0 [(13,15),(61,69),(127,15),(8191,33),(131071,9)]) else 
  if tag=795 then some (quoteOffer s 294751 3617865 524286 2 0 [(13,6),(61,29),(127,6),(262111,28)]) else 
  if tag=1146 then some (quoteOffer s 524287 4050991 0 2 0 [(8191,16),(251263,9),(524287,16)]) else none
private def state63 : State := follow initial [151,563,2251]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1508 then some (quoteOffer s 144061 2041761 524286 2 0 [(13,15),(61,21),(151,19),(8191,32)]) else 
  if tag=3951 then some (quoteOffer s 131071 957481 524286 2 0 [(13,10),(61,9),(151,8),(2251,7),(8191,15)]) else 
  if tag=3920 then some (quoteOffer s 251263 7867477 524286 2 0 [(13,14),(61,83),(127,13),(151,24),(8191,121)]) else none
private def state64 : State := follow initial [151,563,3301,8191,9007,18013,131071,144103]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=610 then some (quoteOffer s 1610887 28548165 0 2 0 [(61,18),(151,7),(131071,28),(144103,7),(524287,7),(1048447,55)]) else 
  if tag=3994 then some (quoteOffer s 2096893 197895721 0 2 0 [(61,137),(151,32),(3301,15),(131071,189),(144103,43)]) else none
private def state65 : State := follow initial [151,563,3301,8191,9007,18013]
private def state66 : State := follow initial [151,563,3301,8191,9007,26407]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3329 then some (quoteOffer s 131071 1067805 524286 2 0 [(61,10),(151,5),(8191,17)]) else 
  if tag=1850 then some (quoteOffer s 524287 33484849 0 2 0 [(8191,128),(131071,32),(294751,57),(524287,128)]) else 
  if tag=105 then some (quoteOffer s 4747662 170915877 0 2 0 [(151,6),(9007,11),(52813,7),(499711,11),(4194271,21)]) else none
private def state67 : State := follow initial [151,563,3301]
private def state68 : State := follow initial [151,563,4831,6343,8191,9007]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3391 then some (quoteOffer s 1048447 11927265 0 2 0 [(127,11),(9007,11),(154591,39),(524287,46)]) else 
  if tag=3779 then some (quoteOffer s 1048573 11072447 0 16 0 [(127,78),(9007,78),(131071,85),(1048447,169)]) else 
  if tag=1652 then some (quoteOffer s 1048573 14505657 0 2 0 [(127,13),(9007,13),(154591,47),(1048447,28)]) else none
private def state69 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1004743,1048447,2096893,4194271]
private def state70 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1004743,1048447]
private def pick70 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2641 then some (quoteOffer s 4194271 81799193 0 2 0 [(61,41),(127,10),(18013,9),(131071,6),(524287,20),(1004743,41)]) else 
  if tag=4821 then some (quoteOffer s 8037943 139342589 0 2 0 [(127,16),(18013,16),(524287,34),(4194271,17),(7995391,35)]) else 
  if tag=3704 then some (quoteOffer s 8037943 69582133 0 2 0 [(61,9),(127,8),(18013,8),(524287,17),(4194271,9)]) else none
private def state71 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1048447,1048573,1178641,18301207]
private def state72 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1048447,1048573,2096893,4194271]
private def pick72 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2708 then some (quoteOffer s 18301207 387426809 0 2 0 [(13,15),(61,49),(127,13),(9661,5),(18013,7),(4194271,47)]) else 
  if tag=3564 then some (quoteOffer s 109051903 1344418065 0 2 0 [(13,8),(1048573,7),(4194271,6),(7995391,22),(18301207,10)]) else none
private def state73 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1048447]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1644 then some (quoteOffer s 4194271 43393053 0 2 0 [(13,8),(61,22),(127,5),(9661,6),(18013,5),(131071,6)]) else 
  if tag=3595 then some (quoteOffer s 2096893 28600303 0 2 0 [(13,5),(61,15),(131071,28),(524287,7)]) else 
  if tag=3772 then some (quoteOffer s 7995391 179811261 0 2 0 [(13,32),(61,23),(127,22),(9661,22),(18013,18),(131071,22)]) else 
  if tag=2656 then some (quoteOffer s 4194271 58532047 0 256 0 [(13,933),(61,3749),(127,819),(9661,933),(18013,819),(4194271,894)]) else none
private def state74 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1995 then some (quoteOffer s 4194271 39068667 0 2 0 [(13,7),(61,20),(127,5),(9661,5),(18013,5),(131071,6)]) else 
  if tag=1072 then some (quoteOffer s 4194271 52705991 0 2 0 [(13,7),(61,27),(127,6),(9661,7),(18013,6),(4194271,7)]) else 
  if tag=2770 then some (quoteOffer s 4194271 40894273 0 2 0 [(61,21),(127,5),(18013,5),(1004743,21)]) else 
  if tag=252 then some (quoteOffer s 4194271 67831157 0 2 0 [(13,9),(127,8),(9661,9),(18013,8),(499711,5),(524287,17),(4194271,9)]) else 
  if tag=447 then some (quoteOffer s 4194271 466240045 0 2 0 [(61,234),(127,57),(18013,46),(4194271,56)]) else none
private def state75 : State := follow initial [151,563,4831,8191,9007,9661,18013,144103,499711,524287,1048447,2096893]
private def pick75 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2600 then some (quoteOffer s 18445183 823799481 0 2 0 [(13,38),(127,9),(9661,9),(144103,18),(499711,52)]) else none
private def state76 : State := follow initial [151,563,4831,8191,9007,9661,18013,144103,524287]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3799 then some (quoteOffer s 2096893 29269853 0 2 0 [(61,15),(144103,7),(524287,7),(1004743,15)]) else none
private def state77 : State := follow initial [151,563,4831,8191,9007,9661,18013]
private def pick77 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3603 then some (quoteOffer s 524287 3442131 0 2 0 [(13,7),(61,7),(127,5),(8191,14),(9661,8),(524287,14)]) else 
  if tag=1242 then some (quoteOffer s 524287 4256575 0 2 0 [(13,9),(8191,17),(9661,9),(524287,17)]) else none
private def state78 : State := follow initial [151,563,4831,8191,9007,9661]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3455 then some (quoteOffer s 7995391 60050671 0 2 0 [(16381,8),(234181,9),(524287,15),(7995391,16)]) else none
private def state79 : State := follow initial [151,563,4831,8191,9007,16381,18013]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4036 then some (quoteOffer s 4194271 226857953 0 2 0 [(13,10),(127,7),(16381,28),(144103,50),(4194271,28)]) else none
private def state80 : State := follow initial [151,563,4831]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2872 then some (quoteOffer s 144103 1741173 524286 2 0 [(13,9),(4831,46),(8191,27),(15493,9)]) else none
private def state81 : State := follow initial [151,751,1523,4831,6007]
private def state82 : State := follow initial [151,751,1523,4831,6091,91621,131071,154591]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=673 then some (quoteOffer s 4194271 44062363 0 4 0 [(13,20),(6091,29),(91621,18),(154591,11),(524287,22),(4194271,11)]) else none
private def state83 : State := follow initial [151,751,1523,4831,6091,101503]
private def state84 : State := follow initial [151,751,1523,4831,6091]
private def state85 : State := follow initial [151,751,1523,4831,8191,16381,154591,524287]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=21031 then some (quoteOffer s 7995391 65514065 0 16 0 [(13,66),(61,66),(1523,85),(16381,63),(154591,66),(524287,125)]) else 
  if tag=27430 then some (quoteOffer s 16077463 84441015 0 16 0 [(1523,109),(16381,81),(524287,162)]) else 
  if tag=14781 then some (quoteOffer s 16777183 93033663 0 2 0 [(61,12),(1523,15),(16381,12),(6152191,8)]) else 
  if tag=17661 then some (quoteOffer s 15990781 508919821 0 2 0 [(13,71),(1523,82),(16381,61),(154591,56),(524287,122),(7995391,8)]) else 
  if tag=31776 then some (quoteOffer s 16777183 274930145 0 2 0 [(13,11),(1523,45),(16381,33),(6152191,23),(7995391,5)]) else 
  if tag=23537 then some (quoteOffer s 16777183 98534949 0 256 0 [(61,1578),(1523,2022),(16381,1504),(6152191,1026)]) else 
  if tag=24920 then some (quoteOffer s 16777183 219946741 0 2 0 [(13,9),(61,28),(1523,36),(16381,27),(6152191,18)]) else 
  if tag=20307 then some (quoteOffer s 16077463 198954193 0 2 0 [(13,8),(1523,32),(16381,24),(524287,48)]) else 
  if tag=19987 then some (quoteOffer s 24952831 180588095 0 2 0 [(13,7),(16381,22),(6152191,15)]) else 
  if tag=31226 then some (quoteOffer s 24952831 177971165 0 2 0 [(13,7),(16381,22),(6152191,15)]) else 
  if tag=28932 then some (quoteOffer s 16777183 724109881 0 2 0 [(61,91),(1523,117),(16381,87),(6152191,59)]) else 
  if tag=30881 then some (quoteOffer s 24952831 1545684193 0 2 0 [(13,57),(1523,31),(16381,185),(6152191,126)]) else 
  if tag=4627 then some (quoteOffer s 24952831 452053777 0 2 0 [(13,17),(16381,54),(6152191,37)]) else 
  if tag=22449 then some (quoteOffer s 24952831 443884505 0 2 0 [(13,17),(16381,53),(6152191,37),(7995391,7)]) else none
private def state86 : State := follow initial [151,751,1523,4831,8191]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1075 then some (quoteOffer s 4194271 27775907 0 2 0 [(13,7),(61,14),(751,19),(1523,5),(4831,8),(131071,5)]) else 
  if tag=2193 then some (quoteOffer s 16077463 109158193 0 4 0 [(13,9),(1523,35),(16381,27),(499711,14),(6152191,18)]) else 
  if tag=782 then some (quoteOffer s 16077463 727418581 0 2 0 [(1523,117),(16381,87),(499711,46),(6152191,60)]) else none
private def state87 : State := follow initial [151,751,1523,6091,8191,16381,31231,131071,194911]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3201 then some (quoteOffer s 6152191 644126797 0 2 0 [(16381,77),(194911,104),(524287,154),(4194271,77)]) else 
  if tag=866 then some (quoteOffer s 24948607 1250043109 0 2 0 [(16381,150),(4194271,150),(6152191,102)]) else none
private def state88 : State := follow initial [151,751,1523]
private def state89 : State := follow initial [151,751,1663,3623,6007,131071,499711,524287,4194271,33554167]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2824 then some (quoteOffer s 2147483647 18436502821 0 2 0 [(127,18),(1663,6),(3623,20),(524287,6),(33554167,5)]) else none
private def state90 : State := follow initial [151,751,1663,3623,6007,131071]
private def pick90 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1262 then some (quoteOffer s 16777183 123635055 0 2 0 [(127,8),(1663,10),(6007,13),(131071,10),(499711,8)]) else 
  if tag=178 then some (quoteOffer s 3405823 53785261 0 2 0 [(61,27),(127,15),(1663,18),(6007,7),(131071,52)]) else 
  if tag=3267 then some (quoteOffer s 16777183 446876629 0 2 0 [(3623,11),(6007,37),(131071,27),(499711,28)]) else 
  if tag=2456 then some (quoteOffer s 16777183 310914649 0 2 0 [(127,20),(1663,23),(3623,8),(6007,32),(131071,25),(499711,20)]) else none
private def state91 : State := follow initial [151,751,1663,3623,8191,31231,131071,190753,231871]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3999 then some (quoteOffer s 4194271 225035257 0 2 0 [(1663,17),(463741,61),(4194271,27)]) else none
private def state92 : State := follow initial [151,751,1663,3623,8191,31231,131071]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1271 then some (quoteOffer s 463741 5878153 524286 16 0 [(127,45),(1663,68),(8191,180),(131071,45)]) else 
  if tag=2151 then some (quoteOffer s 524287 4886949 0 2 0 [(127,5),(1663,7),(8191,19),(131071,5),(524287,19)]) else 
  if tag=1469 then some (quoteOffer s 1689607 16244725 0 2 0 [(127,5),(751,11),(1663,20),(131071,16),(463741,5)]) else 
  if tag=2303 then some (quoteOffer s 3405823 53027077 0 2 0 [(127,16),(751,35),(1663,16),(131071,51),(463741,15)]) else none
private def state93 : State := follow initial [151,751,1663,3623]
private def state94 : State := follow initial [151,751,1663,4831,6007,15493,131071,154591,524287,4194271]
private def state95 : State := follow initial [151,751,1663,4831,6007,15493,131071,154591]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=401 then some (quoteOffer s 5949311 255604429 0 2 0 [(1663,19),(6007,21),(131071,16),(524287,61)]) else none
private def state96 : State := follow initial [151,751,1663,4831,6007,15493]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1426 then some (quoteOffer s 786431 4044963 0 16 57 [(1663,39),(6007,57),(15493,66),(154591,105),(524287,124)]) else 
  if tag=30 then some (quoteOffer s 576671 9065893 0 2 0 [(1663,11),(15493,19),(154591,30),(524287,35)]) else 
  if tag=1350 then some (quoteOffer s 786431 9639253 0 2 0 [(1663,12),(15493,20),(154591,32),(524287,37)]) else none
private def state97 : State := follow initial [151,751,1663,4831,6143,15493,131071,154591,524287]
private def pick97 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=669 then some (quoteOffer s 1236727 54454597 0 2 0 [(751,36),(1663,64),(6143,139),(15493,110),(131071,52),(524287,13)]) else 
  if tag=160 then some (quoteOffer s 1572607 23896973 0 2 0 [(751,16),(1663,29),(15493,49),(131071,23)]) else 
  if tag=3157 then some (quoteOffer s 1983103 11399531 0 2 0 [(751,8),(1663,14),(131071,11),(1236727,19)]) else 
  if tag=1345 then some (quoteOffer s 1983103 85641553 0 2 0 [(751,56),(1663,101),(131071,82),(524287,21),(1236727,139)]) else 
  if tag=3371 then some (quoteOffer s 1983103 27131253 0 2 0 [(751,18),(1663,32),(6143,5),(131071,26),(524287,7),(1236727,44)]) else none
private def state98 : State := follow initial [151,751,1663,4831,6143,24571,31231,131071,524287,786271,1048573,54493183,67108351,536866807]
private def state99 : State := follow initial [151,751,1663,4831,6143,24571,31231,131071,524287,786271,1048573,54493183,67108351]
private def state100 : State := follow initial [151,751,1663,4831,6143,24571,31231,131071,524287]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4068 then some (quoteOffer s 1689607 35367589 0 2 0 [(127,15),(751,23),(1663,42),(24571,9),(131071,34),(524287,9)]) else 
  if tag=1791 then some (quoteOffer s 159860863 11212200349 2147483646 2 0 [(751,29),(4831,5),(31231,5),(786271,28),(1048573,21)]) else none
private def state101 : State := follow initial [151,751,1663,4831,6143,24571,31231,154591]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1381 then some (quoteOffer s 1236727 82627741 0 16 0 [(127,540),(751,430),(1663,1026),(24571,135),(524287,158),(1236727,1069)]) else none
private def state102 : State := follow initial [151,751,1663,4831,8191,9011,131071,154591]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3681 then some (quoteOffer s 31981567 500889345 0 2 0 [(61,16),(127,24),(1663,37),(8191,10),(131071,38)]) else none
private def state103 : State := follow initial [151,751,1663,4831,8191,9011,131071,262111,524287]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2732 then some (quoteOffer s 6758431 44949671 0 2 0 [(61,23),(127,6),(1663,7),(4831,8),(9011,5),(524287,11)]) else 
  if tag=5578 then some (quoteOffer s 7995391 67083745 0 16 0 [(61,121),(127,71),(4831,108),(9011,48),(131071,33),(524287,128)]) else 
  if tag=9538 then some (quoteOffer s 7995391 122800353 0 2 0 [(61,31),(127,18),(1663,16),(4831,22),(9011,10),(524287,30),(4194271,15)]) else 
  if tag=2876 then some (quoteOffer s 7995391 509340385 0 2 0 [(127,83),(4831,46),(9011,29),(131071,44),(524287,122),(7995391,128)]) else 
  if tag=9775 then some (quoteOffer s 7995391 142998813 0 2 0 [(61,38),(4831,24),(524287,35),(4194271,18)]) else 
  if tag=13863 then some (quoteOffer s 7995391 455934025 0 2 0 [(127,72),(1663,34),(4831,47),(9011,29),(524287,109),(4194271,55),(7995391,115)]) else 
  if tag=11151 then some (quoteOffer s 16777183 804708625 0 2 0 [(61,101),(127,133),(4831,72),(9011,44),(4194271,96)]) else none
private def state104 : State := follow initial [151,751,1663,4831,8191,9011,131071,262111]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4065 then some (quoteOffer s 4194271 40465625 0 16 0 [(61,162),(127,91),(1663,101),(4831,59),(9011,35)]) else 
  if tag=3856 then some (quoteOffer s 4194271 120799389 0 2 0 [(61,61),(127,18),(4831,24),(9011,9),(131071,9)]) else 
  if tag=861 then some (quoteOffer s 6758431 110561073 0 2 0 [(61,56),(127,16),(1663,15),(4831,20),(9011,9),(4194271,14)]) else none
private def state105 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,576703,1048447,63963007]
private def state106 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,576703,1048573,63963007]
private def state107 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,576703]
private def pick107 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3284 then some (quoteOffer s 4261412863 65875929241 0 2 0 [(127,17),(1663,22),(4831,19),(524287,34),(576703,15),(1048447,31)]) else none
private def state108 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,1048447,1048573,2096893,3405823]
private def state109 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,1048447,1048573]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1102 then some (quoteOffer s 6758431 250362725 0 2 0 [(127,40),(1663,19),(4831,23),(9011,16),(131071,21),(499711,16)]) else none
private def state110 : State := follow initial [151,751,1663,4831,8191,9011,131071,524287,576703,1048447,1048573,2096893]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2743 then some (quoteOffer s 6758431 136356441 0 2 0 [(61,69),(127,16),(1663,18),(4831,24),(131071,11)]) else 
  if tag=2629 then some (quoteOffer s 12984703 114851005 0 256 0 [(61,1839),(127,1498),(1663,1080),(4831,1498),(4194271,1753)]) else none
private def state111 : State := follow initial [151,751,1663,4831,8191,9011,131071,524287,576703]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1152 then some (quoteOffer s 1048573 26926445 0 2 0 [(61,27),(127,21),(1663,44),(4831,19),(131071,26),(524287,7)]) else 
  if tag=3481 then some (quoteOffer s 2357527 39657593 0 2 0 [(61,20),(127,11),(1663,47),(4831,8),(131071,38),(524287,10)]) else 
  if tag=1285 then some (quoteOffer s 2357527 39655341 0 2 0 [(61,20),(127,11),(1663,47),(4831,8),(131071,38)]) else 
  if tag=2515 then some (quoteOffer s 4194271 37608367 0 2 0 [(61,19),(127,11),(1663,12),(4831,7)]) else 
  if tag=239 then some (quoteOffer s 3405823 51935469 0 2 0 [(61,26),(127,15),(1663,17),(4831,10),(131071,50),(524287,13)]) else 
  if tag=1454 then some (quoteOffer s 4194271 96949373 0 2 0 [(61,49),(127,28),(1663,30),(4831,17),(4194271,12)]) else 
  if tag=415 then some (quoteOffer s 3405823 64166381 0 2 0 [(61,33),(127,7),(4831,13),(131071,62),(524287,16)]) else 
  if tag=3244 then some (quoteOffer s 4194271 451502569 0 2 0 [(61,226),(127,52),(4831,88),(4194271,54)]) else none
private def state112 : State := follow initial [151,751,1663,4831,8191,9011,131071]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=485 then some (quoteOffer s 576703 15614025 0 2 0 [(127,12),(1663,26),(8191,60),(131071,15)]) else 
  if tag=3032 then some (quoteOffer s 1048447 51009097 0 2 0 [(61,52),(127,38),(1663,83),(4831,35),(9011,5),(131071,49),(524287,195)]) else 
  if tag=3380 then some (quoteOffer s 576703 14758941 0 4 0 [(61,29),(127,22),(1663,48),(4831,22),(8191,113),(131071,29)]) else 
  if tag=1459 then some (quoteOffer s 1048573 63978565 0 2 0 [(61,65),(127,48),(1663,104),(4831,44),(9011,6),(131071,62),(524287,16),(1048447,123)]) else 
  if tag=2839 then some (quoteOffer s 2096893 14298057 0 16 0 [(61,110),(127,34),(1663,135),(4831,85),(131071,110)]) else 
  if tag=3098 then some (quoteOffer s 2357527 17236267 0 2 0 [(61,9),(127,6),(1663,21),(131071,17)]) else none
private def state113 : State := follow initial [151,751,1663,4831,8191,9011,154591,262111,524287]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3532 then some (quoteOffer s 3405823 85942617 0 2 0 [(61,43),(127,25),(1663,27),(9011,10),(524287,21)]) else 
  if tag=2999 then some (quoteOffer s 3405823 396946621 0 2 0 [(61,199),(127,48),(9011,40),(524287,95)]) else none
private def state114 : State := follow initial [151,751,1663,4831,8191,9011,154591,262111]
private def state115 : State := follow initial [151,751,1663,4831,8191,9011,154591,499711,524287]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4019 then some (quoteOffer s 1048573 18630385 0 2 0 [(127,14),(1663,31),(154591,61),(524287,5)]) else none
private def state116 : State := follow initial [151,751,1663,4831,8191,9011,154591,524287,576703,1048447]
private def state117 : State := follow initial [151,751,1663,4831,8191,9011]
private def pick117 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=168 then some (quoteOffer s 576703 4116743 0 2 0 [(127,5),(1663,6),(8191,16),(154591,14)]) else 
  if tag=75 then some (quoteOffer s 524287 2918667 0 2 0 [(8191,12),(9011,21),(524287,12)]) else 
  if tag=4018 then some (quoteOffer s 576703 11088021 0 2 0 [(127,9),(1663,18),(8191,43),(154591,36)]) else 
  if tag=2949 then some (quoteOffer s 1048447 12274541 0 2 0 [(61,7),(127,10),(1663,20),(154591,40),(524287,47)]) else 
  if tag=701 then some (quoteOffer s 576703 10597509 0 2 0 [(61,6),(127,9),(1663,17),(8191,41),(154591,35)]) else 
  if tag=2817 then some (quoteOffer s 524287 6967789 0 2 0 [(127,7),(1663,11),(8191,27),(9011,49),(524287,27)]) else 
  if tag=1631 then some (quoteOffer s 1048573 14657941 0 2 0 [(61,8),(127,11),(1663,24),(154591,48),(1048447,28)]) else 
  if tag=836 then some (quoteOffer s 1689607 22858893 0 2 0 [(61,12),(127,7),(1663,27),(1048447,44),(1236727,37)]) else none
private def state118 : State := follow initial [151,751,1663,4831,8191,9661,79823,131071,1048447,4194271,6152191,7995391,33554167]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2611 then some (quoteOffer s 98435053 3505605197 2147483646 2 0 [(79823,43),(7995391,55),(33554167,14)]) else none
private def state119 : State := follow initial [151,751,1663,4831,8191,9661,79823]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1832 then some (quoteOffer s 524287 9900269 0 2 0 [(61,18),(751,7),(8191,38),(9661,17),(524287,38)]) else 
  if tag=47 then some (quoteOffer s 31981567 183925817 0 2 0 [(61,6),(127,6),(4194271,22),(6152191,15)]) else 
  if tag=954 then some (quoteOffer s 33554167 1018977665 0 2 0 [(79823,13),(6152191,83),(7995391,16)]) else none
private def state120 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,524287,1048447,4194271]
private def state121 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,524287,1048573,4194271]
private def state122 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,524287]
private def pick122 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2486 then some (quoteOffer s 402650111 4437053591 2147483646 2 13 [(127,10),(8191,7),(9661,5),(91621,6),(131071,5),(1048573,9),(3405823,7)]) else 
  if tag=1474 then some (quoteOffer s 16777183 164669817 0 2 13 [(127,9),(1663,13),(9661,10),(91621,5),(131071,12)]) else none
private def state123 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,732967,1048447]
private def state124 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071]
private def state125 : State := follow initial [151,751,1663,4831,8191,9661,91621,262111]
private def state126 : State := follow initial [151,751,1663,4831,8191,9661,91621]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3499 then some (quoteOffer s 524287 2964881 0 4 31 [(8191,23),(91621,33)]) else 
  if tag=1706 then some (quoteOffer s 732967 8102917 0 4 83 [(127,14),(1663,25),(8191,62),(9661,17),(524287,62)]) else 
  if tag=1551 then some (quoteOffer s 786431 4786355 0 4 11 [(127,10),(1663,13),(8191,37),(9661,11),(524287,37)]) else 
  if tag=3644 then some (quoteOffer s 786431 11520321 0 2 0 [(127,9),(1663,19),(8191,44),(524287,44)]) else none
private def state127 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,2096893,16777183]
private def state128 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,3405823]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9687 then some (quoteOffer s 33292033 597516853 0 2 0 [(131071,36),(499711,38),(6152191,49)]) else 
  if tag=8132 then some (quoteOffer s 16777183 494888169 0 2 0 [(127,17),(131071,43),(499711,31),(7419583,34)]) else 
  if tag=10600 then some (quoteOffer s 33292033 2351836033 2147483646 2 0 [(751,6),(131071,141),(499711,148),(7419583,159)]) else 
  if tag=12233 then some (quoteOffer s 1073733343 16816924677 2147483646 2 0 [(127,16),(751,43),(1048447,8),(127926013,5)]) else none
private def state129 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,4194271,6152191,7419583,33554167,63963007,127926013]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2170 then some (quoteOffer s 6975114247 76212398457 0 2 0 [(127,28),(1048447,36),(6152191,25),(7419583,14),(33554167,18),(127926013,19)]) else 
  if tag=1827 then some (quoteOffer s 6975114247 49077706283 0 2 0 [(1048447,23),(6152191,16),(127926013,12)]) else 
  if tag=1304 then some (quoteOffer s 7538296327 79441162889 0 2 0 [(127,19),(1048447,37),(6152191,26),(33554167,19),(127926013,20)]) else none
private def state130 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,4194271,6152191,7419583,33554167]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3632 then some (quoteOffer s 2147483647 24351286581 0 2 0 [(127,23),(1663,9),(524287,7),(1048447,12)]) else 
  if tag=4040 then some (quoteOffer s 2147483647 20869971171 0 2 0 [(127,20),(1663,7),(524287,6),(1048447,10),(33554167,5)]) else 
  if tag=1479 then some (quoteOffer s 2147483647 224306232109 0 2 0 [(127,211),(1663,96),(524287,63),(1048447,105),(196870111,9)]) else 
  if tag=739 then some (quoteOffer s 2147483647 18408240035 0 2 0 [(127,18),(1663,6),(524287,6),(1048447,9),(7419583,5)]) else 
  if tag=3055 then some (quoteOffer s 2147483647 23137554541 0 2 0 [(127,22),(1663,7),(524287,7),(1048447,11),(7419583,7)]) else none
private def state131 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,4194271,6152191,7419583]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1185 then some (quoteOffer s 2147483647 26595734823 0 4 0 [(127,50),(1663,19),(524287,16),(1048447,25),(49217527,9)]) else 
  if tag=1919 then some (quoteOffer s 4261412863 39391910597 0 4 0 [(127,18),(1663,28),(524287,23),(1048447,37),(49217527,13)]) else 
  if tag=966 then some (quoteOffer s 4261412863 42375359615 0 16 0 [(127,77),(1663,120),(524287,98),(1048447,158),(49217527,55)]) else none
private def state132 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1231 then some (quoteOffer s 54493183 353513199 0 2 0 [(751,5),(1663,5),(131071,22),(499711,23)]) else 
  if tag=3935 then some (quoteOffer s 16777183 1269292273 0 2 0 [(1663,94),(499711,80),(4194271,152),(6152191,104)]) else 
  if tag=2738 then some (quoteOffer s 16777183 368923729 0 2 0 [(751,5),(1663,28),(499711,24),(4194271,44),(7419583,25)]) else 
  if tag=2067 then some (quoteOffer s 7419583 257567085 0 2 0 [(131071,16),(499711,17),(524287,62),(6152191,21)]) else 
  if tag=3613 then some (quoteOffer s 16777183 136647635 0 2 0 [(127,7),(1663,11),(131071,11),(499711,9),(6152191,12),(7419583,10)]) else 
  if tag=3525 then some (quoteOffer s 16777183 1492120777 0 2 0 [(131071,89),(499711,94),(6152191,122),(7419583,101)]) else 
  if tag=3792 then some (quoteOffer s 33554167 1853611117 0 2 0 [(1663,137),(499711,116),(6152191,151)]) else 
  if tag=3869 then some (quoteOffer s 33554167 254384571 0 16 0 [(1663,150),(499711,128),(7419583,138)]) else 
  if tag=3334 then some (quoteOffer s 16777183 343172449 0 2 0 [(127,13),(1663,26),(131071,29),(499711,22),(6152191,28),(7419583,24)]) else 
  if tag=1353 then some (quoteOffer s 59356663 2536531717 2147483646 2 0 [(131071,152),(499711,159),(6152191,52)]) else 
  if tag=673 then some (quoteOffer s 49217527 802612969 0 2 0 [(1663,59),(499711,51),(6152191,17)]) else 
  if tag=2119 then some (quoteOffer s 33554167 627747921 0 16 0 [(751,63),(1663,369),(499711,315),(7419583,339)]) else 
  if tag=1415 then some (quoteOffer s 151520025 32728325785 2147483646 2 0 [(751,84),(1048447,16),(33554167,122),(63963007,64)]) else none
private def state133 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,3405823,4194271,33554167]
private def state134 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,4194271,6152191,7419583,33554167,63963007]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2252 then some (quoteOffer s 2147483647 68710304581 0 2 0 [(127,65),(1663,10),(6152191,22),(7419583,13),(33554167,17),(127926013,17)]) else 
  if tag=1183 then some (quoteOffer s 7538296327 125957683749 0 2 0 [(127,30),(1663,5),(1048573,5),(6152191,40),(33554167,30),(127926013,31)]) else none
private def state135 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,4194271,6152191,7419583,49217527]
private def state136 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,4194271,6152191,7419583]
private def state137 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12680 then some (quoteOffer s 33292033 597005805 0 2 0 [(131071,36),(499711,38),(6152191,49)]) else 
  if tag=8015 then some (quoteOffer s 33292033 494537545 0 2 0 [(751,21),(8191,21),(131071,30),(499711,31),(7419583,34)]) else 
  if tag=5530 then some (quoteOffer s 7419583 1268523373 0 2 0 [(1663,94),(8191,24),(499711,80),(4194271,152),(6152191,104)]) else 
  if tag=7074 then some (quoteOffer s 7419583 1106186533 0 2 0 [(751,45),(1663,82),(8191,46),(499711,70),(4194271,132),(7419583,75)]) else 
  if tag=9562 then some (quoteOffer s 7419583 136594155 0 2 0 [(127,7),(1663,11),(131071,11),(499711,9),(6152191,12),(7419583,10)]) else 
  if tag=7457 then some (quoteOffer s 7419583 1490940361 0 2 0 [(131071,89),(499711,94),(6152191,122),(7419583,101)]) else 
  if tag=15098 then some (quoteOffer s 33292033 546572197 0 2 0 [(751,23),(8191,23),(499711,35),(7419583,37)]) else 
  if tag=1367 then some (quoteOffer s 1073733343 5361612233 2147483646 2 0 [(751,14),(1048573,10),(63963007,11)]) else 
  if tag=4290 then some (quoteOffer s 1073733343 12450138137 2147483646 2 0 [(751,32),(1048573,24),(63963007,25)]) else none
private def state138 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,524287,1048447,1048573,1689607,2096893,4194271,6152191]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3727 then some (quoteOffer s 255852511 23927266909 2147483646 4 0 [(1048573,90),(6152191,16),(33554167,179),(255852511,375)]) else none
private def state139 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,524287,1048447,1048573,1689607]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2188 then some (quoteOffer s 4194271 68855377 0 2 0 [(61,35),(751,45),(115931,38),(131071,5)]) else 
  if tag=1812 then some (quoteOffer s 7995391 132619937 0 2 0 [(61,17),(131071,8),(6152191,11),(7419583,9)]) else 
  if tag=204 then some (quoteOffer s 15990781 491869209 0 2 0 [(131071,30),(6152191,40),(7419583,34),(7995391,8)]) else none
private def state140 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,524287,1048447,1048573,2096893]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3365 then some (quoteOffer s 6152191 68928241 0 2 0 [(61,35),(127,19),(751,6),(1663,23),(115931,38),(131071,5)]) else 
  if tag=2946 then some (quoteOffer s 6152191 80153593 0 16 0 [(61,321),(127,167),(1663,214),(115931,346),(131071,42),(6152191,53)]) else 
  if tag=589 then some (quoteOffer s 7419583 171655757 0 2 0 [(61,86),(127,6),(4194271,21),(6152191,14)]) else 
  if tag=1450 then some (quoteOffer s 7995391 120747193 0 2 0 [(61,16),(4194271,15),(6152191,10),(7419583,9)]) else 
  if tag=1095 then some (quoteOffer s 7419583 150968085 0 2 0 [(61,76),(4194271,18),(6152191,13),(7419583,11)]) else 
  if tag=868 then some (quoteOffer s 15990781 193987713 0 256 0 [(4194271,2961),(6152191,2019),(7419583,1674)]) else none
private def state141 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071]
private def pick141 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=25369 then some (quoteOffer s 524287 6602687 0 2 0 [(127,6),(751,5),(1663,10),(8191,26),(131071,7)]) else 
  if tag=6003 then some (quoteOffer s 4194271 21989157 0 2 0 [(61,12),(127,7),(751,15),(1663,7),(115931,12)]) else 
  if tag=18031 then some (quoteOffer s 4194271 61225393 0 2 0 [(61,31),(751,40),(115931,34)]) else 
  if tag=16556 then some (quoteOffer s 2096893 14415033 0 2 0 [(127,5),(751,10),(1663,17),(115931,8),(131071,14)]) else 
  if tag=10483 then some (quoteOffer s 2096893 15436881 0 16 0 [(61,62),(127,37),(751,81),(1663,146),(115931,67),(131071,118)]) else 
  if tag=29239 then some (quoteOffer s 1689607 15436199 0 16 0 [(61,62),(127,37),(751,81),(1663,146),(115931,67),(131071,118)]) else 
  if tag=20267 then some (quoteOffer s 4194271 26794561 0 2 0 [(61,14),(751,18),(115931,15)]) else 
  if tag=24386 then some (quoteOffer s 4194271 51474513 0 2 0 [(61,26),(127,14),(751,34),(1663,17),(115931,28),(4194271,7)]) else 
  if tag=21658 then some (quoteOffer s 4194271 24427145 0 2 0 [(61,13),(127,8),(751,16),(1663,8),(115931,14)]) else 
  if tag=17276 then some (quoteOffer s 2096893 18005897 0 2 0 [(61,10),(751,12),(115931,10),(131071,18),(524287,5)]) else 
  if tag=28589 then some (quoteOffer s 1689607 18004865 0 2 0 [(61,10),(751,12),(115931,10),(131071,18)]) else 
  if tag=26325 then some (quoteOffer s 2096893 106904329 0 2 0 [(127,31),(751,70),(1663,126),(115931,58),(131071,102),(499711,7)]) else 
  if tag=4791 then some (quoteOffer s 4194271 61283157 0 2 0 [(127,18),(751,40),(1663,19),(115931,34),(524287,15),(4194271,8)]) else 
  if tag=11037 then some (quoteOffer s 3405823 18918771 0 4 0 [(61,19),(127,12),(751,25),(1663,12),(115931,21),(131071,37),(524287,10)]) else 
  if tag=21017 then some (quoteOffer s 4194271 65150345 0 2 0 [(61,33),(127,7),(751,43),(115931,36),(4194271,8)]) else 
  if tag=27636 then some (quoteOffer s 2096893 141876589 0 2 0 [(61,71),(751,93),(115931,77),(131071,136),(524287,34)]) else 
  if tag=23667 then some (quoteOffer s 4194271 29763937 0 2 0 [(61,15),(751,20),(115931,17)]) else 
  if tag=17628 then some (quoteOffer s 4194271 57179513 0 2 0 [(61,29),(127,16),(751,38),(1663,19),(115931,31),(4194271,7)]) else 
  if tag=13024 then some (quoteOffer s 3405823 43939433 0 2 0 [(61,22),(127,5),(751,29),(115931,24),(131071,42),(524287,11)]) else 
  if tag=23116 then some (quoteOffer s 4194271 72366221 0 4 0 [(61,73),(127,14),(751,95),(115931,79),(4194271,18)]) else none
private def state142 : State := follow initial [151,751,1663,4831,8191,9661,115931,190753]
private def state143 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,196583,524287,1048573]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=117 then some (quoteOffer s 511703623 26785141957 2147483646 2 0 [(61,73),(9661,17),(190753,12),(1048573,50),(3145327,67),(33554167,100)]) else none
private def state144 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,499711]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3077 then some (quoteOffer s 29678591 505032033 0 2 18 [(1663,38),(131071,31),(190753,11),(262111,9),(499711,32)]) else 
  if tag=1798 then some (quoteOffer s 29678591 1731997765 0 2 0 [(1663,128),(131071,104),(499711,109),(29678591,59)]) else none
private def state145 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,524221,524287,1048573]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1237 then some (quoteOffer s 12984703 317498305 0 2 25 [(61,40),(1663,24),(9661,19),(131071,19),(190753,8)]) else 
  if tag=2118 then some (quoteOffer s 29678591 630428453 0 2 22 [(1663,47),(131071,38),(190753,14),(7995391,15)]) else 
  if tag=4033 then some (quoteOffer s 511703623 4843602407 2147483646 2 0 [(61,13),(9661,6),(524221,7),(1048573,10)]) else none
private def state146 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,524221,524287,1178641,4194271]
private def state147 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,524221,524287]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=15181 then some (quoteOffer s 3405823 199063453 0 2 48 [(61,100),(1663,26),(9661,13),(131071,190),(190753,40),(524287,48)]) else 
  if tag=5253 then some (quoteOffer s 4194271 43858145 0 2 10 [(61,22),(190753,10),(524287,11)]) else 
  if tag=16903 then some (quoteOffer s 9429127 286672497 0 2 9 [(1663,22),(131071,18),(190753,8),(524287,69),(9429127,6)]) else 
  if tag=21411 then some (quoteOffer s 9156143 72920965 0 2 5 [(9661,5),(524287,18),(4194271,9),(7995391,19)]) else none
private def state148 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,524287]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2767 then some (quoteOffer s 1854911 37044617 0 2 14 [(61,19),(1663,44),(131071,36),(190753,9),(1048573,10)]) else none
private def state149 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111]
private def state150 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1955 then some (quoteOffer s 524287 4074373 0 16 166 [(61,54),(1663,39),(8191,125),(9661,57)]) else 
  if tag=1429 then some (quoteOffer s 1048447 16236273 0 2 21 [(1663,20),(9661,15),(131071,16),(524287,62)]) else 
  if tag=1987 then some (quoteOffer s 1048573 10887965 0 4 0 [(1663,26),(131071,21),(374783,15),(1048447,42)]) else 
  if tag=392 then some (quoteOffer s 1048573 20133621 0 2 27 [(1663,24),(9661,17),(131071,20),(190753,5),(524287,12),(1048447,39)]) else 
  if tag=2636 then some (quoteOffer s 1048573 17010281 0 2 0 [(61,32),(1663,20),(9661,27),(131071,17),(524287,5),(1048447,33)]) else 
  if tag=1158 then some (quoteOffer s 1048573 15933317 0 2 18 [(61,23),(1663,19),(9661,32),(131071,16),(1048447,31),(1048573,6)]) else 
  if tag=1091 then some (quoteOffer s 1854911 26491997 0 2 12 [(1663,32),(131071,26),(190753,6),(1048447,51),(1048573,8)]) else none
private def state151 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,499711,524287,1048573,6152191]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1026 then some (quoteOffer s 54493183 357448005 0 4 0 [(131071,43),(499711,45),(6152191,15)]) else 
  if tag=3945 then some (quoteOffer s 54493183 2620475689 2147483646 2 0 [(131071,157),(499711,164),(1048573,5),(49217527,107)]) else 
  if tag=2314 then some (quoteOffer s 54493183 855125945 0 2 0 [(131071,51),(499711,54),(6152191,18)]) else none
private def state152 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,524221,524287,1048573,4194271]
private def state153 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,524221,524287,1048573,6152191]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2304 then some (quoteOffer s 12984703 389354185 0 2 0 [(61,49),(1663,29),(131071,24),(6152191,32)]) else 
  if tag=2786 then some (quoteOffer s 31981567 1914342445 0 2 0 [(61,21),(1663,141),(9661,11),(131071,115),(1048573,8),(6152191,156)]) else 
  if tag=1381 then some (quoteOffer s 98435053 4799823285 2147483646 2 0 [(1048573,9),(7995391,76),(67108351,36)]) else none
private def state154 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,524221,524287,1178641]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2061 then some (quoteOffer s 16777183 1734142297 0 2 0 [(1663,128),(131071,104),(6152191,141)]) else 
  if tag=2768 then some (quoteOffer s 16777183 496375309 0 2 0 [(1663,37),(131071,30),(6152191,41)]) else 
  if tag=2499 then some (quoteOffer s 16777183 210517901 0 4 0 [(1663,31),(131071,26),(1178641,12),(6152191,35)]) else none
private def state155 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=54 then some (quoteOffer s 3405823 195420025 0 2 0 [(751,128),(1663,15),(131071,187),(195071,63),(499711,13),(524287,47)]) else 
  if tag=3568 then some (quoteOffer s 4194271 30264333 0 2 0 [(61,16),(751,20),(1663,5),(195071,10),(524287,8)]) else 
  if tag=786 then some (quoteOffer s 1178641 35155565 0 2 0 [(61,18),(751,23),(1663,42),(131071,34),(195071,12)]) else 
  if tag=2206 then some (quoteOffer s 3405823 50449589 0 2 0 [(751,33),(131071,49),(195071,17),(1178641,22)]) else 
  if tag=2719 then some (quoteOffer s 4194271 77815453 0 2 0 [(61,39),(751,51),(131071,5),(195071,25),(524287,19)]) else 
  if tag=795 then some (quoteOffer s 4194271 221551885 0 2 0 [(61,111),(751,145),(1663,29),(195071,71),(524287,53),(4194271,27)]) else 
  if tag=3367 then some (quoteOffer s 6152191 101310289 0 2 0 [(61,51),(195071,33),(524287,25),(4194271,13)]) else 
  if tag=3770 then some (quoteOffer s 7995391 63784697 0 2 0 [(61,8),(195071,21),(524287,16),(4194271,8),(6152191,6)]) else 
  if tag=630 then some (quoteOffer s 1073733343 6425583727 2147483646 2 0 [(751,17),(499711,5),(1048573,12)]) else 
  if tag=1031 then some (quoteOffer s 1073733343 15112059389 2147483646 2 0 [(751,39),(499711,10),(1048573,29)]) else 
  if tag=2385 then some (quoteOffer s 12484543 189601001 0 2 0 [(524287,46),(4194271,23),(6152191,16),(7995391,48)]) else none
private def state156 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383,499711,524221,524287,1048573,63963007,127926013]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=181 then some (quoteOffer s 2532553861 73588597637 0 2 0 [(127,70),(1663,15),(9661,14),(131071,18),(288383,14),(127926013,18)]) else none
private def state157 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383,499711,524221,524287]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3809 then some (quoteOffer s 33292033 2136148705 0 2 0 [(1663,157),(131071,128),(499711,134)]) else none
private def state158 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383,524221,524287]
private def pick158 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2785 then some (quoteOffer s 1178641 118417309 0 2 0 [(61,60),(127,86),(1663,195),(131071,113)]) else 
  if tag=145 then some (quoteOffer s 1689607 18925917 0 256 0 [(61,1212),(127,717),(1663,2846),(131071,2311),(524287,578)]) else none
private def state159 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383]
private def state160 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=198 then some (quoteOffer s 524287 4787365 0 2 25 [(61,8),(127,6),(751,5),(1663,7),(9661,9),(131071,5)]) else 
  if tag=2757 then some (quoteOffer s 786431 5265951 0 2 7 [(61,9),(127,7),(751,6),(1663,8),(9661,10),(131071,6),(524287,21)]) else 
  if tag=3520 then some (quoteOffer s 786431 13848609 0 2 22 [(127,15),(751,13),(1663,23),(9661,13),(131071,14),(524287,53)]) else 
  if tag=2160 then some (quoteOffer s 1048573 6823831 0 2 10 [(61,10),(127,9),(751,7),(1663,11),(9661,14),(131071,7),(524287,5)]) else 
  if tag=2544 then some (quoteOffer s 1144523 9894647 0 2 12 [(127,8),(751,7),(1663,16),(9661,10),(131071,10),(524287,7)]) else 
  if tag=2921 then some (quoteOffer s 1048573 16016537 0 2 24 [(61,23),(127,18),(751,16),(1663,26),(9661,32),(131071,16),(1048573,6)]) else 
  if tag=2805 then some (quoteOffer s 1048573 28307297 0 2 0 [(127,22),(751,19),(1663,46),(131071,27),(374783,19)]) else 
  if tag=1599 then some (quoteOffer s 1048573 13857013 0 2 0 [(127,11),(751,10),(1663,23),(131071,14)]) else 
  if tag=1985 then some (quoteOffer s 1689607 12595985 0 16 109 [(751,66),(1663,119),(9661,109),(131071,97),(1048573,33)]) else 
  if tag=1445 then some (quoteOffer s 1048573 20839445 0 2 0 [(61,39),(127,16),(751,14),(1663,34),(9661,33),(131071,20)]) else 
  if tag=3521 then some (quoteOffer s 1048573 118832533 0 2 0 [(127,88),(751,78),(1663,194),(131071,114),(499711,8)]) else none
private def state161 : State := follow initial [151,751,1663,4831,8191,9661]
private def pick161 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=865 then some (quoteOffer s 288383 1658429 524286 2 9 [(61,14),(8191,7)]) else 
  if tag=236 then some (quoteOffer s 499711 1943513 524286 2 10 [(8191,8)]) else 
  if tag=2466 then some (quoteOffer s 499711 4024097 524286 2 21 [(61,7),(127,5),(751,5),(1663,6),(9661,7),(262111,31)]) else 
  if tag=3410 then some (quoteOffer s 288383 3508817 524286 2 0 [(61,29),(127,5),(1663,5),(8191,14),(9661,6),(288383,13)]) else 
  if tag=1948 then some (quoteOffer s 524287 3615241 0 2 19 [(61,7),(127,5),(751,5),(1663,5),(8191,14),(9661,7),(524287,14)]) else 
  if tag=2604 then some (quoteOffer s 524287 5646647 0 16 0 [(61,77),(127,43),(1663,64),(9661,77),(131071,44),(196583,58),(524287,173)]) else 
  if tag=3166 then some (quoteOffer s 524287 4181513 0 2 0 [(127,5),(1663,6),(8191,16),(288383,15)]) else 
  if tag=1741 then some (quoteOffer s 1048447 4596049 0 2 0 [(61,8),(127,5),(1663,7),(9661,8),(131071,5),(288383,16),(524287,18)]) else 
  if tag=688 then some (quoteOffer s 524287 4209411 0 2 0 [(127,5),(1663,6),(8191,17),(131071,5),(524287,17)]) else 
  if tag=2855 then some (quoteOffer s 524287 3924469 0 2 0 [(127,5),(1663,5),(8191,15),(524287,15)]) else 
  if tag=2931 then some (quoteOffer s 524287 8653269 0 2 45 [(127,10),(751,9),(1663,14),(8191,34),(9661,9),(131071,9),(524287,34)]) else 
  if tag=884 then some (quoteOffer s 524287 15739637 0 16 0 [(127,94),(751,82),(1663,205),(131071,121),(196583,161),(524287,481)]) else 
  if tag=1050 then some (quoteOffer s 1048447 11936749 0 2 0 [(127,10),(1663,20),(131071,12),(288383,42),(524287,46)]) else 
  if tag=3296 then some (quoteOffer s 1048573 5161725 0 2 0 [(61,9),(127,6),(1663,8),(9661,9),(131071,5),(288383,18),(1048447,10)]) else 
  if tag=3791 then some (quoteOffer s 1048573 13917385 0 2 0 [(127,11),(1663,23),(131071,14),(288383,49),(1048447,27)]) else 
  if tag=147 then some (quoteOffer s 1048573 7786695 0 16 0 [(61,106),(751,41),(1663,74),(9661,106),(131071,60),(1048447,119)]) else 
  if tag=152 then some (quoteOffer s 1048573 11772189 0 2 0 [(61,21),(127,10),(1663,19),(9661,20),(131071,12),(288383,41),(1048447,23)]) else 
  if tag=4031 then some (quoteOffer s 1048573 14418341 0 4 0 [(127,22),(751,19),(1663,47),(115931,16)]) else 
  if tag=446 then some (quoteOffer s 1048573 25511653 0 2 0 [(751,17),(1663,30),(131071,25),(195071,9),(1048447,49)]) else 
  if tag=2271 then some (quoteOffer s 1048573 50056981 0 2 0 [(127,38),(1663,82),(131071,48),(288383,174),(1048447,96)]) else none
private def state162 : State := follow initial [151,751,1663,4831,8191,16381,31231,48767]
private def state163 : State := follow initial [151,751,1663,4831,8191,16381,31231]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1204 then some (quoteOffer s 374771 4432265 524286 2 32 [(127,6),(751,5),(1663,6),(16381,14),(131071,5),(154591,15)]) else 
  if tag=946 then some (quoteOffer s 190753 1867635 524286 4 29 [(16381,14),(31231,12)]) else 
  if tag=1394 then some (quoteOffer s 524287 3669775 0 2 19 [(1663,5),(154591,12),(524287,14)]) else 
  if tag=2084 then some (quoteOffer s 1048573 90192829 0 2 0 [(127,5),(751,59),(16381,11),(131071,87),(154591,292)]) else none
private def state164 : State := follow initial [151,751,1663,4831,8191]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2068 then some (quoteOffer s 48767 386319 131070 16 78 [(127,33),(751,33),(1663,78),(4831,80),(8191,48)]) else none
private def state165 : State := follow initial [151,751,1663,4831]
private def pick165 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4052 then some (quoteOffer s 524287 10895569 0 2 0 [(751,8),(1663,13),(6143,28),(15493,22),(131071,11),(154591,36)]) else 
  if tag=61 then some (quoteOffer s 154591 1701681 524286 2 0 [(24571,9),(91621,10),(154591,6)]) else none
private def state166 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447,16777183]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2546 then some (quoteOffer s 3016871581 20677683471 0 16 0 [(127,156),(151,89),(1663,48),(6007,46),(6143,86),(1048447,78),(31981567,35)]) else 
  if tag=3951 then some (quoteOffer s 3799420927 59913205505 0 2 0 [(127,57),(151,13),(1663,18),(6007,13),(1048447,28),(31981567,13)]) else none
private def state167 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447,25161727]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3385 then some (quoteOffer s 2147483647 54238404393 0 2 0 [(127,51),(151,12),(1663,22),(524287,16),(1048447,26),(31981567,12)]) else 
  if tag=3692 then some (quoteOffer s 4261412863 87188419085 0 2 0 [(127,15),(151,19),(1663,36),(524287,25),(1048447,41),(31981567,19)]) else none
private def state168 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447]
private def state169 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048573,25161727]
private def state170 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048573]
private def pick170 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1380 then some (quoteOffer s 63463423 430469355 0 4 0 [(127,21),(151,13),(1663,21),(6007,20),(6143,35),(8191,16)]) else 
  if tag=1888 then some (quoteOffer s 2147483647 32340706003 0 2 0 [(151,7),(24412447,11),(31981567,7),(100646911,11),(108973063,10)]) else none
private def state171 : State := follow initial [151,751,1663,6007,6143,8191,524287,1572607,4716031]
private def state172 : State := follow initial [151,751,1663,6007,6143,8191,524287]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3908 then some (quoteOffer s 4716031 38219075 0 16 0 [(61,153),(127,85),(1663,97),(6007,44),(6143,49),(524287,73)]) else 
  if tag=6481 then some (quoteOffer s 12984703 97391905 0 65536 0 [(61,399148),(127,188933),(151,163684),(1663,250167),(6007,333971),(524287,760876)]) else 
  if tag=16009 then some (quoteOffer s 7995391 158330533 0 2 0 [(61,30),(151,7),(6007,25),(6143,26),(524287,38)]) else 
  if tag=14916 then some (quoteOffer s 4716031 49576437 0 2 0 [(61,25),(1663,7),(6007,7),(524287,12)]) else 
  if tag=640 then some (quoteOffer s 4716031 53122023 0 256 0 [(61,3402),(127,537),(6007,1024),(6143,1081),(524287,1622)]) else 
  if tag=2429 then some (quoteOffer s 4716031 86273485 0 16 0 [(127,202),(1663,208),(6007,69),(6143,110),(524287,165),(4716031,293)]) else 
  if tag=13485 then some (quoteOffer s 16777183 140036531 0 2 0 [(127,8),(151,7),(1663,12),(6007,16)]) else 
  if tag=12718 then some (quoteOffer s 15990781 218398309 0 2 0 [(151,9),(6007,22),(6143,35),(524287,53)]) else 
  if tag=11447 then some (quoteOffer s 4716031 399304297 0 2 0 [(127,23),(6007,44),(6143,64),(524287,96),(4716031,170)]) else 
  if tag=14558 then some (quoteOffer s 16777183 179288791 0 2 0 [(127,9),(151,9),(1663,16),(6007,21)]) else 
  if tag=12034 then some (quoteOffer s 16777183 176963737 0 2 0 [(127,9),(151,9),(1663,16),(6007,21)]) else 
  if tag=13062 then some (quoteOffer s 24412447 489299649 0 2 0 [(127,13),(151,22),(1663,46),(6007,46),(8191,9)]) else none
private def state173 : State := follow initial [151,751,1663,6007,6143,8191]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7937 then some (quoteOffer s 2096893 35997201 0 2 0 [(61,23),(127,26),(151,9),(1663,43),(6007,6),(6143,21)]) else 
  if tag=332 then some (quoteOffer s 2096893 52775473 0 16 0 [(61,269),(127,115),(151,90),(1663,496),(6007,53)]) else 
  if tag=8738 then some (quoteOffer s 3405823 81138213 0 16 0 [(61,421),(127,172),(151,131),(1663,213),(6007,85)]) else 
  if tag=14291 then some (quoteOffer s 3405823 363783205 0 2 0 [(61,240),(127,18),(151,70),(6007,61)]) else none
private def state174 : State := follow initial [151,751,1663,6007]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=295 then some (quoteOffer s 131071 2306425 524286 2 0 [(61,19),(7247,20),(8191,36)]) else 
  if tag=3467 then some (quoteOffer s 262111 10735933 524286 2 0 [(61,86),(127,9),(1663,18),(7247,93),(8191,41),(131071,11)]) else none
private def state175 : State := follow initial [151,751,1663,6143,8191,15493,16381,24571,524287]
private def pick175 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=326 then some (quoteOffer s 49217527 346990147 0 2 0 [(151,9),(1663,26),(16381,9),(6152191,8)]) else none
private def state176 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903,131071,499711,524287,1048447,4194271,6152191,16777183]
private def state177 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903,131071,499711,524287,1048447,4194271,6152191,33554167]
private def pick177 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2108 then some (quoteOffer s 237369343 4499613971 2147483646 2 0 [(52813,11),(115903,5),(33554167,17),(63963007,9)]) else none
private def state178 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903,131071,499711,524287,1048573,4194271,6152191,33554167,49217527,63963007]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1486 then some (quoteOffer s 237369343 8872133717 2147483646 2 0 [(52813,21),(115903,10),(1048573,17),(33554167,34),(63963007,18)]) else none
private def state179 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903,131071,499711,524287]
private def pick179 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4042 then some (quoteOffer s 49217527 858019017 0 2 0 [(52813,32),(115903,15),(499711,54),(6152191,18)]) else 
  if tag=3859 then some (quoteOffer s 49217527 856848725 0 2 0 [(52813,32),(115903,15),(499711,54),(6152191,18)]) else none
private def state180 : State := follow initial [151,751,1811,3301,8191,26407,52813]
private def pick180 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=426 then some (quoteOffer s 131071 2592089 524286 16 0 [(61,166),(8191,317)]) else 
  if tag=710 then some (quoteOffer s 1048573 28961841 0 2 0 [(61,15),(751,19),(131071,28),(524287,7),(1048447,56)]) else none
private def state181 : State := follow initial [151,751,1811,3301,8191]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=666 then some (quoteOffer s 4194271 28951791 0 2 0 [(61,15),(751,19)]) else 
  if tag=3690 then some (quoteOffer s 131071 2546049 524286 2 0 [(8191,39),(91621,14)]) else 
  if tag=1757 then some (quoteOffer s 131071 2635761 524286 2 0 [(61,22),(8191,41)]) else 
  if tag=2032 then some (quoteOffer s 4194271 73829209 0 2 0 [(61,40),(751,49),(3301,7),(16381,9),(4194271,9)]) else none
private def state182 : State := follow initial [151,751,1811,6007,7243,8191,15493,131071,524287]
private def state183 : State := follow initial [151,751,1811,6007,7243,8191,15493]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1654 then some (quoteOffer s 624727 13871905 0 2 0 [(13,9),(8191,58),(15493,28),(131071,14)]) else none
private def state184 : State := follow initial [151,751,1811,6007,7243,8191,16381,131071,188317,376633,7995391]
private def state185 : State := follow initial [151,751,1811,6007,7243,8191,16381]
private def pick185 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3596 then some (quoteOffer s 33548287 217544059 0 4 0 [(61,11),(127,17),(6007,36),(16381,13),(131071,26)]) else 
  if tag=3180 then some (quoteOffer s 4194271 329054317 0 2 0 [(61,165),(127,23),(6007,50),(16381,40),(188317,13),(524287,79),(4194271,40)]) else none
private def state186 : State := follow initial [151,751,1811]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=719 then some (quoteOffer s 131071 969381 524286 2 0 [(13,11),(7243,11),(8191,15)]) else 
  if tag=2463 then some (quoteOffer s 131071 10865473 524286 2 0 [(13,37),(6007,33),(8191,166),(31231,7),(131071,11)]) else none
private def state187 : State := follow initial [151,751,1951,3301,6007,15607,131071]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2705 then some (quoteOffer s 950008043 13975676641 2147483646 16 102 [(151,176),(3301,78),(6007,88),(15607,196),(524287,62)]) else 
  if tag=509 then some (quoteOffer s 2147483647 14166878769 0 2 13 [(151,7),(3301,10),(6007,12),(15607,9),(524287,8)]) else none
private def state188 : State := follow initial [151,751,1951,3301,6007,26407,52813,131071]
private def state189 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,196583,524287,1048573]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3058 then some (quoteOffer s 824268097 10706852393 2147483646 4 0 [(151,45),(15607,27),(26407,17),(131071,17),(1048573,40),(3145327,54)]) else 
  if tag=133 then some (quoteOffer s 824268097 11612151421 2147483646 2 0 [(151,10),(131071,10),(1048573,22),(3145327,29)]) else 
  if tag=2347 then some (quoteOffer s 805203967 5243207741 2147483646 2 0 [(151,12),(15607,7),(1048573,10),(4194271,8),(6152191,6)]) else none
private def state190 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,499423,524287,2996537]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2710 then some (quoteOffer s 16777183 248019725 0 2 0 [(131071,15),(6152191,21),(13520383,10)]) else none
private def state191 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,499423,524287]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1546 then some (quoteOffer s 16777183 127222345 0 2 7 [(26407,7),(499423,8),(4194271,16),(6152191,11)]) else 
  if tag=1295 then some (quoteOffer s 13520383 447271233 0 2 0 [(131071,27),(499423,28),(3145721,9),(6152191,37),(13520383,17)]) else 
  if tag=3162 then some (quoteOffer s 16777183 166356275 0 2 0 [(499423,11),(4194271,20),(6152191,14),(13520383,7)]) else 
  if tag=3826 then some (quoteOffer s 16777183 156982523 0 2 8 [(26407,8),(499423,10),(4194271,19),(6152191,13)]) else 
  if tag=1088 then some (quoteOffer s 16777183 1247977165 0 2 0 [(499423,79),(4194271,149),(6152191,102),(13520383,47)]) else 
  if tag=1879 then some (quoteOffer s 33554167 221186269 0 2 5 [(262111,5),(499423,14),(6152191,18),(13520383,9),(16777183,5)]) else 
  if tag=3473 then some (quoteOffer s 16777183 384127581 0 2 0 [(499423,25),(4194271,46),(6152191,32)]) else 
  if tag=2539 then some (quoteOffer s 33554167 634499093 0 2 0 [(499423,40),(6152191,52),(13520383,24)]) else 
  if tag=2489 then some (quoteOffer s 33554167 264829631 0 256 755 [(262111,593),(499423,2122),(6152191,2755),(13520383,1254),(16777183,674)]) else none
private def state192 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,499423]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1873 then some (quoteOffer s 14843903 370284757 0 16 0 [(499423,186),(4194271,354),(6152191,241),(13520383,110)]) else none
private def state193 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,524221,524287]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=298 then some (quoteOffer s 9228287 139940425 0 2 21 [(151,18),(26407,42),(524287,34),(4194271,17)]) else 
  if tag=4079 then some (quoteOffer s 14843903 97768863 0 2 5 [(26407,5),(524287,24),(4194271,12),(6152191,8)]) else none
private def state194 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,524287,633767,1048573,6152191]
private def pick194 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2009 then some (quoteOffer s 536866807 5268477349 2147483646 2 0 [(151,12),(15607,7),(262111,8),(1048573,10),(6152191,6)]) else none
private def state195 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,524287]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1036 then some (quoteOffer s 1360811 22675677 0 2 8 [(751,15),(26407,7),(131071,22),(1048573,7)]) else 
  if tag=3510 then some (quoteOffer s 475004323 4837906759 2147483646 2 0 [(151,11),(15607,6),(262111,6),(1048573,10),(4194271,8),(6152191,6)]) else none
private def state196 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,288383,499423,524287]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1866 then some (quoteOffer s 16777183 294902185 0 2 0 [(131071,18),(499423,19),(13520383,11)]) else none
private def state197 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,499423,524287,633767,1048447,1048573,2535067,4194271,5070133,6152191,33554167]
private def pick197 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2989 then some (quoteOffer s 196870111 5069628795 2147483646 2 0 [(151,6),(1048573,10),(6152191,6),(33554167,19)]) else 
  if tag=1678 then some (quoteOffer s 2147483647 66037444609 0 2 0 [(151,11),(1048447,31),(5070133,33),(63926143,33)]) else 
  if tag=2970 then some (quoteOffer s 2147483647 73374533105 0 2 0 [(151,12),(1048447,35),(5070133,37),(63926143,36)]) else none
private def state198 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,499423,524287]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1708 then some (quoteOffer s 1360811 11183349 0 4 19 [(751,15),(131071,22),(499423,12),(524287,15),(1048447,43)]) else 
  if tag=2419 then some (quoteOffer s 2096893 36020073 0 4 0 [(751,47),(131071,69),(524287,18),(633767,114)]) else 
  if tag=3876 then some (quoteOffer s 1048573 36018005 0 2 0 [(751,24),(131071,35),(633767,57)]) else 
  if tag=953 then some (quoteOffer s 2096893 15249289 0 2 11 [(751,10),(26407,5),(131071,15),(499423,10),(1048447,5),(1048573,5)]) else 
  if tag=1360 then some (quoteOffer s 2096893 37275557 0 2 31 [(151,6),(751,25),(26407,12),(131071,36),(499423,20),(1048573,10),(2096893,6)]) else 
  if tag=1804 then some (quoteOffer s 6152191 430233349 0 16 0 [(499423,216),(633767,85),(4194271,411),(6152191,280)]) else none
private def state199 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3720 then some (quoteOffer s 524287 8530637 0 2 47 [(151,19),(751,10),(8191,33),(26407,8),(131071,9)]) else 
  if tag=396 then some (quoteOffer s 927743 12245841 0 2 14 [(151,10),(751,14),(8191,47),(131071,12),(524287,47)]) else 
  if tag=2585 then some (quoteOffer s 786431 45616345 0 2 0 [(751,30),(8191,175),(26407,14),(131071,44),(524287,175)]) else 
  if tag=1254 then some (quoteOffer s 1048573 8997329 0 2 0 [(751,6),(131071,9),(633767,15),(1048447,18)]) else 
  if tag=1548 then some (quoteOffer s 1048573 23625809 0 2 0 [(751,16),(131071,23),(633767,38),(1048447,46)]) else none
private def state200 : State := follow initial [151,751,1951,3301,8191,15607,26407]
private def pick200 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=470 then some (quoteOffer s 499423 3982705 524286 2 21 [(151,9),(8191,16),(26407,5)]) else 
  if tag=1872 then some (quoteOffer s 524287 2960555 0 2 16 [(151,7),(8191,12),(524287,12)]) else none
private def state201 : State := follow initial [151,751,1951,3301,8191,16381,26407,52813]
private def state202 : State := follow initial [151,751,1951,3301,8191,16381,26407,131071]
private def pick202 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1777 then some (quoteOffer s 524287 4184059 0 2 22 [(151,10),(751,5),(1951,5),(26407,5),(524287,16)]) else none
private def state203 : State := follow initial [151,751,1951,3301]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=476 then some (quoteOffer s 249727 3351361 524286 2 34 [(151,8),(751,14),(16381,11),(26407,5)]) else 
  if tag=284 then some (quoteOffer s 576703 12468985 0 16 0 [(1951,100),(8191,381),(524287,381)]) else 
  if tag=3481 then some (quoteOffer s 524287 8366621 0 2 46 [(151,13),(3301,8),(6007,14),(524287,32)]) else 
  if tag=1146 then some (quoteOffer s 393143 2120269 524286 16 87 [(151,37)]) else none
private def state204 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071,190753]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1010 then some (quoteOffer s 6492511 136563449 0 2 0 [(13,25),(15607,10),(16381,17),(131071,16),(190753,10),(463741,37)]) else 
  if tag=3733 then some (quoteOffer s 19838311 833962105 0 2 0 [(13,87),(15607,43),(16381,100),(463741,22),(4194271,100)]) else 
  if tag=2024 then some (quoteOffer s 4194271 83270159 0 2 0 [(13,9),(16381,10),(190753,9),(231871,12),(499423,6),(4194271,10)]) else 
  if tag=712 then some (quoteOffer s 6492511 150234901 0 2 0 [(13,20),(15607,11),(16381,18),(190753,11),(231871,21),(524287,36),(4194271,18)]) else 
  if tag=888 then some (quoteOffer s 6492511 590358769 0 2 0 [(16381,71),(231871,80),(524287,141),(4194271,71)]) else none
private def state205 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071,231871,405781,463741,524287,811561]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3936 then some (quoteOffer s 2147483647 17303931519 0 2 0 [(127,17),(751,8),(463741,19),(811561,8)]) else none
private def state206 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071,231871,405781,463741,524287]
private def pick206 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2228 then some (quoteOffer s 6152191 93359319 0 2 0 [(127,5),(16381,12),(131071,7),(463741,26)]) else 
  if tag=1104 then some (quoteOffer s 14839711 161389183 0 16 0 [(127,59),(16381,154),(131071,97),(6152191,105)]) else 
  if tag=2123 then some (quoteOffer s 33548287 231248723 0 2 0 [(127,8),(16381,7),(131071,14),(405781,5),(6152191,19)]) else 
  if tag=607 then some (quoteOffer s 33548287 1770736201 0 2 0 [(127,68),(16381,40),(131071,106),(405781,37),(6152191,144)]) else 
  if tag=4026 then some (quoteOffer s 33548287 286012195 0 16 0 [(127,45),(131071,137),(405781,45),(6152191,186)]) else none
private def state207 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071,231871]
private def pick207 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3632 then some (quoteOffer s 6152191 89542637 0 4 0 [(16381,22),(463741,49),(499423,12),(4194271,22),(6152191,15)]) else none
private def state208 : State := follow initial [151,751,1951,4831,6007,6143,249727,524287]
private def state209 : State := follow initial [151,751,1951,4831,6007,6143]
private def pick209 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3309 then some (quoteOffer s 624727 14799201 0 4 0 [(13,13),(127,19),(1951,30),(6143,80),(524287,113)]) else none
private def state210 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591,249727]
private def state211 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591,262111,524287]
private def state212 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591,262111]
private def state213 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591,524287,633967,1048447]
private def state214 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071]
private def pick214 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3369 then some (quoteOffer s 262111 4383169 524286 256 0 [(1951,562),(8191,2141),(39623,3540),(131071,536)]) else 
  if tag=3294 then some (quoteOffer s 524287 23608333 0 2 0 [(1951,24),(8191,91),(39623,149),(131071,23),(154591,77)]) else 
  if tag=2519 then some (quoteOffer s 524287 8285709 0 16 0 [(8191,253),(39623,419),(131071,64),(524287,253)]) else 
  if tag=581 then some (quoteOffer s 1048573 46471321 0 2 0 [(1951,47),(131071,45),(154591,151),(524287,12),(633967,147)]) else 
  if tag=2305 then some (quoteOffer s 1048573 6829045 0 2 0 [(1951,7),(131071,7),(154591,23),(1048447,14)]) else 
  if tag=3335 then some (quoteOffer s 1048573 16674661 0 2 0 [(1951,17),(131071,16),(154591,54),(1048447,32)]) else none
private def state215 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287,1236727,2473453,67108351,536866807]
private def state216 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287,1236727,2473453]
private def state217 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287,1236727]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2507 then some (quoteOffer s 49209343 394541231 0 4 0 [(13,29),(6007,10),(131071,48),(249727,25)]) else none
private def state218 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287]
private def pick218 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=397 then some (quoteOffer s 436206367 4722154875 2147483646 2 0 [(249727,10),(1048573,9),(33554167,18)]) else none
private def state219 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1117 then some (quoteOffer s 624727 68839897 0 2 0 [(13,18),(6007,11),(48767,89),(131071,66),(154591,223)]) else 
  if tag=1938 then some (quoteOffer s 624727 18579769 0 2 0 [(48767,24),(131071,18),(154591,61)]) else none
private def state220 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2876 then some (quoteOffer s 262111 4696973 524286 2 0 [(13,16),(6007,16),(8191,18),(48767,7),(131071,5)]) else 
  if tag=1591 then some (quoteOffer s 524287 8126009 0 2 0 [(13,27),(6007,26),(8191,33),(48767,11),(131071,8),(154591,27)]) else 
  if tag=1355 then some (quoteOffer s 524287 7300981 0 16 0 [(13,192),(1951,59),(6007,183),(8191,233),(48767,75),(131071,56),(154591,189),(524287,223)]) else 
  if tag=3589 then some (quoteOffer s 851863 34516945 0 4 0 [(13,16),(6007,13),(8191,264),(48767,89),(131071,66),(154591,224),(524287,264)]) else 
  if tag=2609 then some (quoteOffer s 624727 5600439 0 4 0 [(1951,12),(48767,15),(131071,11),(154591,37),(524287,43)]) else 
  if tag=267 then some (quoteOffer s 1048573 7641287 0 2 0 [(1951,8),(48767,10),(131071,8),(154591,25)]) else 
  if tag=3896 then some (quoteOffer s 1048447 40355593 0 2 0 [(48767,52),(131071,39),(154591,131),(524287,154)]) else 
  if tag=2376 then some (quoteOffer s 624727 38977837 0 2 0 [(1951,40),(48767,50),(131071,38),(154591,127),(524287,149)]) else 
  if tag=376 then some (quoteOffer s 851863 12458437 0 2 0 [(48767,16),(131071,12),(154591,41),(524287,48)]) else 
  if tag=80 then some (quoteOffer s 1048573 59438137 0 2 0 [(1951,60),(48767,77),(131071,57),(154591,193),(524287,15)]) else 
  if tag=3698 then some (quoteOffer s 1048573 18687009 0 2 0 [(1951,19),(48767,24),(131071,18),(154591,61)]) else 
  if tag=1000 then some (quoteOffer s 1048573 16368729 0 2 0 [(48767,21),(131071,16),(154591,53),(1048447,32)]) else none
private def state221 : State := follow initial [151,751,1951,4831,6007,8191]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2626 then some (quoteOffer s 154591 758419 524286 2 8 [(127,8),(1951,13),(8191,12)]) else 
  if tag=1845 then some (quoteOffer s 249727 2519053 524286 2 0 [(8191,39),(39623,16)]) else 
  if tag=3890 then some (quoteOffer s 154591 2008129 524286 2 24 [(13,8),(127,18),(1951,33),(6007,7),(8191,31)]) else 
  if tag=507 then some (quoteOffer s 144167 1579033 524286 4 0 [(1951,51),(4831,82),(8191,49)]) else 
  if tag=4040 then some (quoteOffer s 154591 878075 524286 4 19 [(127,18),(1951,29),(8191,27)]) else 
  if tag=3783 then some (quoteOffer s 262111 3552837 524286 2 0 [(8191,14),(39623,23),(154591,12)]) else 
  if tag=2960 then some (quoteOffer s 249727 1393833 524286 4 0 [(13,9),(6007,9),(8191,43)]) else 
  if tag=3142 then some (quoteOffer s 154591 1094159 524286 2 0 [(1951,18),(8191,17)]) else 
  if tag=3151 then some (quoteOffer s 249727 1198693 524286 2 7 [(13,5),(127,5),(8191,19)]) else 
  if tag=146 then some (quoteOffer s 262111 1940599 524286 16 0 [(13,50),(6007,50),(8191,60),(154591,51)]) else 
  if tag=2341 then some (quoteOffer s 249727 1362145 524286 2 8 [(13,5),(127,5),(6007,5),(8191,21),(154591,5)]) else 
  if tag=2311 then some (quoteOffer s 524287 6497189 0 16 0 [(8191,199),(39623,328),(154591,169),(524287,199)]) else 
  if tag=2939 then some (quoteOffer s 524287 3187377 0 4 0 [(39623,41),(154591,21),(524287,25)]) else 
  if tag=1108 then some (quoteOffer s 249727 1485193 524286 256 0 [(13,609),(6007,609),(8191,2902),(154591,615)]) else 
  if tag=2552 then some (quoteOffer s 524287 23610325 0 2 0 [(1951,24),(39623,149),(154591,77),(524287,91)]) else none
private def state222 : State := follow initial [151,751,1951,4831,6007,9661,15607,524287,16777183]
private def state223 : State := follow initial [151,751,1951,4831,6007,9661,15607,524287]
private def state224 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071,524287,3995647,4194271,6152191]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2544 then some (quoteOffer s 33554167 372009281 0 2 0 [(13,14),(4831,6),(6152191,31),(6241033,5)]) else 
  if tag=3798 then some (quoteOffer s 19633183 422773473 0 4 0 [(13,58),(127,35),(4831,14),(8191,35),(4194271,101),(6152191,69)]) else 
  if tag=339 then some (quoteOffer s 49217527 1669468453 0 16 0 [(13,490),(4831,130),(3995647,50),(4194271,62),(6152191,272),(6241033,142)]) else 
  if tag=1954 then some (quoteOffer s 33554167 3087942877 2147483646 2 0 [(13,114),(4831,28),(524287,8),(3995647,14),(6152191,251),(6241033,32),(33554167,12)]) else 
  if tag=2479 then some (quoteOffer s 19633183 508856877 0 2 0 [(13,19),(4194271,61),(6152191,42)]) else none
private def state225 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071,524287]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3330 then some (quoteOffer s 6241033 95757289 0 2 0 [(13,26),(127,22),(751,17),(1951,28),(4831,22),(8191,5),(131071,16),(524287,23)]) else 
  if tag=3519 then some (quoteOffer s 8038783 69235273 0 2 0 [(13,11),(127,8),(4831,8),(131071,11),(524287,17)]) else 
  if tag=575 then some (quoteOffer s 6241033 131595089 0 2 0 [(13,36),(127,16),(751,6),(4831,31),(8191,7),(131071,22),(524287,32)]) else 
  if tag=1974 then some (quoteOffer s 8038783 64651703 0 2 0 [(127,7),(751,12),(1951,12),(4831,7),(524287,16),(4194271,8)]) else 
  if tag=805 then some (quoteOffer s 7928863 58166703 0 2 0 [(13,16),(127,6),(4831,14),(131071,9),(524287,14),(6152191,5)]) else 
  if tag=3807 then some (quoteOffer s 8038783 102254793 0 256 0 [(13,639),(127,1397),(751,532),(4831,1271),(8191,659),(524287,3121),(4194271,1561)]) else 
  if tag=3599 then some (quoteOffer s 8038783 173853133 0 2 0 [(13,24),(127,21),(4831,15),(8191,7),(131071,28),(524287,42),(6152191,15)]) else 
  if tag=2874 then some (quoteOffer s 8038783 84937779 0 2 0 [(13,5),(127,9),(4831,9),(8191,5),(524287,21),(4194271,11),(6152191,7)]) else none
private def state226 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071,786271,1048447]
private def pick226 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7578 then some (quoteOffer s 19633183 212869653 0 2 0 [(13,8),(127,9),(131071,18),(6152191,18)]) else 
  if tag=659 then some (quoteOffer s 19633183 200239971 0 2 0 [(13,8),(4194271,24),(6152191,17)]) else 
  if tag=7623 then some (quoteOffer s 33554167 2933234053 2147483646 2 0 [(13,108),(4831,41),(786271,8),(4194271,14),(6152191,239)]) else 
  if tag=8465 then some (quoteOffer s 19633183 262823117 0 2 0 [(13,10),(131071,16),(6152191,22)]) else 
  if tag=13224 then some (quoteOffer s 19633183 483785941 0 2 0 [(13,18),(1951,8),(4194271,58),(6152191,40)]) else none
private def state227 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3375 then some (quoteOffer s 1048447 14152597 0 2 0 [(13,6),(127,7),(751,11),(1951,15),(24571,5),(131071,14)]) else 
  if tag=819 then some (quoteOffer s 3995647 51463017 0 2 0 [(13,14),(127,12),(751,34),(1951,15),(4831,12),(131071,50)]) else 
  if tag=3914 then some (quoteOffer s 3995647 21785933 0 4 0 [(127,16),(751,29),(1951,11),(24571,13),(131071,42)]) else 
  if tag=3707 then some (quoteOffer s 3995647 21361269 0 2 0 [(13,6),(127,8),(751,14),(1951,6),(4831,6),(24571,7),(131071,21)]) else 
  if tag=2331 then some (quoteOffer s 4194271 28660423 0 2 0 [(13,8),(127,11),(751,19),(1951,8),(4831,8),(24571,8),(131071,5)]) else 
  if tag=3626 then some (quoteOffer s 3995647 61338289 0 2 0 [(13,17),(127,7),(751,40),(4831,14),(131071,59)]) else 
  if tag=425 then some (quoteOffer s 3995647 49313433 0 2 0 [(13,14),(127,17),(751,33),(4831,12),(24571,16),(131071,48)]) else 
  if tag=2449 then some (quoteOffer s 4194271 69845765 0 2 0 [(13,19),(127,24),(751,46),(4831,16),(24571,21),(131071,11)]) else 
  if tag=3019 then some (quoteOffer s 6152191 34565219 0 2 0 [(13,9),(127,13),(751,6),(1951,10),(4831,9),(24571,10),(4194271,5)]) else none
private def state228 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,262111]
private def state229 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,109051903,2147483647,16366174207,32732348413,137422045183]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3071 then some (quoteOffer s 1296799589143 185406520308229 0 2 0 [(127,45),(1048573,85),(6152191,15),(109051903,208),(32732348413,45),(206116487167,8),(1099376361463,85)]) else none
private def state230 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,109051903,2147483647]
private def state231 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,109051903]
private def state232 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,196870111,255721471]
private def state233 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=33 then some (quoteOffer s 865599487 17159170989 2147483646 2 0 [(127,17),(1951,17),(1048447,8),(1048573,32)]) else none
private def state234 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6241033]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3725 then some (quoteOffer s 603214081 10860589805 2147483646 16 0 [(751,282),(1951,85),(154591,93),(1048447,41),(1048573,162)]) else 
  if tag=3252 then some (quoteOffer s 511442941 11632045625 2147483646 2 0 [(751,38),(154591,13),(1048447,6),(1048573,22)]) else none
private def state235 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1236727]
private def pick235 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=882 then some (quoteOffer s 16777183 258343299 0 2 0 [(13,10),(1951,6),(24571,6),(6152191,21)]) else 
  if tag=3390 then some (quoteOffer s 16777183 2520267553 2147483646 2 0 [(13,93),(127,15),(1951,71),(24571,35),(1236727,18),(6152191,205)]) else none
private def state236 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1848 then some (quoteOffer s 6152191 35525199 0 2 0 [(13,5),(127,14),(751,7),(1951,10),(24571,10),(154591,5),(524287,9)]) else 
  if tag=3361 then some (quoteOffer s 16777183 2841351301 2147483646 2 0 [(13,105),(524287,7),(3995647,13),(6152191,231),(6241033,30)]) else none
private def state237 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2059 then some (quoteOffer s 1236727 19233073 0 2 0 [(13,7),(127,10),(751,16),(1951,20),(24571,6),(524287,5)]) else 
  if tag=2843 then some (quoteOffer s 27046681 258152209 0 2 0 [(13,10),(1951,6),(24571,6),(6152191,21)]) else none
private def state238 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,786271]
private def state239 : State := follow initial [151,751,1951,4831,6143,8191,24571,190753]
private def state240 : State := follow initial [151,751,1951,4831,6143,8191,24571,262111]
private def pick240 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2558 then some (quoteOffer s 2479801 51485793 0 2 0 [(13,13),(127,12),(751,34),(1951,52),(4831,14),(524287,13)]) else 
  if tag=2299 then some (quoteOffer s 2479801 21367809 0 2 0 [(13,6),(127,8),(751,14),(1951,22),(4831,6),(24571,7)]) else none
private def state241 : State := follow initial [151,751,1951,4831,6143,8191,24571]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2474 then some (quoteOffer s 1048447 9029131 0 4 0 [(13,9),(127,9),(751,13),(1951,19),(154591,59)]) else 
  if tag=1703 then some (quoteOffer s 524287 11160409 0 2 0 [(13,8),(127,5),(751,9),(8191,46),(24571,57)]) else 
  if tag=1543 then some (quoteOffer s 524287 9358505 0 16 0 [(13,51),(127,35),(751,52),(1951,75),(8191,302),(24571,381),(524287,286)]) else 
  if tag=988 then some (quoteOffer s 1236727 11868233 0 2 0 [(13,6),(127,6),(751,9),(1951,12),(1048447,23)]) else 
  if tag=2986 then some (quoteOffer s 2473453 16181781 0 2 0 [(13,7),(127,8),(751,13),(1951,17),(24571,6)]) else 
  if tag=2133 then some (quoteOffer s 1048573 15171181 0 2 0 [(13,6),(127,7),(751,12),(24571,5),(1048447,29)]) else 
  if tag=1425 then some (quoteOffer s 2473453 19995917 0 2 0 [(127,7),(751,14),(1951,21),(24571,6)]) else 
  if tag=2539 then some (quoteOffer s 2479801 20596977 0 2 0 [(127,8),(751,14),(1951,21),(24571,7)]) else 
  if tag=2204 then some (quoteOffer s 2479801 19775525 0 2 0 [(127,7),(751,13),(1951,20),(24571,6)]) else 
  if tag=2617 then some (quoteOffer s 2479801 53589893 0 2 0 [(127,21),(751,35),(1951,54),(24571,14)]) else none
private def state242 : State := follow initial [151,751,1951,4831,6143,9661,15607]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1669 then some (quoteOffer s 6152191 381461065 0 4 0 [(127,23),(6143,122),(405781,15),(6152191,63)]) else none
private def state243 : State := follow initial [151,751,1951,4831,8191,9661,15607,39623]
private def pick243 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3969 then some (quoteOffer s 524287 3109553 0 2 0 [(8191,12),(39623,20),(524287,12)]) else 
  if tag=461 then some (quoteOffer s 499423 10982929 524286 256 0 [(751,915),(39623,8870),(262111,10727)]) else 
  if tag=2731 then some (quoteOffer s 524287 7519625 0 2 0 [(751,5),(8191,29),(39623,48),(131071,8),(524287,29)]) else none
private def state244 : State := follow initial [151,751,1951,4831,8191,9661]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=306 then some (quoteOffer s 131071 1238113 524286 2 0 [(8191,19),(15607,10)]) else 
  if tag=421 then some (quoteOffer s 190753 1033021 524286 16 100 [(127,70),(751,53),(8191,127),(15607,67)]) else 
  if tag=2499 then some (quoteOffer s 131071 958117 524286 4 23 [(127,23),(751,18),(1951,31),(16381,9)]) else 
  if tag=419 then some (quoteOffer s 262111 3952445 524286 2 0 [(13,8),(8191,16),(9661,8),(15607,32),(48767,6)]) else 
  if tag=2019 then some (quoteOffer s 190753 1196175 524286 2 0 [(8191,19),(15607,10)]) else 
  if tag=2353 then some (quoteOffer s 190753 1075295 524286 2 6 [(8191,17),(15607,9)]) else 
  if tag=3565 then some (quoteOffer s 190753 2575069 524286 2 0 [(13,5),(8191,40),(15607,22)]) else none
private def state245 : State := follow initial [151,751,1951,4831]
private def pick245 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=533 then some (quoteOffer s 131071 1407573 524286 2 0 [(127,15),(751,15),(1951,23),(4831,37),(8191,22)]) else 
  if tag=1674 then some (quoteOffer s 131071 1645877 524286 4 0 [(4831,86),(8191,51),(9011,23),(15607,27)]) else 
  if tag=1519 then some (quoteOffer s 154591 919057 524286 4 0 [(127,20),(751,20),(1951,30),(8191,29)]) else 
  if tag=3496 then some (quoteOffer s 154591 1151781 524286 2 0 [(8191,18),(9011,8),(15607,10)]) else 
  if tag=133 then some (quoteOffer s 190753 1079491 524286 2 0 [(1951,18),(8191,17)]) else 
  if tag=2230 then some (quoteOffer s 262111 1452347 524286 2 0 [(8191,6),(9011,11),(15607,12),(154591,5)]) else 
  if tag=2572 then some (quoteOffer s 499423 3433081 524286 2 0 [(9011,24),(154591,12),(262111,27)]) else 
  if tag=2848 then some (quoteOffer s 524221 3457949 524286 2 0 [(9011,24),(154591,12),(405781,18)]) else 
  if tag=1580 then some (quoteOffer s 499423 3795437 524286 2 0 [(9011,27),(154591,13),(262111,29)]) else 
  if tag=2356 then some (quoteOffer s 524221 11565889 524286 2 0 [(9011,81),(131071,12),(154591,38),(405781,58)]) else none
private def state246 : State := follow initial [151,751,1951,6007,6143,8191,15607,131071]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1610 then some (quoteOffer s 262111 4006333 524286 2 0 [(13,13),(6007,13),(6143,11),(8191,16),(15607,33)]) else 
  if tag=3996 then some (quoteOffer s 524287 12585985 0 2 0 [(127,9),(6143,33),(131071,13),(251263,26),(524287,49)]) else none
private def state247 : State := follow initial [151,751,1951]
private def pick247 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2469 then some (quoteOffer s 11777 85551 0 2 0 [(1951,22),(8191,21)]) else 
  if tag=2602 then some (quoteOffer s 251263 1304461 524286 4 0 [(13,9),(6007,9),(8191,40),(15607,21)]) else 
  if tag=4085 then some (quoteOffer s 231871 1615401 524286 2 0 [(13,5),(3623,5),(15607,13)]) else 
  if tag=1783 then some (quoteOffer s 131071 1109443 524286 2 0 [(3623,20),(15607,9)]) else 
  if tag=1765 then some (quoteOffer s 131071 922897 524286 2 0 [(13,8),(151,8),(1951,15),(8191,15),(24571,5)]) else 
  if tag=3250 then some (quoteOffer s 251263 2709817 524286 2 0 [(6143,7),(8191,42),(15607,22),(251263,6)]) else none
private def state248 : State := follow initial [151,751,2927,3301,4831,8191,26407,46831,131071]
private def pick248 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1578 then some (quoteOffer s 524287 32502313 0 2 0 [(751,22),(8191,125),(26407,10),(131071,31),(154591,106),(524287,124)]) else 
  if tag=1229 then some (quoteOffer s 1048573 76310809 0 2 0 [(751,50),(26407,23),(131071,73),(154591,247),(524287,19)]) else none
private def state249 : State := follow initial [151,751,2927,3301,4831,8191,26407]
private def pick249 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1230 then some (quoteOffer s 524287 3971645 0 2 0 [(8191,16),(154591,13),(524287,16)]) else none
private def state250 : State := follow initial [151,751,2927,3301,6007,8191,16381,26407]
private def state251 : State := follow initial [151,751,2927,3301]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3462 then some (quoteOffer s 524287 44790973 0 2 0 [(751,30),(16381,6),(131071,43),(154591,145),(524287,171)]) else none
private def state252 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,154591,786271]
private def state253 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,154591,1048447]
private def pick253 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1346 then some (quoteOffer s 11725663 193253493 0 4 0 [(61,49),(6007,32),(24571,13),(26407,115),(4194271,47)]) else none
private def state254 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,154591,1236727]
private def pick254 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3918 then some (quoteOffer s 7995391 550036477 0 2 0 [(6007,45),(26407,163),(4194271,66),(7995391,138)]) else none
private def state255 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,499711]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1840 then some (quoteOffer s 13520383 258260401 0 2 0 [(4831,9),(6007,21),(131071,16),(499711,17),(524287,62)]) else 
  if tag=3523 then some (quoteOffer s 16777183 454035309 0 2 0 [(4831,16),(6007,37),(131071,28),(499711,29),(13520383,17)]) else none
private def state256 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,524221,524287,4194271,13520383]
private def state257 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,524221,524287,4194271]
private def pick257 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=257 then some (quoteOffer s 33554167 242558663 0 2 0 [(61,13),(4831,9),(6007,20),(24571,8),(26407,10)]) else none
private def state258 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,524221]
private def pick258 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=757 then some (quoteOffer s 13520383 99174641 0 2 0 [(61,13),(6007,9),(24571,5),(131071,6),(524287,24)]) else 
  if tag=738 then some (quoteOffer s 4194271 44975637 0 16 0 [(61,181),(4831,59),(6007,55),(26407,107),(4194271,43)]) else 
  if tag=2782 then some (quoteOffer s 13520383 728671453 0 2 0 [(61,92),(4831,27),(6007,60),(24571,31),(131071,44),(524287,174),(13520383,27)]) else 
  if tag=291 then some (quoteOffer s 16777183 564340005 0 2 0 [(4831,20),(6007,46),(24571,5),(131071,34),(13520383,21)]) else 
  if tag=3976 then some (quoteOffer s 16777183 552907041 0 2 0 [(4831,20),(6007,45),(24571,5),(131071,33),(7995391,9),(13520383,21)]) else none
private def state259 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,524287,786271,1048573]
private def state260 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071]
private def pick260 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3995 then some (quoteOffer s 786271 13058945 0 2 0 [(61,13),(4831,10),(8191,50),(131071,13),(524287,50)]) else 
  if tag=410 then some (quoteOffer s 4194271 38495085 0 2 0 [(61,20),(4831,7),(6007,7),(26407,12),(524287,10)]) else 
  if tag=2679 then some (quoteOffer s 2357527 58943061 0 2 0 [(61,30),(4831,9),(6007,9),(26407,18),(131071,57)]) else 
  if tag=1718 then some (quoteOffer s 4194271 99915881 0 16 0 [(61,400),(4831,109),(6007,119),(26407,237),(524287,191),(4194271,96)]) else 
  if tag=2529 then some (quoteOffer s 13520383 173667129 0 2 0 [(4831,6),(6007,15),(499711,11),(4194271,21)]) else 
  if tag=3817 then some (quoteOffer s 33554167 255814507 0 2 0 [(4831,9),(6007,21),(499711,16),(13520383,10)]) else 
  if tag=2684 then some (quoteOffer s 33554167 1896322573 0 2 0 [(4831,66),(6007,155),(499711,119),(786271,5),(13520383,71),(33554167,8)]) else none
private def state261 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,154591,262111,524221,524287]
private def pick261 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2224 then some (quoteOffer s 2473453 95300393 0 2 0 [(61,48),(6007,15),(26407,29),(524287,23)]) else 
  if tag=216 then some (quoteOffer s 13520383 102501893 0 2 0 [(61,13),(6007,9),(24571,5),(524287,25)]) else none
private def state262 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,154591,262111]
private def pick262 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1858 then some (quoteOffer s 2473453 36474983 0 2 0 [(61,19),(6007,6),(26407,11),(524287,9)]) else 
  if tag=1419 then some (quoteOffer s 16777183 577201125 0 2 0 [(6007,47),(499711,37),(13520383,22)]) else 
  if tag=3806 then some (quoteOffer s 16777183 580262137 0 2 0 [(6007,48),(499711,37),(13520383,22)]) else none
private def state263 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407]
private def pick263 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3472 then some (quoteOffer s 524287 3480471 0 2 0 [(8191,14),(24571,18),(154591,12)]) else 
  if tag=2543 then some (quoteOffer s 524287 8897513 0 256 0 [(8191,4346),(24571,5794),(154591,3684)]) else 
  if tag=3644 then some (quoteOffer s 786271 9880849 0 2 0 [(61,5),(8191,38),(154591,32),(524287,38)]) else none
private def state264 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,31231,131071]
private def pick264 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=874 then some (quoteOffer s 524287 29134765 0 2 0 [(8191,112),(24571,149),(131071,28),(154591,95)]) else 
  if tag=3209 then some (quoteOffer s 1048447 14528317 0 2 0 [(131071,14),(154591,47),(524287,56)]) else 
  if tag=4051 then some (quoteOffer s 1048573 17571985 0 2 0 [(131071,17),(154591,57),(524287,5),(1048447,34)]) else 
  if tag=614 then some (quoteOffer s 1048573 66684649 0 2 0 [(6007,6),(131071,64),(154591,216),(1048447,128)]) else none
private def state265 : State := follow initial [151,751,3301,4831,6007,6143,8191,26407,31231,131071,154591,262111]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3483 then some (quoteOffer s 524287 15927061 0 2 0 [(6143,41),(26407,5),(131071,16),(154591,52)]) else 
  if tag=2917 then some (quoteOffer s 1048573 17695793 0 2 0 [(6143,46),(26407,6),(131071,17),(154591,58),(524287,5)]) else none
private def state266 : State := follow initial [151,751,3301,4831,6007,6143,8191,26407]
private def pick266 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1196 then some (quoteOffer s 154591 9259465 524286 2 0 [(61,75),(6143,24),(8191,142),(131071,9),(154591,30)]) else 
  if tag=1151 then some (quoteOffer s 524287 9596937 0 4 0 [(6143,49),(8191,74),(131071,19),(154591,63),(524287,74)]) else none
private def state267 : State := follow initial [151,751,3301,4831,6007,6143]
private def pick267 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=579 then some (quoteOffer s 154591 2975129 524286 2 0 [(8191,46),(24571,16)]) else 
  if tag=2465 then some (quoteOffer s 262111 12763273 524286 2 0 [(8191,49),(24571,65),(154591,42)]) else 
  if tag=2285 then some (quoteOffer s 524287 9712489 0 2 0 [(24571,50),(154591,32),(524287,38)]) else none
private def state268 : State := follow initial [151,751,3301,4831,6007,8191,9661,16381]
private def pick268 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2074 then some (quoteOffer s 393143 4820077 524286 2 26 [(6007,8),(9661,6),(26407,5),(131071,5)]) else none
private def state269 : State := follow initial [151,751,3301,4831,6143,8191,9661]
private def pick269 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1265 then some (quoteOffer s 131071 10781281 524286 2 0 [(751,8),(8191,165),(24571,55),(131071,11)]) else none
private def state270 : State := follow initial [151,751,3301,4831]
private def state271 : State := follow initial [151,751,4831]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=78 then some (quoteOffer s 9011 49583 0 2 0 [(61,8),(127,6),(4831,21),(8191,13)]) else 
  if tag=1944 then some (quoteOffer s 8191 128633 0 2 6 [(13,5),(61,23),(127,11),(4831,54),(8191,32)]) else 
  if tag=273 then some (quoteOffer s 9661 63897 0 2 0 [(61,11),(127,7),(6143,11),(8191,16)]) else 
  if tag=1561 then some (quoteOffer s 9661 156533 131070 2 0 [(61,29),(127,13),(6143,26),(8191,39)]) else none
private def state272 : State := follow initial [151,751]
private def pick272 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15308 then some (quoteOffer s 7247 30339 8190 2 7 [(751,7)]) else 
  if tag=794 then some (quoteOffer s 8191 68443 0 4 0 [(61,18),(3301,21),(6143,23),(8191,34)]) else 
  if tag=2687 then some (quoteOffer s 16381 212517 131070 2 0 [(61,28),(3301,33),(6143,35)]) else none
private def state273 : State := follow initial [151,761,1663,4831,8191]
private def pick273 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=777 then some (quoteOffer s 185683 1140977 524286 4 0 [(47,17),(61,19),(1663,13),(8191,35)]) else 
  if tag=3871 then some (quoteOffer s 770047 41099101 0 2 0 [(761,17),(1663,49),(8191,157),(524287,157)]) else 
  if tag=2023 then some (quoteOffer s 183487 2451905 524286 2 0 [(8191,38),(183487,27)]) else 
  if tag=1534 then some (quoteOffer s 185683 2445865 524286 2 0 [(47,20),(1663,12),(8191,38)]) else none
private def state274 : State := follow initial [151,761,1951]
private def state275 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,194911,312643]
private def state276 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,194911,366787,524287]
private def pick276 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4058 then some (quoteOffer s 11737183 209262557 0 16 0 [(1663,123),(194911,269),(524287,400),(4194271,200)]) else 
  if tag=1632 then some (quoteOffer s 4194271 136532625 0 2 0 [(194911,22),(366787,47),(524287,33),(4194271,17)]) else none
private def state277 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,194911]
private def pick277 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3887 then some (quoteOffer s 1048447 16879293 0 2 0 [(1663,20),(1951,17),(131071,17),(524287,65)]) else 
  if tag=488 then some (quoteOffer s 770047 6731161 0 2 0 [(1663,8),(1951,7),(8191,26),(131071,7)]) else 
  if tag=3435 then some (quoteOffer s 1048573 10565943 0 2 0 [(1663,13),(1951,11),(131071,11),(1048447,21)]) else 
  if tag=2009 then some (quoteOffer s 2096893 16082785 0 2 0 [(1663,19),(1951,17),(131071,16)]) else 
  if tag=69 then some (quoteOffer s 1048573 84743509 0 2 0 [(1663,100),(1951,85),(131071,81),(194911,14),(1048447,162)]) else 
  if tag=2201 then some (quoteOffer s 4194271 91809629 0 2 0 [(1663,7),(194911,15),(524287,22),(4194271,11)]) else none
private def state278 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,249727,262111,524221]
private def pick278 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=835 then some (quoteOffer s 16777183 559615665 0 2 0 [(47,14),(1663,42),(6091,18),(9661,10),(131071,34),(249727,18)]) else none
private def state279 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,249727,262111]
private def state280 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,249727,312643,524287,1048447]
private def state281 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,262111]
private def pick281 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3529 then some (quoteOffer s 770047 13212461 0 2 0 [(47,23),(1663,16),(1951,14),(6091,24),(131071,13),(524287,51)]) else 
  if tag=1304 then some (quoteOffer s 1048573 19289609 0 2 0 [(47,33),(1663,23),(1951,20),(6091,35),(131071,19),(524287,5)]) else 
  if tag=1722 then some (quoteOffer s 770047 16819877 0 2 0 [(1663,20),(1951,17),(6091,6),(131071,17),(524287,65)]) else 
  if tag=162 then some (quoteOffer s 2290213 31029669 0 2 0 [(1663,37),(1951,32),(131071,30)]) else 
  if tag=1937 then some (quoteOffer s 3405823 63867705 0 2 0 [(6091,21),(131071,61),(366787,22),(524287,16)]) else none
private def state282 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661]
private def pick282 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10909 then some (quoteOffer s 262111 3297837 524286 4 0 [(47,63),(1663,22),(1951,23),(6091,12),(8191,26)]) else 
  if tag=13257 then some (quoteOffer s 312643 4155209 524286 2 0 [(47,22),(1663,5),(6091,8),(8191,16)]) else 
  if tag=1810 then some (quoteOffer s 524287 8105345 0 2 0 [(47,43),(1663,10),(1951,9),(6091,15),(8191,31),(131071,8),(524287,31)]) else 
  if tag=4937 then some (quoteOffer s 1048447 13638617 0 2 0 [(47,24),(1663,17),(6091,25),(131071,14),(524287,53)]) else 
  if tag=2185 then some (quoteOffer s 524287 10792133 0 2 0 [(1951,11),(8191,42),(131071,11),(312643,18),(524287,42)]) else 
  if tag=14528 then some (quoteOffer s 524287 8607737 0 2 0 [(47,45),(1663,11),(8191,33),(524287,33)]) else 
  if tag=2967 then some (quoteOffer s 524287 37165645 0 2 0 [(8191,142),(194911,6),(312643,60),(524287,142)]) else 
  if tag=16173 then some (quoteOffer s 1048573 16286937 0 2 0 [(47,28),(1663,20),(6091,30),(131071,16),(1048447,32)]) else 
  if tag=9831 then some (quoteOffer s 1048573 60633013 0 2 0 [(47,99),(1663,72),(6091,114),(131071,58),(1048447,116)]) else none
private def state283 : State := follow initial [151,1523]
private def pick283 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1895 then some (quoteOffer s 1951 16203 8190 4 0 [(13,11),(61,11),(151,27),(1523,22)]) else 
  if tag=1823 then some (quoteOffer s 131071 1406033 524286 4 0 [(47,22),(1663,15),(4831,73),(6091,58),(8191,43),(15607,23)]) else 
  if tag=749 then some (quoteOffer s 131071 663779 524286 2 0 [(47,5),(1663,5),(1951,11),(4831,18),(6091,14)]) else none
private def state284 : State := follow initial [151]
private def pick284 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3718 then some (quoteOffer s 1951 13429 8190 16 92 [(13,67),(61,56),(127,65),(151,89)]) else 
  if tag=2604 then some (quoteOffer s 1951 35889 8190 256 4206 [(47,742),(61,2075),(127,555),(151,3805)]) else 
  if tag=1022 then some (quoteOffer s 3301 17097 8190 2 12 [(151,15),(1951,5)]) else 
  if tag=990 then some (quoteOffer s 3301 35681 8190 2 24 [(151,30),(1951,10),(3301,6)]) else 
  if tag=2804 then some (quoteOffer s 6143 60097 8190 2 7 [(47,7),(1951,16),(4831,25)]) else 
  if tag=2429 then some (quoteOffer s 1360207 11925305 0 16 0 [(61,49),(127,76),(151,33),(563,47),(1663,151),(131071,91)]) else 
  if tag=4047 then some (quoteOffer s 8191 46133 0 2 0 [(1951,12),(4831,20),(6143,8),(8191,12)]) else none
private def state285 : State := follow initial [191,487,607,15583,524287,770047]
private def state286 : State := follow initial [191,487,607,15583,524287]
private def state287 : State := follow initial [191,487,607,15583]
private def state288 : State := follow initial [191,487,607,19423,131071,155383]
private def state289 : State := follow initial [191,487,607,19423,131071,388111,524287,625663]
private def state290 : State := follow initial [191,487,607,19423,131071,388111,524287,770047,776221]
private def state291 : State := follow initial [191,487,607,19423,131071,388111,524287]
private def pick291 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2943 then some (quoteOffer s 810367 56142853 0 2 0 [(13,36),(487,34),(19423,6),(131071,54),(388111,73),(524287,215)]) else 
  if tag=3337 then some (quoteOffer s 1048573 14124783 0 2 0 [(13,9),(487,9),(131071,14),(388111,19)]) else none
private def state292 : State := follow initial [191,487,607,19423,131071]
private def pick292 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=533 then some (quoteOffer s 810367 6226753 0 16 0 [(13,82),(47,59),(127,57),(191,74),(131071,48),(524287,191)]) else none
private def state293 : State := follow initial [191,487,607,19423,155383]
private def pick293 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=273 then some (quoteOffer s 770047 4725887 0 256 0 [(13,1699),(47,797),(127,693),(191,872),(487,1287),(524287,2308)]) else none
private def state294 : State := follow initial [191,487,751,6007,8191,15583,39727,524287,1048447,1048573,1994623,2096893]
private def state295 : State := follow initial [191,487,751,6007,8191,15583]
private def pick295 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=1141 then some (quoteOffer s 188707 1193787 524286 16 0 [(13,56),(19,40),(127,58),(191,50),(8191,146),(15583,48)]) else 
  if tag=20077 then some (quoteOffer s 388111 1775651 524286 2 0 [(13,10),(6007,6),(8191,7),(15583,8)]) else 
  if tag=31235 then some (quoteOffer s 524221 2137681 524286 2 0 [(13,7),(19,5),(191,5),(6007,8),(15583,5)]) else 
  if tag=3981 then some (quoteOffer s 405157 1804473 524286 2 0 [(13,6),(6007,6),(8191,7),(388111,10)]) else 
  if tag=13821 then some (quoteOffer s 405157 4432481 524286 4 0 [(19,25),(191,20),(6007,14),(131071,9),(262111,68)]) else 
  if tag=1421 then some (quoteOffer s 524221 2380343 524286 16 0 [(13,59),(19,47),(191,41),(6007,64),(15583,39)]) else 
  if tag=9018 then some (quoteOffer s 405157 1830423 524286 2 0 [(19,5),(6007,5),(8191,7),(388111,10)]) else 
  if tag=4050 then some (quoteOffer s 524287 2811357 0 2 0 [(13,8),(19,7),(6007,11),(15583,6),(388111,15),(524287,11)]) else 
  if tag=10129 then some (quoteOffer s 524287 3246635 0 16 0 [(13,71),(19,57),(6007,96),(15583,53),(388111,134),(524287,100)]) else none
private def state296 : State := follow initial [191,487,751,6007,8191,16381,50647,131071,388111,524287,776221,16777183]
private def state297 : State := follow initial [191,487,751,6007,8191,16381,50647,131071,388111]
private def pick297 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2962 then some (quoteOffer s 39845887 526882253 0 2 0 [(19,10),(6007,43),(16381,7),(131071,32),(776221,22)]) else 
  if tag=3966 then some (quoteOffer s 4294646 927643969 0 2 0 [(19,94),(6007,76),(16381,111),(388111,19),(4194271,111)]) else none
private def state298 : State := follow initial [191,487,751,6007,8191,16381,50647]
private def pick298 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3009 then some (quoteOffer s 7374127 68623545 0 2 0 [(19,11),(127,5),(191,8),(6007,7),(16381,9),(524287,17)]) else none
private def state299 : State := follow initial [191,487,751,6007,8191,16381]
private def pick299 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3986 then some (quoteOffer s 202591 1559283 524286 16 0 [(13,59),(19,59),(127,83),(191,84),(487,51),(6007,40),(16381,41)]) else 
  if tag=3384 then some (quoteOffer s 202591 1737711 524286 2 0 [(19,6),(127,9),(191,9),(16381,6)]) else 
  if tag=2830 then some (quoteOffer s 24412447 887849029 0 2 0 [(19,90),(127,30),(487,7),(6007,73),(16381,106),(4194271,106)]) else none
private def state300 : State := follow initial [191,487,751,8191,9931,15583,19861,28537,131071]
private def state301 : State := follow initial [191,487,751,8191]
private def pick301 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2638 then some (quoteOffer s 524287 7417841 0 2 0 [(8191,29),(15583,15),(28537,33),(524287,29)]) else none
private def state302 : State := follow initial [191,487,751]
private def state303 : State := follow initial [191,607,751,1663,8191,16381,499711,573763]
private def state304 : State := follow initial [191,607,751,1663,8191,16381,524287,573763,7995391]
private def pick304 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2921 then some (quoteOffer s 2147483647 36701916225 0 2 0 [(127,35),(607,32),(1663,14),(16381,13),(524287,27),(7995391,9)]) else 
  if tag=3461 then some (quoteOffer s 318184543 3084965641 2147483646 4 0 [(607,26),(524287,14),(255852511,49)]) else none
private def state305 : State := follow initial [191,607,751,1663,8191,16381,524287,573763,16777183]
private def state306 : State := follow initial [191,607,751,1663,8191,16381,524287,573763]
private def pick306 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=195 then some (quoteOffer s 33548287 511908853 0 2 0 [(61,11),(127,23),(607,8),(1663,38),(16381,15),(573763,28)]) else none
private def state307 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1270531,7995391,66572383]
private def state308 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1270531,7995391,157878271,255852511,511705021,650511871]
private def state309 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1270531]
private def pick309 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=28478 then some (quoteOffer s 463150711 5217729029 2147483646 2 0 [(127,5),(607,17),(751,14),(1048573,10),(1270531,33),(255852511,41)]) else 
  if tag=4465 then some (quoteOffer s 463150711 2405501917 2147483646 2 0 [(1048573,5),(1270531,15),(255852511,19)]) else 
  if tag=22419 then some (quoteOffer s 1023410041 8932590637 2147483646 4 0 [(127,17),(751,46),(1048573,34),(318184543,29),(650511871,55)]) else 
  if tag=6774 then some (quoteOffer s 1301023741 5171592367 2147483646 16 0 [(127,39),(751,106),(1048573,78),(318184543,66)]) else none
private def state310 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1689607,6152191]
private def state311 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1854991,6152191,7995391,14839927]
private def state312 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1854991,6152191]
private def pick312 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3103 then some (quoteOffer s 31981567 157741093 0 2 0 [(61,5),(127,6),(1663,12),(16381,19),(6152191,13)]) else 
  if tag=1074 then some (quoteOffer s 33548287 223830043 0 16 0 [(61,46),(127,68),(1663,132),(16381,54),(6152191,146)]) else 
  if tag=2168 then some (quoteOffer s 31981567 365567457 0 2 0 [(127,11),(1663,27),(16381,44),(6152191,30)]) else 
  if tag=724 then some (quoteOffer s 33548287 555691421 0 2 0 [(127,17),(1663,41),(16381,17),(6152191,46)]) else 
  if tag=1146 then some (quoteOffer s 33548287 549498593 0 2 0 [(61,18),(127,18),(1663,41),(6152191,45)]) else none
private def state313 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573]
private def pick313 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=658 then some (quoteOffer s 6758431 43017627 0 2 0 [(61,22),(191,12),(607,12),(1663,6),(16381,6)]) else 
  if tag=2362 then some (quoteOffer s 12984703 184253621 0 2 0 [(61,24),(127,7),(1663,14),(16381,22),(1854991,50)]) else 
  if tag=3523 then some (quoteOffer s 7419967 62869667 0 2 0 [(61,32),(127,6),(607,5),(751,6),(16381,9)]) else 
  if tag=2554 then some (quoteOffer s 7419967 506656981 0 2 0 [(61,254),(127,24),(191,9),(607,34),(16381,78),(6152191,42)]) else none
private def state314 : State := follow initial [191,607,751,1663,8191,16381]
private def pick314 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3928 then some (quoteOffer s 1854991 42473521 0 4 0 [(61,43),(127,24),(191,23),(607,23),(751,56),(1663,100),(16381,11),(524287,21)]) else 
  if tag=1752 then some (quoteOffer s 2541061 32833067 0 2 0 [(61,17),(751,22),(524287,8)]) else 
  if tag=1354 then some (quoteOffer s 1854991 27870809 0 2 0 [(61,14),(191,8),(607,8),(751,19),(524287,7)]) else 
  if tag=1025 then some (quoteOffer s 3405823 53553841 0 2 0 [(61,27),(127,15),(751,35),(1663,18),(16381,7),(524287,13),(1854991,15)]) else 
  if tag=3207 then some (quoteOffer s 6152191 71730669 0 2 0 [(61,36),(607,6),(1663,9),(16381,10),(3104887,47)]) else 
  if tag=643 then some (quoteOffer s 6152191 42519907 0 256 0 [(61,2723),(16381,649),(524287,1298),(1854991,1468)]) else 
  if tag=3237 then some (quoteOffer s 6152191 51214957 0 16 0 [(61,205),(127,41),(607,34),(751,41),(16381,50),(524287,98)]) else 
  if tag=3852 then some (quoteOffer s 3405823 68517461 0 2 0 [(61,35),(127,7),(751,45),(16381,9),(524287,17),(1854991,19)]) else 
  if tag=3419 then some (quoteOffer s 7995391 66620273 0 2 0 [(61,9),(607,6),(16381,9),(524287,16),(6152191,6)]) else 
  if tag=2234 then some (quoteOffer s 6209773 440297989 0 2 0 [(61,221),(607,29),(16381,69),(6152191,36)]) else 
  if tag=2123 then some (quoteOffer s 6209773 146260457 0 2 0 [(61,74),(607,11),(16381,22)]) else 
  if tag=3475 then some (quoteOffer s 7995391 520100845 0 4 0 [(127,34),(607,50),(16381,161),(524287,249),(6152191,85),(7995391,261)]) else 
  if tag=2867 then some (quoteOffer s 7995391 232700273 0 2 0 [(61,34),(607,16),(16381,36),(6152191,19)]) else none
private def state315 : State := follow initial [191,607,751,1663,8191,19423,131071,262111,573763,7995391,64600897]
private def state316 : State := follow initial [191,607,751,1663,8191,19423,131071,262111,573763,7995391]
private def pick316 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=512 then some (quoteOffer s 73441663 3524667365 2147483646 2 0 [(127,15),(19423,31),(7995391,56)]) else 
  if tag=3449 then some (quoteOffer s 73441663 3015441125 2147483646 2 0 [(127,13),(19423,27),(7995391,48),(67108351,23)]) else none
private def state317 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,499711,1048447,6152191,63963007]
private def state318 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,499711,1048447,6152191]
private def state319 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,4194271,33554167]
private def pick319 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3962 then some (quoteOffer s 198712831 2507006927 2147483646 2 0 [(61,6),(751,7),(1663,5),(19423,16),(388111,13),(524287,5),(33554167,10)]) else 
  if tag=52 then some (quoteOffer s 636452863 7422801821 2147483646 2 0 [(61,20),(388111,38),(524287,10),(33554167,28)]) else 
  if tag=907 then some (quoteOffer s 609469543 7324066697 2147483646 256 0 [(61,2493),(751,2381),(19423,5892),(524287,1173),(33554167,3493)]) else 
  if tag=31 then some (quoteOffer s 636452863 9516219637 2147483646 2 0 [(61,26),(751,25),(524287,12),(1048447,5),(33554167,36)]) else 
  if tag=2391 then some (quoteOffer s 1023408223 35110862869 2147483646 2 0 [(61,69),(751,90),(1663,11),(524287,11),(1048447,17),(33554167,131)]) else none
private def state320 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191,16777183,31981567]
private def pick320 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1770 then some (quoteOffer s 67108351 2600629029 2147483646 2 0 [(19423,17),(388111,53),(6152191,53)]) else 
  if tag=1297 then some (quoteOffer s 8588877823 280858137537 0 2 0 [(1663,11),(19423,8),(131071,17),(388111,89),(1048447,10),(31981567,6)]) else none
private def state321 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191,16777183,49217527,54493183]
private def state322 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191,16777183,49217527,64600897,67108351]
private def state323 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191]
private def pick323 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15088 then some (quoteOffer s 64600897 3869108209 2147483646 2 0 [(61,32),(1663,5),(19423,25),(131071,231),(388111,78),(6152191,79)]) else 
  if tag=5190 then some (quoteOffer s 54493183 2655850129 2147483646 2 0 [(1663,76),(19423,89),(131071,159),(388111,54),(6152191,54)]) else 
  if tag=7295 then some (quoteOffer s 54493183 2368812457 2147483646 2 0 [(61,19),(1663,68),(19423,79),(131071,142),(388111,48),(524287,5),(49217527,97)]) else 
  if tag=7967 then some (quoteOffer s 67108351 915774403 0 2 0 [(61,8),(19423,6),(131071,8),(388111,19),(6152191,19)]) else 
  if tag=3376 then some (quoteOffer s 67108351 773359693 0 2 0 [(61,7),(131071,7),(388111,16),(6152191,16)]) else 
  if tag=8999 then some (quoteOffer s 98435053 1491949473 0 4 0 [(19423,19),(388111,61),(67108351,23)]) else 
  if tag=13819 then some (quoteOffer s 196870111 1389969721 0 2 0 [(19423,9),(388111,28),(67108351,11)]) else 
  if tag=412 then some (quoteOffer s 98435053 1267714261 0 2 0 [(61,10),(19423,8),(131071,10),(388111,26)]) else 
  if tag=9392 then some (quoteOffer s 196870111 2922066285 2147483646 2 0 [(19423,19),(388111,59),(67108351,22)]) else 
  if tag=3743 then some (quoteOffer s 196870111 3375796033 2147483646 2 0 [(61,7),(19423,22),(388111,68),(67108351,26)]) else 
  if tag=2033 then some (quoteOffer s 98435053 1501647659 0 4 0 [(19423,19),(388111,61),(67108351,23)]) else none
private def state324 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,7995391,15990781,16777183,54493183]
private def state325 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,7995391]
private def pick325 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2975 then some (quoteOffer s 159860863 10877373649 2147483646 2 0 [(751,28),(19423,69),(388111,219),(1048447,6),(67108351,82)]) else 
  if tag=1806 then some (quoteOffer s 794851327 45744981685 2147483646 2 0 [(751,117),(388111,15),(1048447,22),(64600897,89)]) else 
  if tag=2052 then some (quoteOffer s 794851327 13517593433 2147483646 2 0 [(751,35),(1048447,7),(64600897,27)]) else none
private def state326 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447]
private def pick326 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2676 then some (quoteOffer s 16777183 178115423 0 2 0 [(61,23),(1663,14),(19423,6),(131071,11)]) else 
  if tag=3287 then some (quoteOffer s 67108351 10392783649 2147483646 2 0 [(19423,66),(388111,210),(1048447,5),(67108351,78)]) else none
private def state327 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,33554167,108973063]
private def pick327 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=759 then some (quoteOffer s 1073733343 5222453229 2147483646 2 0 [(61,11),(751,14),(1048573,10)]) else 
  if tag=1503 then some (quoteOffer s 1574961151 6764242317 2147483646 16 0 [(61,106),(388111,36),(1048573,101)]) else 
  if tag=1753 then some (quoteOffer s 1073733343 38330390701 2147483646 2 0 [(61,75),(751,98),(1048573,72),(108973063,11)]) else 
  if tag=443 then some (quoteOffer s 1073733343 12076520517 2147483646 2 0 [(61,24),(751,31),(388111,8),(1048573,23)]) else 
  if tag=1049 then some (quoteOffer s 1574961151 15361089461 2147483646 16 0 [(61,241),(388111,85),(1048573,229),(108973063,36)]) else none
private def state328 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,33554167,159860863]
private def pick328 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1195 then some (quoteOffer s 1272750343 15056259025 2147483646 2 0 [(61,30),(8191,8),(1048573,29)]) else 
  if tag=3630 then some (quoteOffer s 794851327 4367212849 2147483646 2 0 [(61,9),(1048573,9),(33554167,17)]) else 
  if tag=1162 then some (quoteOffer s 794851327 4207399015 2147483646 2 0 [(61,9),(8191,7),(19423,7),(1048573,8),(33554167,16)]) else 
  if tag=3935 then some (quoteOffer s 794851327 10307585737 2147483646 2 0 [(61,21),(8191,6),(1048573,20),(33554167,39)]) else none
private def state329 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,33554167]
private def pick329 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5144 then some (quoteOffer s 511703623 2489126925 2147483646 2 0 [(61,6),(751,7),(1663,5),(19423,16),(388111,13),(1048573,5),(33554167,10)]) else 
  if tag=9742 then some (quoteOffer s 511703623 2550363399 2147483646 2 0 [(751,7),(8191,5),(19423,17),(388111,13),(33554167,10)]) else 
  if tag=10093 then some (quoteOffer s 1073733343 4694113785 2147483646 2 0 [(61,10),(751,12),(8191,8),(19423,8),(1048573,9)]) else 
  if tag=5747 then some (quoteOffer s 636452863 4225517639 2147483646 2 0 [(61,9),(751,11),(1048573,8),(33554167,16)]) else 
  if tag=13739 then some (quoteOffer s 636452863 9301596593 2147483646 2 0 [(8191,15),(19423,15),(1048573,18),(33554167,35)]) else 
  if tag=2998 then some (quoteOffer s 1073733343 5755311205 2147483646 2 0 [(61,12),(751,15),(1048573,11)]) else 
  if tag=11339 then some (quoteOffer s 1073733343 10540211745 2147483646 2 0 [(61,21),(751,27),(8191,18),(19423,16),(1048573,20)]) else 
  if tag=6916 then some (quoteOffer s 1073733343 13291747681 2147483646 2 0 [(61,26),(751,34),(8191,7),(1048573,25)]) else none
private def state330 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,49211527]
private def pick330 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1645 then some (quoteOffer s 636452863 9998489365 2147483646 2 0 [(61,20),(388111,51),(1048573,19)]) else none
private def state331 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271]
private def pick331 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1626 then some (quoteOffer s 93820927 1453407589 0 2 0 [(61,6),(19423,10),(388111,30),(1048573,6)]) else 
  if tag=1882 then some (quoteOffer s 636452863 4311894435 2147483646 16 0 [(8191,55),(19423,55),(388111,174),(1048573,65)]) else 
  if tag=20 then some (quoteOffer s 636452863 5669049349 2147483646 256 0 [(751,1843),(8191,1141),(19423,1141),(1048573,1352)]) else none
private def state332 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,6152191,12984703]
private def pick332 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2621 then some (quoteOffer s 196870111 2908537549 2147483646 2 0 [(8191,5),(19423,19),(388111,59),(1048573,6),(67108351,22)]) else 
  if tag=3376 then some (quoteOffer s 636452863 9407367337 2147483646 2 0 [(8191,15),(19423,15),(388111,48),(1048573,18)]) else none
private def state333 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573]
private def pick333 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13931 then some (quoteOffer s 12984703 140699995 0 2 0 [(61,18),(751,6),(1663,11),(8191,6),(19423,5),(131071,9)]) else 
  if tag=10914 then some (quoteOffer s 49217527 657088709 0 16 0 [(61,42),(1663,386),(8191,97),(19423,132),(131071,314),(388111,106),(6152191,107)]) else 
  if tag=3089 then some (quoteOffer s 15990781 502446877 0 2 0 [(751,20),(1663,37),(8191,22),(19423,13),(131071,30),(388111,11),(7995391,8)]) else 
  if tag=9394 then some (quoteOffer s 54493183 827431073 0 2 0 [(751,11),(1663,33),(8191,13),(19423,20),(131071,50),(388111,17)]) else 
  if tag=15570 then some (quoteOffer s 64600897 884162009 0 2 0 [(1663,17),(8191,17),(19423,6),(131071,53),(388111,18),(6152191,18)]) else 
  if tag=5504 then some (quoteOffer s 64600897 788711953 0 2 0 [(61,7),(1663,15),(8191,15),(19423,5),(131071,48),(388111,16),(49217527,33)]) else 
  if tag=6099 then some (quoteOffer s 98435053 1495214319 0 4 0 [(19423,19),(388111,61),(67108351,23)]) else none
private def state334 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887,3405823,4194271,6152191,7995391]
private def pick334 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1012 then some (quoteOffer s 98435053 4901073893 2147483646 2 0 [(8191,8),(19423,31),(7995391,77)]) else none
private def state335 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887,3405823,4194271,6209773,7995391]
private def pick335 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=212 then some (quoteOffer s 636452863 4792946735 2147483646 16 0 [(751,98),(8191,61),(19423,61),(33554167,143)]) else none
private def state336 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887,3405823,4194271]
private def pick336 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3019 then some (quoteOffer s 7995391 104204291 0 4 0 [(61,27),(751,9),(8191,9),(524287,50),(4194271,25)]) else 
  if tag=3649 then some (quoteOffer s 16777183 361471313 0 2 0 [(61,46),(4194271,44),(6152191,30)]) else 
  if tag=733 then some (quoteOffer s 98435053 23620335673 2147483646 2 0 [(61,68),(8191,41),(19423,149),(524287,26),(33554167,88)]) else none
private def state337 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887]
private def pick337 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3384 then some (quoteOffer s 6152191 87346145 0 2 0 [(61,44),(1663,12),(131071,6),(524287,21),(3104887,57)]) else 
  if tag=2331 then some (quoteOffer s 6209773 64279575 0 4 0 [(61,65),(524287,31)]) else 
  if tag=2360 then some (quoteOffer s 6209773 118085377 0 2 0 [(61,60),(751,5),(1663,16),(8191,5),(524287,29),(4194271,15)]) else 
  if tag=410 then some (quoteOffer s 6209773 520330525 0 4 0 [(61,521),(751,50),(8191,36),(131071,63),(524287,249)]) else 
  if tag=2279 then some (quoteOffer s 7995391 77680111 0 2 0 [(61,14),(1663,10),(524287,19),(4194271,10),(6152191,7)]) else 
  if tag=13 then some (quoteOffer s 7995391 77453401 0 2 0 [(61,14),(1663,10),(524287,19),(4194271,10)]) else 
  if tag=2255 then some (quoteOffer s 6209773 135062985 0 2 0 [(61,68),(1663,18),(19423,5),(131071,9),(524287,33),(6152191,11)]) else 
  if tag=1107 then some (quoteOffer s 7995391 267825785 0 2 0 [(61,34),(131071,16),(524287,64),(6152191,22)]) else 
  if tag=1263 then some (quoteOffer s 12984703 678165457 0 2 0 [(61,85),(1663,50),(8191,13),(19423,17),(524287,162),(4194271,81),(6152191,56)]) else 
  if tag=2381 then some (quoteOffer s 7995391 717132805 0 2 0 [(19423,5),(131071,43),(524287,171),(6152191,59),(7995391,180)]) else 
  if tag=365 then some (quoteOffer s 15990781 102600845 0 2 0 [(1663,8),(524287,25),(4194271,13),(6152191,9)]) else 
  if tag=2441 then some (quoteOffer s 15990781 102205707 0 2 0 [(751,5),(1663,8),(8191,5),(524287,25),(4194271,13)]) else 
  if tag=2907 then some (quoteOffer s 16777183 174806895 0 2 0 [(1663,13),(19423,6),(4194271,21),(6152191,15)]) else 
  if tag=693 then some (quoteOffer s 15990781 244405905 0 2 0 [(1663,18),(8191,5),(19423,8),(524287,59),(4194271,30),(6152191,20)]) else 
  if tag=250 then some (quoteOffer s 15990781 243285641 0 2 0 [(751,10),(1663,18),(8191,11),(19423,8),(524287,59),(4194271,30)]) else 
  if tag=675 then some (quoteOffer s 16777183 1443279913 0 2 0 [(1663,106),(8191,27),(19423,36),(4194271,173),(6152191,118)]) else 
  if tag=3906 then some (quoteOffer s 33554167 236379825 0 2 0 [(1663,18),(8191,5),(19423,8),(6152191,20)]) else 
  if tag=172 then some (quoteOffer s 33554167 2249652193 2147483646 2 0 [(1663,166),(8191,42),(19423,57),(6152191,183)]) else 
  if tag=1166 then some (quoteOffer s 33554167 573819649 0 2 0 [(1663,43),(8191,11),(19423,15),(6152191,47),(7995391,9)]) else none
private def state338 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893,4194271,6152191]
private def state339 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893,4194271,7995391,33554167,54493183]
private def pick339 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=944 then some (quoteOffer s 636452863 8152170065 2147483646 2 0 [(751,21),(33554167,31),(511705021,32)]) else 
  if tag=4021 then some (quoteOffer s 636452863 29748804733 2147483646 2 0 [(751,76),(2096893,5),(33554167,111),(511705021,117)]) else none
private def state340 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893,4194271,7995391]
private def pick340 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2585 then some (quoteOffer s 99356287 6536407489 2147483646 2 0 [(751,89),(1663,76),(19423,42),(776221,66),(7995391,103),(33554167,25)]) else 
  if tag=911 then some (quoteOffer s 255852511 4265969015 2147483646 2 0 [(751,11),(33554167,16),(64600897,9)]) else 
  if tag=399 then some (quoteOffer s 159860863 3826504433 2147483646 2 0 [(19423,25),(7995391,60),(33554167,15)]) else 
  if tag=1420 then some (quoteOffer s 397425151 5744384265 2147483646 2 0 [(751,15),(33554167,22),(64600897,12),(255852511,45),(397425151,8)]) else none
private def state341 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893,6152191,7995391,15990781]
private def state342 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893]
private def pick342 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2766 then some (quoteOffer s 31981567 191570613 0 16 0 [(61,33),(751,33),(1663,113),(19423,48),(776221,62),(4194271,183)]) else 
  if tag=2173 then some (quoteOffer s 12984703 136468591 0 4 0 [(61,35),(1663,21),(19423,9),(131071,17),(776221,11),(6152191,23)]) else 
  if tag=1871 then some (quoteOffer s 49217527 519012641 0 2 0 [(1663,39),(19423,17),(131071,31),(776221,21),(6152191,11),(7995391,9)]) else 
  if tag=4014 then some (quoteOffer s 31981567 459616737 0 2 0 [(751,6),(1663,34),(19423,14),(776221,19),(4194271,55)]) else 
  if tag=887 then some (quoteOffer s 54493183 1824216745 0 2 0 [(1663,53),(19423,61),(131071,109),(776221,74),(7995391,29),(49217527,75)]) else none
private def state343 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447]
private def pick343 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1886 then some (quoteOffer s 6152191 143348513 0 2 0 [(61,72),(1663,19),(19423,5),(776221,6),(4194271,18),(6152191,12)]) else 
  if tag=3977 then some (quoteOffer s 7995391 1035188005 0 2 0 [(61,130),(19423,7),(776221,42),(4194271,124),(6152191,85)]) else 
  if tag=258 then some (quoteOffer s 33554167 861391149 0 16 0 [(19423,44),(776221,278),(6152191,561),(7995391,108)]) else 
  if tag=1712 then some (quoteOffer s 99356287 3089304165 2147483646 2 0 [(19423,20),(776221,32),(7995391,49),(33554167,12)]) else none
private def state344 : State := follow initial [191,607,751,1663,8191,19423,131071,388111]
private def pick344 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1833 then some (quoteOffer s 1048447 11445597 0 2 0 [(61,6),(751,8),(1663,14),(131071,11),(388111,15)]) else 
  if tag=2136 then some (quoteOffer s 4194271 32310997 0 2 0 [(61,17),(751,22),(1663,5),(524287,8)]) else 
  if tag=340 then some (quoteOffer s 1048447 116315005 0 2 0 [(61,59),(751,76),(1663,137),(8191,5),(131071,111),(776221,5)]) else 
  if tag=689 then some (quoteOffer s 3104887 32853817 0 2 0 [(61,17),(751,22),(1663,39),(131071,32)]) else 
  if tag=1123 then some (quoteOffer s 4194271 84713973 0 2 0 [(61,43),(751,56),(131071,6),(524287,21)]) else 
  if tag=3951 then some (quoteOffer s 3405823 20995769 0 2 0 [(61,11),(751,14),(131071,21)]) else 
  if tag=3899 then some (quoteOffer s 4194271 80036137 0 2 0 [(61,41),(751,53),(1663,11),(524287,20),(4194271,10)]) else 
  if tag=3391 then some (quoteOffer s 3405823 38513921 0 2 0 [(61,20),(751,26),(1663,6),(131071,37),(3104887,25)]) else 
  if tag=4006 then some (quoteOffer s 4194271 25851691 0 2 0 [(61,13),(751,17),(3104887,17)]) else 
  if tag=2014 then some (quoteOffer s 3405823 50667941 0 2 0 [(61,26),(751,33),(131071,49)]) else 
  if tag=3328 then some (quoteOffer s 6152191 56662519 0 2 0 [(61,29),(524287,14),(4194271,7)]) else 
  if tag=1367 then some (quoteOffer s 3405823 137069773 0 2 0 [(61,69),(751,90),(131071,131),(3104887,89)]) else 
  if tag=2041 then some (quoteOffer s 4194271 65517413 0 2 0 [(61,33),(751,43),(3104887,43)]) else 
  if tag=1652 then some (quoteOffer s 4194271 62384181 0 16 0 [(61,250),(751,325),(1663,64),(3104887,322),(4194271,60)]) else 
  if tag=4074 then some (quoteOffer s 6152191 441671377 0 2 0 [(61,221),(388111,9),(524287,106),(4194271,53),(6152191,36)]) else 
  if tag=3563 then some (quoteOffer s 33554167 282323039 0 2 0 [(499711,18),(6152191,23)]) else 
  if tag=3886 then some (quoteOffer s 6209773 138412693 0 2 0 [(1663,11),(19423,5),(499711,9),(4194271,17),(6152191,12)]) else none
private def state345 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,573763]
private def state346 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,1270531]
private def pick346 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4042 then some (quoteOffer s 315740287 3094583729 2147483646 4 0 [(127,10),(751,16),(19423,39),(1270531,39)]) else 
  if tag=3730 then some (quoteOffer s 315740287 3689034991 2147483646 2 0 [(751,10),(1270531,23)]) else 
  if tag=932 then some (quoteOffer s 536866807 4174396167 2147483646 16 0 [(127,53),(751,85),(19423,210)]) else none
private def state347 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,1689607,6152191,16777183]
private def state348 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,2096893,3405823,16777183]
private def pick348 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3735 then some (quoteOffer s 532610821 3016585139 2147483646 2 0 [(127,5),(751,8),(19423,19),(67108351,23)]) else none
private def state349 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,2096893,4194271,16777183,33554167]
private def pick349 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=918 then some (quoteOffer s 127926013 7387324041 2147483646 2 0 [(751,19),(19423,47),(33554167,28),(63963007,15)]) else 
  if tag=1577 then some (quoteOffer s 315740287 6162846741 2147483646 2 0 [(127,27),(751,16),(19423,39),(2096893,20),(33554167,23)]) else 
  if tag=3497 then some (quoteOffer s 2147483647 470768575273 0 2 0 [(751,75),(2096893,75),(99356671,149),(127926013,116)]) else none
private def state350 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,2096893]
private def pick350 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1741 then some (quoteOffer s 6758431 114970541 0 2 0 [(127,6),(1663,9),(131071,9),(499711,8),(524287,28)]) else 
  if tag=2743 then some (quoteOffer s 33554167 609898205 0 2 0 [(127,13),(191,18),(751,8),(1663,45),(19423,15),(499711,39)]) else 
  if tag=1017 then some (quoteOffer s 16777183 399703713 0 2 0 [(127,17),(191,12),(1663,30),(19423,11),(131071,32),(499711,25),(6152191,33)]) else 
  if tag=3749 then some (quoteOffer s 63963007 519593273 0 16 0 [(127,84),(191,118),(751,51),(1663,157),(19423,102)]) else 
  if tag=150 then some (quoteOffer s 49217527 548087409 0 256 0 [(127,1413),(191,2142),(1663,5150),(19423,1774),(131071,4182),(499711,4388),(6152191,1426)]) else 
  if tag=1917 then some (quoteOffer s 54493183 768667577 0 2 0 [(127,16),(191,22),(751,9),(1663,30),(19423,19),(499711,49)]) else 
  if tag=1138 then some (quoteOffer s 49217527 612927625 0 2 0 [(191,16),(1663,45),(19423,14),(499711,39),(6152191,13)]) else 
  if tag=1875 then some (quoteOffer s 64600897 1274483397 0 2 0 [(127,27),(191,35),(751,14),(1663,29),(19423,10),(2096893,5),(63963007,40)]) else 
  if tag=3090 then some (quoteOffer s 63963007 313747035 0 2 0 [(127,7),(191,9),(1663,11),(19423,9),(131071,19),(49217527,13)]) else 
  if tag=522 then some (quoteOffer s 54493183 725932013 0 2 0 [(191,18),(1663,30),(19423,16),(499711,46),(49217527,30)]) else 
  if tag=2900 then some (quoteOffer s 54493183 721965665 0 2 0 [(127,15),(191,15),(19423,5),(131071,44),(499711,46),(49217527,30)]) else 
  if tag=1600 then some (quoteOffer s 64600897 706224125 0 2 0 [(127,15),(191,22),(1663,14),(19423,5),(131071,43),(49217527,29),(63963007,23)]) else 
  if tag=1647 then some (quoteOffer s 64600897 733092977 0 2 0 [(127,15),(191,15),(131071,44),(49217527,30),(63963007,23)]) else none
private def state351 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447]
private def pick351 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2903 then some (quoteOffer s 49217527 760415741 0 2 0 [(19423,5),(131071,46),(499711,48),(6152191,16)]) else 
  if tag=394 then some (quoteOffer s 16777183 1599768661 0 2 0 [(127,34),(191,31),(19423,14),(499711,101),(4194271,191),(6152191,131)]) else 
  if tag=975 then some (quoteOffer s 6758431 257503621 0 2 0 [(499711,17),(524287,62),(4194271,31),(6152191,21)]) else 
  if tag=2823 then some (quoteOffer s 33554167 2504289805 2147483646 2 0 [(127,54),(191,48),(19423,22),(499711,157),(6152191,204)]) else 
  if tag=2622 then some (quoteOffer s 49217527 3491298985 2147483646 2 0 [(127,76),(191,66),(19423,31),(499711,219),(6152191,71),(33554167,14)]) else none
private def state352 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048573,1270531,33292033]
private def state353 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048573,1270531]
private def pick353 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1733 then some (quoteOffer s 536866807 8250114721 2147483646 2 0 [(127,11),(751,21),(8191,13),(19423,52),(1048573,16)]) else 
  if tag=7330 then some (quoteOffer s 315740287 15459038677 2147483646 16 0 [(127,238),(19423,778),(1048573,231),(1270531,761),(67108351,922)]) else 
  if tag=10202 then some (quoteOffer s 636452863 5105834057 2147483646 4 0 [(127,13),(751,26),(8191,17),(19423,20),(1048573,20)]) else 
  if tag=10256 then some (quoteOffer s 636452863 6386749047 2147483646 2 0 [(127,6),(751,17),(1048573,12)]) else none
private def state354 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287]
private def pick354 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3785 then some (quoteOffer s 3405823 24263919 0 2 0 [(127,8),(751,16),(1663,8),(131071,24),(524287,6)]) else 
  if tag=2726 then some (quoteOffer s 49217527 759588249 0 2 0 [(19423,5),(131071,46),(499711,48),(6152191,16)]) else 
  if tag=1032 then some (quoteOffer s 16777183 172546709 0 2 0 [(499711,11),(4194271,21),(6152191,15)]) else 
  if tag=1567 then some (quoteOffer s 6152191 1598658373 0 2 0 [(127,34),(191,31),(19423,14),(499711,100),(4194271,191),(6152191,130)]) else 
  if tag=3883 then some (quoteOffer s 16777183 464531457 0 2 0 [(499711,30),(4194271,56),(6152191,38)]) else 
  if tag=2935 then some (quoteOffer s 1272750343 6675068793 2147483646 2 0 [(191,5),(751,17),(1048573,13)]) else none
private def state355 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,54493183,67108351,255852511,511705021]
private def pick355 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3187 then some (quoteOffer s 356614359967 4893566795383 0 2 0 [(127,13),(19423,8),(54493183,10),(67108351,9),(137422045183,18)]) else none
private def state356 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,54493183,67108351]
private def pick356 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3254 then some (quoteOffer s 2147483647 20307643023 0 2 0 [(127,25),(573763,10),(1048447,10)]) else 
  if tag=3610 then some (quoteOffer s 636452863 55723302433 2147483646 2 0 [(127,72),(573763,24),(1048447,26),(1048573,104),(7995391,14)]) else 
  if tag=1988 then some (quoteOffer s 2147483647 53190105457 0 2 0 [(127,69),(573763,23),(1048447,25)]) else 
  if tag=3184 then some (quoteOffer s 2147483647 20215565979 0 2 0 [(127,25),(573763,10),(1048447,10),(7995391,5)]) else 
  if tag=876 then some (quoteOffer s 2147483647 22237107605 0 2 0 [(127,28),(573763,11),(1048447,11),(7995391,6)]) else 
  if tag=1549 then some (quoteOffer s 2147483647 58162130293 0 2 0 [(127,76),(573763,25),(1048447,28),(7995391,15)]) else none
private def state357 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,54493183,73441663,255852511]
private def pick357 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1995 then some (quoteOffer s 32749121311 902047523901 0 2 0 [(131071,53),(1048447,27),(1023410041,28)]) else none
private def state358 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,64600897,67108351,255852511,511705021,1023410041]
private def pick358 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2805 then some (quoteOffer s 2147483647 50496409561 0 2 0 [(127,66),(573763,22),(1048447,24),(1023410041,7)]) else 
  if tag=1022 then some (quoteOffer s 2147483647 49864232777 0 2 0 [(127,65),(573763,22),(1048447,24),(1023410041,7)]) else 
  if tag=1350 then some (quoteOffer s 32749121311 548263987187 0 2 0 [(1048447,16),(1023410041,17),(2067228703,9)]) else none
private def state359 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,64600897,67108351,255852511,511705021]
private def pick359 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3343 then some (quoteOffer s 32749121311 1534396917601 0 2 0 [(127,15),(1048447,45),(1048573,12),(1023410041,47)]) else 
  if tag=3545 then some (quoteOffer s 13396076027 535843041517 0 2 0 [(1048447,16),(511705021,9),(2067228703,9)]) else none
private def state360 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,64600897]
private def pick360 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2193 then some (quoteOffer s 2067228703 7436541965 2147483646 2 0 [(127,8),(573763,5),(1048573,14)]) else 
  if tag=709 then some (quoteOffer s 2067228703 16524296485 2147483646 2 0 [(127,20),(573763,9),(1048447,8),(1048573,31)]) else 
  if tag=2097 then some (quoteOffer s 2147483647 17743619837 0 2 0 [(127,22),(573763,9),(1048447,9)]) else none
private def state361 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,67108351,73441663,255852511,511705021,536866807]
private def pick361 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1106 then some (quoteOffer s 2147483647 122533161953 0 2 0 [(1663,5),(1048447,58),(1048573,5),(1023410041,15),(1262961151,49)]) else 
  if tag=3344 then some (quoteOffer s 55794155551 2063917501177 0 2 0 [(1663,5),(1048447,61),(1023410041,64)]) else none
private def state362 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,67108351,73441663,255852511]
private def pick362 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1711 then some (quoteOffer s 1262961151 8420838845 2147483646 2 0 [(127,8),(1048573,16)]) else 
  if tag=1546 then some (quoteOffer s 1262961151 8261540369 2147483646 2 0 [(127,8),(1048573,16)]) else 
  if tag=3866 then some (quoteOffer s 8588877823 570719686665 0 2 0 [(1663,23),(1048447,19),(1048573,21),(1023410041,70)]) else none
private def state363 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391]
private def pick363 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=902 then some (quoteOffer s 73441663 3849952285 2147483646 2 0 [(127,16),(19423,34),(1048573,8),(7995391,61)]) else 
  if tag=848 then some (quoteOffer s 73441663 3301811721 2147483646 2 0 [(127,14),(19423,29),(1048573,7),(7995391,52),(67108351,25)]) else none
private def state364 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,2096893,3405823,4194271,16777183]
private def state365 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,2096893]
private def pick365 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3701 then some (quoteOffer s 6758431 124808325 0 2 0 [(61,63),(127,6),(1663,16),(131071,10),(524287,30),(573763,7)]) else 
  if tag=3868 then some (quoteOffer s 12984703 198726865 0 2 0 [(61,25),(127,7),(1663,15),(19423,7),(524287,48),(573763,11),(4194271,24)]) else 
  if tag=571 then some (quoteOffer s 15990781 864894229 0 4 0 [(127,10),(1663,127),(19423,56),(524287,413),(573763,95),(4194271,207),(7995391,28)]) else 
  if tag=1836 then some (quoteOffer s 16777183 1544900449 0 2 0 [(127,8),(1663,114),(19423,52),(573763,85),(2096893,6),(4194271,185)]) else none
private def state366 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447]
private def pick366 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4035 then some (quoteOffer s 4194271 35782069 0 2 0 [(61,18),(127,10),(1663,12),(524287,9)]) else 
  if tag=653 then some (quoteOffer s 31981567 1461610501 0 4 0 [(61,98),(127,132),(1663,215),(19423,99),(131071,220),(573763,160),(1048573,12)]) else 
  if tag=3830 then some (quoteOffer s 4194271 90965097 0 2 0 [(61,46),(127,24),(1663,31),(524287,22),(573763,5),(4194271,11)]) else 
  if tag=1136 then some (quoteOffer s 4194271 136555197 0 2 0 [(61,69),(127,5),(524287,33),(573763,8),(4194271,17)]) else 
  if tag=3771 then some (quoteOffer s 33292033 601800469 0 2 0 [(1663,45),(19423,19),(131071,36),(573763,33)]) else none
private def state367 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,2541061,6152191]
private def state368 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,4194271,6152191,7995391,15990781,33554167,49217527,650511871]
private def state369 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,4194271,6152191,7995391,15990781,33554167,49217527]
private def pick369 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4044 then some (quoteOffer s 2147483647 60998316121 0 2 0 [(127,58),(33554167,12),(49217527,10),(650511871,47)]) else none
private def state370 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,4194271]
private def pick370 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2 then some (quoteOffer s 7995391 991127173 0 2 0 [(61,124),(127,28),(19423,8),(1270531,98),(4194271,119),(6152191,81)]) else 
  if tag=1266 then some (quoteOffer s 40656991 3829097881 2147483646 2 0 [(127,20),(19423,29),(1048573,8),(2096893,14),(6152191,312),(7995391,60),(33554167,15)]) else 
  if tag=3207 then some (quoteOffer s 196870111 2034748995 0 2 0 [(127,11),(19423,16),(1270531,13),(2096893,8),(33554167,8)]) else none
private def state371 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531]
private def pick371 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3860 then some (quoteOffer s 6152191 166469373 0 2 0 [(61,84),(127,8),(131071,13),(1270531,17),(6152191,14)]) else 
  if tag=3732 then some (quoteOffer s 532610821 3585529127 2147483646 2 0 [(61,8),(127,6),(751,10),(19423,23),(1048573,7)]) else 
  if tag=1042 then some (quoteOffer s 315740287 9012623737 2147483646 2 0 [(61,36),(751,23),(1048573,35)]) else 
  if tag=3760 then some (quoteOffer s 532610821 7759949369 2147483646 2 0 [(61,16),(751,20),(19423,49),(1048573,15)]) else none
private def state372 : State := follow initial [191,607,751,1663,8191,19423,131071]
private def pick372 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=478 then some (quoteOffer s 573763 13981417 0 2 0 [(61,7),(127,11),(191,13),(751,10),(1663,32),(8191,54),(131071,14)]) else 
  if tag=2328 then some (quoteOffer s 1689607 125870149 0 2 0 [(61,63),(127,34),(751,82),(1663,148),(131071,121)]) else 
  if tag=2564 then some (quoteOffer s 1048447 10750559 0 4 0 [(127,17),(191,21),(751,14),(1663,47),(131071,21)]) else 
  if tag=2982 then some (quoteOffer s 1048573 23069617 0 2 0 [(61,12),(127,18),(191,20),(751,15),(1663,54),(131071,23),(524287,6)]) else 
  if tag=3156 then some (quoteOffer s 573763 54284833 0 4 0 [(61,55),(127,80),(1663,178),(8191,415),(131071,104)]) else 
  if tag=2458 then some (quoteOffer s 31981567 1318275589 0 2 0 [(61,44),(127,60),(1663,97),(19423,45),(131071,99),(573763,72)]) else 
  if tag=1313 then some (quoteOffer s 1689607 38616229 0 2 0 [(61,20),(127,11),(1663,46),(131071,37),(524287,10)]) else 
  if tag=3445 then some (quoteOffer s 1689607 54758081 0 2 0 [(61,28),(751,36),(131071,53)]) else 
  if tag=1196 then some (quoteOffer s 1689607 86738137 0 2 0 [(127,25),(751,57),(1663,102),(131071,83),(499711,6),(1048447,166)]) else 
  if tag=2253 then some (quoteOffer s 2096893 15380567 0 2 0 [(61,8),(127,5),(751,11),(1663,19),(131071,15)]) else 
  if tag=1429 then some (quoteOffer s 1270531 30759897 0 2 0 [(61,16),(127,23),(751,20),(1663,51),(131071,30)]) else 
  if tag=1660 then some (quoteOffer s 3405823 214670401 0 2 0 [(61,108),(127,55),(1663,73),(19423,7),(131071,205),(573763,12)]) else 
  if tag=392 then some (quoteOffer s 2096893 138431605 0 2 0 [(61,70),(127,38),(751,91),(1663,163),(19423,5),(131071,133)]) else 
  if tag=1305 then some (quoteOffer s 2541061 19289353 0 2 0 [(61,10),(751,13),(131071,19),(524287,5)]) else 
  if tag=3580 then some (quoteOffer s 1270531 115729717 0 2 0 [(61,58),(127,11),(751,76),(8191,5),(131071,111),(1270531,183)]) else 
  if tag=2200 then some (quoteOffer s 1689607 105778069 0 2 0 [(61,53),(751,69),(131071,101),(524287,26),(1048447,202)]) else 
  if tag=3795 then some (quoteOffer s 2096893 36914945 0 2 0 [(61,19),(127,11),(751,25),(1663,44),(131071,36),(524287,9)]) else 
  if tag=1596 then some (quoteOffer s 33292033 543058473 0 2 0 [(1663,40),(19423,17),(131071,33),(573763,30)]) else 
  if tag=777 then some (quoteOffer s 2096893 60826025 0 2 0 [(61,31),(751,40),(131071,59)]) else 
  if tag=1238 then some (quoteOffer s 3405823 184591657 0 4 0 [(61,185),(127,101),(191,10),(751,241),(1663,119),(19423,11),(131071,353)]) else 
  if tag=634 then some (quoteOffer s 2541061 50100581 0 2 0 [(61,26),(127,5),(751,33),(131071,48),(524287,12),(1270531,5)]) else 
  if tag=1493 then some (quoteOffer s 2541061 23807435 0 16 0 [(61,96),(751,124),(131071,182),(524287,46)]) else 
  if tag=3316 then some (quoteOffer s 4194271 33243239 0 2 0 [(61,17),(751,22),(524287,8)]) else 
  if tag=358 then some (quoteOffer s 4194271 82915985 0 2 0 [(61,42),(127,8),(751,54),(524287,20),(4194271,10)]) else 
  if tag=3375 then some (quoteOffer s 6152191 182912657 0 2 0 [(61,92),(4194271,22),(6152191,15)]) else none
private def state373 : State := follow initial [191,607,751,1663,8191,19423,155383,262111,524287,1048573,6152191]
private def pick373 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3258 then some (quoteOffer s 63463423 520210617 0 2 0 [(127,9),(191,18),(1663,9),(155383,9),(6152191,11)]) else none
private def state374 : State := follow initial [191,607,751,1663,8191,19423,155383,262111,524287]
private def pick374 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1464 then some (quoteOffer s 3405823 67051573 0 2 0 [(61,34),(127,19),(751,44),(1663,22),(524287,16)]) else 
  if tag=3621 then some (quoteOffer s 3405823 88938589 0 2 0 [(61,45),(127,8),(751,58),(524287,22)]) else 
  if tag=551 then some (quoteOffer s 16777183 147846181 0 2 0 [(61,19),(127,5),(1270531,15),(6152191,13)]) else 
  if tag=3148 then some (quoteOffer s 16777183 1174605253 0 2 0 [(61,147),(127,33),(1270531,116),(6152191,96)]) else 
  if tag=761 then some (quoteOffer s 40656991 3672249481 2147483646 2 0 [(1270531,23),(6152191,299),(7995391,58)]) else none
private def state375 : State := follow initial [191,607,751,1663,8191,19423,155383,262111]
private def pick375 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2430 then some (quoteOffer s 3405823 60358565 0 2 0 [(61,31),(127,17),(751,40),(1663,20)]) else 
  if tag=1893 then some (quoteOffer s 6680377 427544221 0 2 0 [(499711,27),(1270531,43),(6152191,35)]) else none
private def state376 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,499711]
private def pick376 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=966 then some (quoteOffer s 1048447 13687521 0 2 0 [(751,9),(1663,17),(388111,18)]) else 
  if tag=985 then some (quoteOffer s 54493183 333973961 0 2 0 [(751,5),(1663,5),(499711,21),(776221,14)]) else 
  if tag=3523 then some (quoteOffer s 6152191 805955317 0 2 0 [(1663,60),(8191,15),(388111,17),(499711,51),(524287,193),(6152191,66)]) else none
private def state377 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048447,6152191]
private def state378 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048447,7995391,16777183]
private def pick378 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=68 then some (quoteOffer s 3179401207 30155252889 0 4 0 [(155383,48),(1048447,29),(7995391,15),(397425151,19)]) else none
private def state379 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048447]
private def state380 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048573,6152191,54493183]
private def state381 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048573,6152191]
private def state382 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,1048447,1048573]
private def pick382 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=187 then some (quoteOffer s 31981567 1057624433 0 2 0 [(61,5),(388111,22),(1048573,5),(6152191,86)]) else none
private def state383 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,1048447,2096893,3104887]
private def pick383 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3325 then some (quoteOffer s 6209773 418280821 0 2 0 [(61,210),(1663,54),(524287,100),(6152191,34)]) else 
  if tag=634 then some (quoteOffer s 7995391 607829017 0 2 0 [(61,110),(1663,78),(524287,145),(6152191,50)]) else none
private def state384 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287]
private def pick384 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2692 then some (quoteOffer s 1048573 29608913 0 2 0 [(61,15),(751,20),(1663,35),(388111,39),(524287,8)]) else 
  if tag=10191 then some (quoteOffer s 3405823 31484755 0 2 0 [(61,16),(751,21),(1663,5),(524287,8)]) else 
  if tag=5786 then some (quoteOffer s 3104887 146152237 0 2 0 [(61,74),(751,96),(1663,172),(524287,35)]) else 
  if tag=977 then some (quoteOffer s 3104887 48713637 0 2 0 [(61,25),(751,32),(1663,58)]) else 
  if tag=2486 then some (quoteOffer s 3405823 71926949 0 2 0 [(61,36),(751,47),(1663,10),(524287,18)]) else 
  if tag=7772 then some (quoteOffer s 3405823 84726201 0 2 0 [(61,43),(751,56),(524287,21)]) else 
  if tag=13673 then some (quoteOffer s 3405823 186877309 0 2 0 [(61,94),(751,122),(1663,24),(524287,45),(3104887,121)]) else 
  if tag=8257 then some (quoteOffer s 3405823 62286261 0 2 0 [(61,32),(751,41),(1663,8),(3104887,41)]) else 
  if tag=9365 then some (quoteOffer s 6152191 83504969 0 2 0 [(61,42),(524287,20),(3104887,54)]) else none
private def state385 : State := follow initial [191,607,751,1663,8191,19423,155383,499711,524287,573763]
private def state386 : State := follow initial [191,607,751,1663,8191,19423,155383,499711,524287]
private def pick386 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1880 then some (quoteOffer s 6664704 479858805 0 2 0 [(499711,31),(1270531,48),(6152191,39)]) else 
  if tag=2825 then some (quoteOffer s 6152191 240087927 0 2 0 [(127,5),(191,5),(155383,5),(499711,16),(6152191,20)]) else none
private def state387 : State := follow initial [191,607,751,1663,8191,19423,155383]
private def pick387 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1438 then some (quoteOffer s 776221 14749793 0 2 0 [(61,8),(751,10),(1663,18),(8191,57),(388111,20)]) else 
  if tag=3809 then some (quoteOffer s 573763 14650629 0 2 0 [(127,11),(191,14),(751,10),(1663,33),(8191,56)]) else 
  if tag=2326 then some (quoteOffer s 1048447 15973581 0 2 0 [(61,8),(127,12),(191,15),(751,11),(1663,37),(524287,61)]) else 
  if tag=555 then some (quoteOffer s 1048573 19731249 0 2 0 [(61,10),(127,15),(191,18),(751,13),(1663,46),(524287,5),(1048447,38)]) else 
  if tag=2996 then some (quoteOffer s 1270531 25799713 0 256 0 [(61,1653),(127,2459),(751,2148),(1663,5360),(1048447,6300)]) else none
private def state388 : State := follow initial [191,607,751,1663,8191,19423,190753]
private def pick388 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2507 then some (quoteOffer s 524287 34829809 0 2 0 [(61,18),(191,37),(1663,74),(8191,133),(524287,133)]) else none
private def state389 : State := follow initial [191,607,751,1663,8191,19423,262111,388111,499711,524221,524287,1048573,6152191]
private def pick389 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2323 then some (quoteOffer s 636452863 33008539309 2147483646 4 0 [(388111,333),(1048573,123),(63963007,130)]) else none
private def state390 : State := follow initial [191,607,751,1663,8191,19423,262111,388111]
private def pick390 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3776 then some (quoteOffer s 1048573 11448099 0 2 0 [(61,6),(751,8),(1663,14),(388111,15)]) else 
  if tag=3192 then some (quoteOffer s 1048573 34328393 0 2 0 [(751,23),(1663,41),(388111,45)]) else 
  if tag=3075 then some (quoteOffer s 1048573 32862413 0 2 0 [(61,17),(751,22),(1663,39),(388111,43)]) else 
  if tag=33 then some (quoteOffer s 6209773 1057735813 0 4 0 [(19423,14),(499711,133),(524287,505),(6152191,172)]) else none
private def state391 : State := follow initial [191,607,751,1663,8191,19423]
private def pick391 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1367 then some (quoteOffer s 524287 3495311 0 2 0 [(127,5),(191,13),(751,12),(1663,6),(8191,14),(524287,14)]) else 
  if tag=798 then some (quoteOffer s 524287 8119673 0 2 0 [(61,5),(751,6),(1663,10),(8191,31),(388111,42),(524287,31)]) else 
  if tag=3702 then some (quoteOffer s 524287 25416265 0 2 0 [(127,19),(191,92),(751,87),(1663,59),(8191,97),(524287,97)]) else 
  if tag=3432 then some (quoteOffer s 573763 6991549 0 16 0 [(127,50),(191,63),(751,37),(1663,114),(524287,214)]) else 
  if tag=667 then some (quoteOffer s 776221 10486129 0 2 0 [(751,7),(1663,13),(8191,41),(388111,14),(524287,41)]) else 
  if tag=3558 then some (quoteOffer s 776221 12908017 0 4 0 [(751,17),(1663,31),(8191,99),(524287,99)]) else none
private def state392 : State := follow initial [191,607,751,1663]
private def pick392 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2290 then some (quoteOffer s 131071 3128929 524286 16 0 [(61,201),(127,90),(191,169),(607,105),(1663,40)]) else 
  if tag=3168 then some (quoteOffer s 131071 2194065 524286 16 0 [(127,185),(191,120),(607,62),(751,184),(8191,268)]) else 
  if tag=2171 then some (quoteOffer s 190753 9528865 524286 4 0 [(127,52),(191,145),(607,56),(751,60),(1663,35),(8191,291),(131071,19)]) else 
  if tag=3528 then some (quoteOffer s 9943873 493787049 0 2 0 [(191,10),(1663,37),(8191,10),(6152191,41)]) else none
private def state393 : State := follow initial [191,607,751,1951,6007,9931,131071]
private def state394 : State := follow initial [191,607,751,1951,8191,9931,19423,1048447,5084671,6152191,40677367,49217527]
private def state395 : State := follow initial [191,607,751,1951,8191,9931,19423]
private def pick395 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3765 then some (quoteOffer s 40677367 993297417 0 2 0 [(127,6),(1951,16),(19423,8),(6152191,81)]) else 
  if tag=1183 then some (quoteOffer s 81354733 6967548925 2147483646 2 0 [(127,29),(1951,109),(19423,60),(6152191,142)]) else none
private def state396 : State := follow initial [191,607,751,1951,8191,9931,19861,524287]
private def state397 : State := follow initial [191,607,751,1951,8191,15607,16381,63127,131071,388111]
private def pick397 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1871 then some (quoteOffer s 776221 13400369 0 2 0 [(751,9),(131071,13),(388111,18)]) else 
  if tag=3011 then some (quoteOffer s 6152191 143404635 0 2 0 [(16381,18),(131071,9),(499423,9),(6152191,12)]) else none
private def state398 : State := follow initial [191,607,751,1951,8191,15607,16381]
private def pick398 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2866 then some (quoteOffer s 190753 1266067 524286 2 0 [(127,6),(191,8),(607,6),(751,5),(15607,11)]) else 
  if tag=2132 then some (quoteOffer s 388111 3845173 524286 2 0 [(13,6),(127,5),(191,22),(607,12),(751,14),(15607,33)]) else 
  if tag=3586 then some (quoteOffer s 388111 3949801 524286 2 0 [(13,6),(15607,34),(388111,21)]) else none
private def state399 : State := follow initial [191,607,751,1951,8191,15607,19423,39727,131071,499423,524287,1048447,4194271,16777183,33554167,636452863]
private def state400 : State := follow initial [191,607,751,1951,8191,15607,19423,39727,131071,499423,524287,1048447,4194271,16777183,33554167]
private def state401 : State := follow initial [191,607,751,1951,8191,15607,19423,39727,131071]
private def pick401 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=106 then some (quoteOffer s 16777183 474771169 0 2 0 [(127,17),(131071,41),(499423,30),(6152191,39)]) else 
  if tag=2894 then some (quoteOffer s 6152191 474448461 0 2 0 [(127,17),(131071,41),(499423,30),(6152191,39)]) else none
private def state402 : State := follow initial [191,607,751,1951,8191,15607,19423]
private def pick402 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1533 then some (quoteOffer s 155383 947503 524286 2 0 [(127,11),(191,5),(751,10),(8191,15),(15607,8)]) else 
  if tag=2380 then some (quoteOffer s 190753 2634569 524286 2 0 [(13,5),(127,11),(191,17),(751,10),(8191,41),(15607,22)]) else 
  if tag=1818 then some (quoteOffer s 190753 1140715 524286 2 0 [(127,6),(191,6),(8191,18),(15607,10)]) else 
  if tag=804 then some (quoteOffer s 262111 3343085 524286 2 0 [(13,6),(127,14),(191,22),(751,12),(8191,13),(15607,28)]) else 
  if tag=673 then some (quoteOffer s 190753 2865869 524286 2 0 [(13,5),(8191,44),(15607,24)]) else 
  if tag=1343 then some (quoteOffer s 190753 1215947 524286 2 0 [(8191,19),(15607,10)]) else 
  if tag=702 then some (quoteOffer s 262111 3852797 524286 2 0 [(13,6),(8191,15),(15607,33)]) else 
  if tag=953 then some (quoteOffer s 499423 1988577 524286 4 0 [(191,14),(751,14),(262111,31)]) else 
  if tag=1745 then some (quoteOffer s 499423 4105285 524286 2 0 [(262111,32),(388111,22)]) else 
  if tag=2653 then some (quoteOffer s 524221 2039595 524286 16 0 [(191,57),(751,57),(405781,81)]) else 
  if tag=3800 then some (quoteOffer s 499423 4416809 524286 2 0 [(13,5),(127,5),(191,16),(751,16),(131071,5),(262111,34)]) else 
  if tag=2938 then some (quoteOffer s 524221 4245713 524286 2 0 [(131071,5),(388111,22),(405781,21)]) else 
  if tag=1936 then some (quoteOffer s 524221 4573457 524286 2 0 [(191,16),(751,16),(131071,5),(405781,23)]) else none
private def state403 : State := follow initial [191,607,751,1951,8191]
private def pick403 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3759 then some (quoteOffer s 39727 416167 131070 4 0 [(127,9),(751,9),(1951,14),(8191,13),(19423,22)]) else 
  if tag=4065 then some (quoteOffer s 155383 2395737 524286 2 0 [(127,27),(191,15),(751,25),(1951,39)]) else 
  if tag=135 then some (quoteOffer s 190753 2967669 524286 2 0 [(127,13),(191,19),(751,11),(1951,48)]) else 
  if tag=1315 then some (quoteOffer s 559879 40311421 0 2 0 [(127,9),(751,27),(1951,41),(16381,5),(131071,39)]) else none
private def state404 : State := follow initial [191,607,751,1951]
private def state405 : State := follow initial [191,607,751,3301,6007,8191,16381]
private def state406 : State := follow initial [191,607,751]
private def pick406 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=642 then some (quoteOffer s 8191 108149 0 2 0 [(13,22),(61,19),(127,10),(191,22),(607,23),(8191,27)]) else 
  if tag=3161 then some (quoteOffer s 16381 88151 0 4 0 [(61,23),(607,37),(3301,27)]) else 
  if tag=888 then some (quoteOffer s 9931 72089 0 2 0 [(61,12),(127,7),(607,15),(8191,18)]) else none
private def state407 : State := follow initial [191]
private def pick407 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3630 then some (quoteOffer s 388111 2004943 524286 2 0 [(13,5),(47,11),(487,5)]) else 
  if tag=2174 then some (quoteOffer s 8191 54553 0 2 0 [(13,11),(191,11),(1951,14),(8191,14)]) else 
  if tag=1065 then some (quoteOffer s 524287 5576521 0 2 0 [(13,14),(47,29),(487,14),(388111,29),(524287,22)]) else 
  if tag=3481 then some (quoteOffer s 131071 778397 524286 2 0 [(47,6),(127,6),(191,5),(1213,6),(1663,5),(1951,13),(8191,12)]) else none
private def state408 : State := follow initial [227,487,751,907,15583,29023,131071,1994623,3714943,4194271]
private def state409 : State := follow initial [227,487,751,907,15583,29023,131071,1994623,3714943,6152191]
private def state410 : State := follow initial [227,487,751,907,15583,29023]
private def pick410 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3238 then some (quoteOffer s 33554167 579451741 0 2 0 [(13,29),(127,10),(29023,10),(1994623,17),(6152191,48)]) else none
private def state411 : State := follow initial [227,487,751]
private def pick411 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1896 then some (quoteOffer s 131071 2579465 524286 4 0 [(8191,79),(116191,89)]) else none
private def state412 : State := follow initial [281,487,607,1123,1213,131071,143743,308101]
private def state413 : State := follow initial [281,487,607,1123,1213]
private def pick413 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1786 then some (quoteOffer s 524287 27734125 0 2 0 [(126151,110),(143743,97),(524287,106)]) else none
private def state414 : State := follow initial [281,487,607,1123,1663,8191,15583,19423]
private def pick414 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14160 then some (quoteOffer s 524287 3981621 0 2 0 [(127,8),(1123,7),(1663,6),(8191,16),(15583,8)]) else 
  if tag=8687 then some (quoteOffer s 1048573 13910877 0 2 0 [(127,28),(1123,22),(1663,23),(15583,28),(1048447,27)]) else 
  if tag=3743 then some (quoteOffer s 1140967 17052985 0 2 0 [(127,13),(1663,28),(15583,35),(1048447,33)]) else none
private def state415 : State := follow initial [281,487,607,1123,1663,8191,16381,19423,131071,524287,1048573]
private def pick415 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4005 then some (quoteOffer s 6758431 184307453 0 16 0 [(127,45),(487,227),(1123,199),(1663,197),(16381,176),(19423,158),(4194271,176)]) else 
  if tag=3716 then some (quoteOffer s 17500831 251665489 0 2 0 [(487,28),(1123,6),(16381,31),(19423,26),(4194271,31)]) else none
private def state416 : State := follow initial [281,487,607,1123,1663,8191,16381,19423]
private def pick416 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=407 then some (quoteOffer s 6479047 70410867 0 2 0 [(487,8),(1663,6),(16381,9),(19423,8),(524287,17),(4194271,9)]) else none
private def state417 : State := follow initial [281]
private def state418 : State := follow initial [383,487,607,751,1213,3301,8191,16381,26407,524287,1048573]
private def pick418 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1165 then some (quoteOffer s 33548287 327257035 0 16 0 [(383,53),(16381,53),(6152191,213),(13520383,97)]) else none
private def state419 : State := follow initial [383,487,607,751,1213,3301,8191]
private def pick419 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2178 then some (quoteOffer s 6152191 423113857 0 2 0 [(383,68),(751,10),(16381,51),(26407,126),(524287,101)]) else 
  if tag=969 then some (quoteOffer s 16777183 109876933 0 2 0 [(383,18),(16381,14),(6152191,9)]) else 
  if tag=171 then some (quoteOffer s 16777183 883682737 0 2 0 [(383,141),(16381,106),(6152191,72),(13520383,33)]) else 
  if tag=1302 then some (quoteOffer s 16777183 276302505 0 2 0 [(383,45),(16381,33),(6152191,23)]) else 
  if tag=4082 then some (quoteOffer s 25100287 405916745 0 2 0 [(383,9),(16381,49),(6152191,33),(13520383,16)]) else 
  if tag=2437 then some (quoteOffer s 33548287 543166345 0 16 0 [(6152191,354),(13520383,161),(25100287,347)]) else none
private def state420 : State := follow initial [383,487,607,751,1213]
private def state421 : State := follow initial [383,487,607,751,1531,1663]
private def pick421 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=136 then some (quoteOffer s 1689607 81706165 0 2 0 [(127,24),(751,54),(1663,96),(15583,164),(48991,14),(131071,78),(524287,20)]) else 
  if tag=1715 then some (quoteOffer s 1994623 40329073 0 2 0 [(127,12),(751,27),(1663,48),(48991,7),(131071,39)]) else none
private def state422 : State := follow initial [383,487,607,751,1531,3061,6007,6121,50647,101293,131071,524287,783487]
private def pick422 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2641 then some (quoteOffer s 536866807 6360576929 2147483646 16 0 [(127,49),(607,168),(810343,40)]) else none
private def state423 : State := follow initial [383,487,607,751,1531,3061,6007,6121,50647,101293,131071,524287,810343]
private def state424 : State := follow initial [383,487,607,751,1531,3061,6007,8191,15583,131071]
private def pick424 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3912 then some (quoteOffer s 624727 4722259 0 2 0 [(13,5),(8191,19),(15583,10),(131071,5),(524287,19)]) else 
  if tag=3965 then some (quoteOffer s 624727 15992917 0 2 0 [(13,13),(127,10),(607,11),(3061,7),(6007,5),(15583,33),(131071,16),(524287,62)]) else 
  if tag=1724 then some (quoteOffer s 624727 5183435 0 2 0 [(8191,20),(15583,11),(131071,5),(524287,20)]) else 
  if tag=354 then some (quoteOffer s 1048573 12239719 0 2 0 [(13,9),(127,8),(607,8),(3061,5),(15583,25),(131071,12)]) else none
private def state425 : State := follow initial [383,487,607,751,1531,3061,6007,8191,19423]
private def pick425 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3693 then some (quoteOffer s 202591 3345729 524286 2 0 [(13,13),(487,9),(6007,9),(8191,52)]) else 
  if tag=2790 then some (quoteOffer s 202591 1433991 524286 2 0 [(13,5),(6007,5),(8191,22)]) else 
  if tag=3098 then some (quoteOffer s 262111 2288915 524286 256 0 [(13,1044),(487,724),(6007,833),(8191,1118)]) else none
private def state426 : State := follow initial [383,487,607,751,1531,3061,6007]
private def pick426 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=426 then some (quoteOffer s 262111 3818777 524286 2 0 [(13,22),(6007,13),(8191,15),(15583,17)]) else 
  if tag=835 then some (quoteOffer s 7292497 657134041 0 2 0 [(127,40),(607,32),(6007,68),(16381,101),(50647,6),(524287,157)]) else 
  if tag=3629 then some (quoteOffer s 524287 3131139 0 4 0 [(127,9),(6121,32),(101293,31),(524287,24)]) else none
private def state427 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,391711]
private def state428 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287,810367]
private def pick428 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2153 then some (quoteOffer s 16777183 405078617 0 2 0 [(127,6),(607,6),(12241,17),(810367,63),(6152191,33)]) else 
  if tag=2174 then some (quoteOffer s 9943873 404817585 0 2 0 [(127,6),(607,6),(12241,17),(810367,63),(6152191,33)]) else 
  if tag=3453 then some (quoteOffer s 25931743 2714394649 2147483646 2 0 [(127,33),(607,37),(12241,109),(6152191,221)]) else none
private def state429 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287,1048447,1048573,2096893]
private def state430 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287,1048447,1566847]
private def pick430 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3183 then some (quoteOffer s 18918973 260755815 0 4 0 [(13,32),(1566847,21),(6152191,43)]) else none
private def state431 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287,1048447]
private def pick431 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=341 then some (quoteOffer s 3241471 36449843 0 2 0 [(13,5),(487,9),(607,7),(751,24),(12241,7),(524287,9)]) else none
private def state432 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287]
private def pick432 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=686 then some (quoteOffer s 3109213 25406371 0 16 0 [(13,122),(487,130),(607,47),(751,133),(8191,41),(12241,35)]) else none
private def state433 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241]
private def state434 : State := follow initial [383,487,607,751,1531,3061,6121,8191,15583,63127]
private def pick434 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3813 then some (quoteOffer s 783487 5234439 0 2 0 [(127,7),(6121,7),(8191,20),(15583,11)]) else none
private def state435 : State := follow initial [383,487,607,751,1531,3061,6121,8191,15583,131071,190753,262111]
private def pick435 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7587 then some (quoteOffer s 1048573 33245461 0 2 0 [(13,11),(607,6),(6121,13),(15583,72),(131071,32)]) else 
  if tag=1770 then some (quoteOffer s 4194271 43093699 0 2 0 [(607,7),(6121,17),(524287,11),(1620631,14)]) else 
  if tag=647 then some (quoteOffer s 4194271 42057251 0 2 0 [(13,7),(607,7),(6121,17),(131071,7),(190753,5),(524287,11)]) else 
  if tag=6851 then some (quoteOffer s 7430893 120609333 0 2 0 [(6121,39),(524287,29),(1620631,38),(4194271,15)]) else 
  if tag=496 then some (quoteOffer s 4194271 56127407 0 4 0 [(13,12),(607,17),(6121,45),(190753,12),(524287,27),(4194271,14)]) else none
private def state436 : State := follow initial [383,487,607,751,1531,3061,6121,8191,15583]
private def pick436 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1465 then some (quoteOffer s 262111 1639787 524286 2 0 [(13,9),(6121,9),(8191,7),(15583,9)]) else 
  if tag=3570 then some (quoteOffer s 405157 1914813 524286 2 0 [(6121,10),(8191,8)]) else 
  if tag=3727 then some (quoteOffer s 405157 3969349 524286 2 0 [(127,6),(6121,21),(15583,8),(262111,31)]) else 
  if tag=3524 then some (quoteOffer s 524287 3963667 0 2 0 [(6121,21),(8191,16),(15583,8)]) else 
  if tag=886 then some (quoteOffer s 524287 3543393 0 2 0 [(127,5),(6121,19),(8191,14),(15583,8),(524287,14)]) else 
  if tag=3095 then some (quoteOffer s 783487 11149569 0 2 0 [(13,8),(8191,46),(15583,23),(131071,11),(524287,43)]) else 
  if tag=359 then some (quoteOffer s 524287 4650021 0 2 0 [(127,6),(6121,24),(15583,10),(131071,5)]) else 
  if tag=1712 then some (quoteOffer s 524287 10229761 0 2 0 [(13,8),(127,15),(607,7),(751,8),(6121,53),(15583,21),(131071,10),(524287,40)]) else 
  if tag=723 then some (quoteOffer s 524287 8040741 0 2 0 [(127,11),(751,6),(6121,42),(8191,31),(131071,8),(524287,31)]) else 
  if tag=2428 then some (quoteOffer s 783487 6572289 0 16 0 [(13,35),(127,70),(607,35),(751,35),(6121,67),(15583,106),(131071,51),(524287,201)]) else 
  if tag=2601 then some (quoteOffer s 851863 40686025 0 2 0 [(13,13),(607,9),(8191,156),(15583,88),(131071,39),(190753,5),(524287,156)]) else 
  if tag=2826 then some (quoteOffer s 783487 16240837 0 2 0 [(13,12),(127,12),(607,10),(751,14),(15583,33),(131071,16),(524287,62)]) else none
private def state437 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,50647,101293,524287]
private def state438 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,50647,131071,262111,524287]
private def pick438 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4006 then some (quoteOffer s 33292033 757566369 0 2 0 [(127,5),(19423,6),(131071,46),(6152191,62)]) else none
private def state439 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,50647,131071]
private def state440 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,50647]
private def pick440 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3050 then some (quoteOffer s 783487 10986713 0 2 0 [(127,15),(751,8),(6121,15),(8191,42),(524287,42)]) else 
  if tag=588 then some (quoteOffer s 524287 8261601 0 2 0 [(6121,43),(8191,32),(524287,32)]) else none
private def state441 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,131071]
private def pick441 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1257 then some (quoteOffer s 202591 1480883 524286 2 0 [(6121,8),(8191,23)]) else 
  if tag=2564 then some (quoteOffer s 262111 1944069 524286 2 0 [(13,5),(487,5),(6121,10),(8191,8)]) else 
  if tag=395 then some (quoteOffer s 202591 9922501 524286 2 0 [(13,26),(487,24),(6121,51),(8191,152),(131071,10)]) else 
  if tag=2706 then some (quoteOffer s 202591 3261605 524286 2 0 [(127,5),(6121,17),(8191,50)]) else 
  if tag=694 then some (quoteOffer s 262111 4603741 524286 2 0 [(127,6),(6121,24),(8191,18),(131071,5)]) else 
  if tag=2469 then some (quoteOffer s 524221 4773181 524286 2 0 [(13,12),(127,7),(487,12),(6121,25),(131071,5)]) else 
  if tag=3091 then some (quoteOffer s 524287 2979335 0 2 0 [(13,8),(487,8),(6121,16),(8191,12),(524287,12)]) else 
  if tag=246 then some (quoteOffer s 524287 8480733 0 2 0 [(6121,44),(8191,33),(131071,9),(524287,33)]) else 
  if tag=309 then some (quoteOffer s 524287 8324061 0 2 0 [(13,21),(487,21),(6121,43),(131071,8),(155383,5),(524287,32)]) else 
  if tag=625 then some (quoteOffer s 524287 3398883 0 2 0 [(13,9),(127,5),(487,9),(6121,18),(524287,13)]) else none
private def state442 : State := follow initial [383,487,607,751,1531,3061,6121,8191]
private def pick442 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1525 then some (quoteOffer s 202591 2292171 524286 2 0 [(13,6),(487,6),(6121,12)]) else 
  if tag=3896 then some (quoteOffer s 202591 2787165 524286 2 0 [(13,7),(487,7),(6121,15),(8191,43)]) else 
  if tag=1386 then some (quoteOffer s 202591 2750473 524286 2 0 [(6121,15),(8191,42)]) else 
  if tag=3513 then some (quoteOffer s 524287 3883081 0 2 0 [(13,10),(487,10),(6121,20),(524287,15)]) else 
  if tag=2027 then some (quoteOffer s 6152191 1262917381 0 2 0 [(127,58),(16381,151),(131071,95),(6152191,103)]) else none
private def state443 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,391711,1994623,6152191,196870111]
private def state444 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,391711,1994623,6152191]
private def state445 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1566847,1994623,6152191,67108351,536866807]
private def pick445 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=534 then some (quoteOffer s 3489654271 52921148105 0 2 0 [(13,8),(127,50),(1566847,5),(1994623,52),(6152191,17),(536866807,8)]) else 
  if tag=849 then some (quoteOffer s 4084987903 53003952395 0 2 0 [(6152191,17),(872413567,8),(1262961151,21)]) else none
private def state446 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1566847,1994623,6152191,67108351]
private def state447 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1566847,1994623,6152191]
private def pick447 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3732 then some (quoteOffer s 196870111 12092614045 2147483646 2 0 [(13,39),(127,53),(19423,104),(131071,6),(524287,27),(1994623,196)]) else none
private def state448 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1994623,3109213,4194271,6152191,16777183]
private def state449 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287]
private def pick449 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=590 then some (quoteOffer s 32319871 219309653 0 2 0 [(13,15),(127,9),(131071,18),(1566847,8),(1994623,7)]) else 
  if tag=6792 then some (quoteOffer s 13631383 388836189 0 16 0 [(13,232),(127,117),(12241,137),(19423,154),(131071,258),(6152191,253)]) else 
  if tag=5406 then some (quoteOffer s 13631383 107000755 0 4 0 [(13,14),(19423,14),(131071,13),(524287,52),(1994623,9),(6152191,18)]) else 
  if tag=6823 then some (quoteOffer s 16777183 141455669 0 2 0 [(13,11),(19423,7),(1566847,7),(4194271,17),(6152191,12)]) else 
  if tag=5376 then some (quoteOffer s 6152191 95317411 0 2 0 [(13,6),(19423,6),(524287,23),(4194271,12),(6152191,8)]) else 
  if tag=1155 then some (quoteOffer s 33292033 651541341 0 2 0 [(13,46),(127,5),(19423,11),(131071,39),(1566847,19),(1994623,19)]) else 
  if tag=1118 then some (quoteOffer s 33554167 2203500325 2147483646 2 0 [(13,109),(19423,36),(524287,6),(1994623,62),(4194271,10),(6152191,180)]) else 
  if tag=3847 then some (quoteOffer s 16777183 358472149 0 2 0 [(13,31),(19423,14),(1566847,14),(4194271,43),(6152191,30)]) else 
  if tag=7356 then some (quoteOffer s 49217527 1055357937 0 2 0 [(13,52),(19423,18),(1994623,30),(6152191,22)]) else 
  if tag=5581 then some (quoteOffer s 16777183 430571265 0 2 0 [(12241,18),(4194271,52),(6152191,35)]) else none
private def state450 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,155383,524287]
private def state451 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423]
private def pick451 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3899 then some (quoteOffer s 1566847 11147903 0 256 0 [(13,587),(127,918),(751,928),(12241,918),(15583,2936),(131071,1361)]) else 
  if tag=3195 then some (quoteOffer s 524287 7234849 0 2 0 [(127,5),(751,5),(12241,19),(15583,15)]) else none
private def state452 : State := follow initial [383,487,607,751,1531,3061,6121,12241,19423]
private def pick452 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3665 then some (quoteOffer s 97927 426519 131070 2 0 [(13,5),(127,5),(487,5),(751,5),(12241,5),(19423,11)]) else none
private def state453 : State := follow initial [383,487,607,751,1531,3061]
private def pick453 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2351 then some (quoteOffer s 47702623 2253473293 2147483646 2 0 [(487,30),(3061,14),(3301,14),(131071,135),(155383,30),(1048573,5),(6152191,184)]) else none
private def state454 : State := follow initial [383,487,607,751,1531,3301,6007,8191,15583,26407,524287,1048447,1048573,1994623,3135487]
private def pick454 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1682 then some (quoteOffer s 2147483647 68592644725 0 2 0 [(607,18),(1048447,37),(1994623,68)]) else none
private def state455 : State := follow initial [383,487,607,751,1531,3301,6007,8191,15583,26407]
private def pick455 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2823 then some (quoteOffer s 524287 13527797 0 2 0 [(1531,18),(8191,52),(15583,28),(26407,5)]) else none
private def state456 : State := follow initial [383,487,607,751,1531,3301,6007,8191,16381,26407,131071]
private def pick456 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2310 then some (quoteOffer s 23859103 316409113 0 2 0 [(487,5),(607,20),(6007,26),(16381,38),(26407,20),(131071,19)]) else 
  if tag=3651 then some (quoteOffer s 33548287 581661497 0 2 0 [(487,8),(607,8),(6007,48),(131071,35),(13520383,22)]) else none
private def state457 : State := follow initial [383,487,607,751,1531,3301,6007,8191,19423,26407,131071,155383,524287,1048447]
private def pick457 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1789 then some (quoteOffer s 49209343 814051689 0 2 0 [(487,11),(131071,49),(155383,11),(3135487,33),(13520383,31)]) else 
  if tag=320 then some (quoteOffer s 67108351 513132895 0 2 0 [(487,7),(155383,7),(3135487,21),(13520383,19)]) else none
private def state458 : State := follow initial [383,487,607,751,1531,3301,6007,8191,19423,26407,131071]
private def pick458 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2430 then some (quoteOffer s 49209343 813103421 0 2 0 [(487,11),(131071,49),(155383,11),(3135487,33),(13520383,31)]) else 
  if tag=3571 then some (quoteOffer s 23859103 447182937 0 2 0 [(487,6),(1531,9),(6007,37),(8191,9),(155383,6),(4194271,54),(13520383,17)]) else 
  if tag=1709 then some (quoteOffer s 67108351 512379563 0 2 0 [(487,7),(155383,7),(3135487,21),(13520383,19)]) else none
private def state459 : State := follow initial [383,487,607,751,1531,3301,6007,8191,19423]
private def state460 : State := follow initial [383,487,607,751,1531,3301,6007]
private def pick460 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1079 then some (quoteOffer s 7292497 42516035 0 2 0 [(487,9),(607,9),(16381,6),(26407,13),(524287,11)]) else none
private def state461 : State := follow initial [383,487,607,751,1531,3301,8191]
private def state462 : State := follow initial [383,487,607,1213,1531,3061,3301,6121,8191,12241,15583]
private def pick462 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=162 then some (quoteOffer s 131071 3890793 524286 4 0 [(47,41),(12241,80),(15583,16)]) else 
  if tag=4028 then some (quoteOffer s 1994623 419504857 0 16 0 [(16381,401),(24481,1071),(26407,993),(524287,801),(1994623,53)]) else none
private def state463 : State := follow initial [383,487,607,1213,1531]
private def pick463 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3141 then some (quoteOffer s 8191 407941 131070 2 0 [(487,105),(3301,62),(6121,134)]) else 
  if tag=1329 then some (quoteOffer s 8191 121509 0 2 0 [(13,7),(47,6),(487,32),(6121,40),(8191,30)]) else 
  if tag=1658 then some (quoteOffer s 308101 2956785 524286 2 0 [(47,25),(487,6),(1213,6),(1663,14),(12241,31)]) else 
  if tag=1842 then some (quoteOffer s 312643 5092169 524286 16 0 [(47,212),(127,41),(487,69),(1213,69),(1663,57),(131071,39)]) else 
  if tag=500 then some (quoteOffer s 308101 9097297 524286 2 0 [(47,77),(1663,40),(12241,93),(131071,9)]) else none
private def state464 : State := follow initial [383,487,607]
private def pick464 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3647 then some (quoteOffer s 1663 134581 8190 2 0 [(487,35),(607,28),(1531,176)]) else 
  if tag=2274 then some (quoteOffer s 15583 87897 0 4 0 [(607,37),(1531,15),(8191,43)]) else none
private def state465 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607,131071,499423]
private def pick465 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2794 then some (quoteOffer s 2147483647 13478725145 0 2 0 [(127,13),(1213,8),(6007,7),(12241,11),(131071,7)]) else 
  if tag=2889 then some (quoteOffer s 2147483647 36277650841 0 2 0 [(127,35),(1213,21),(1663,9),(6007,19),(12241,30),(131071,16)]) else none
private def state466 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607,131071,524287,16777183,54493183]
private def pick466 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4089 then some (quoteOffer s 2147483647 13748198339 0 2 0 [(127,13),(1213,8),(6007,11),(12241,9),(15607,8)]) else 
  if tag=2307 then some (quoteOffer s 1604452351 9641188943 2147483646 16 0 [(127,73),(1213,42),(6007,57),(15607,47)]) else 
  if tag=3582 then some (quoteOffer s 2147483647 18004666761 0 2 0 [(127,17),(1213,10),(6007,15),(12241,12),(15607,10)]) else none
private def state467 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607,131071,524287,16777183]
private def pick467 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3437 then some (quoteOffer s 118786663 1729875577 0 2 0 [(1213,14),(1663,14),(6007,11),(12241,5),(67108351,13)]) else none
private def state468 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607]
private def pick468 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=449 then some (quoteOffer s 54493183 819427977 0 2 0 [(127,17),(1213,15),(1663,7),(6007,18),(12241,33),(131071,49)]) else 
  if tag=3983 then some (quoteOffer s 524287 12577021 0 2 0 [(127,12),(1663,19),(12241,33),(524287,48)]) else none
private def state469 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,4194271,33554167]
private def pick469 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=27 then some (quoteOffer s 802193407 10617906849 2147483646 2 0 [(751,27),(308101,18),(33554167,40),(63926143,6)]) else none
private def state470 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,6152191,9859231,63926143]
private def state471 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,6152191,9859231]
private def state472 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,6152191,12534271]
private def state473 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,4194271,9859231,33554167]
private def state474 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,4194271]
private def state475 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,6152191,9859231,16777183,49217527]
private def state476 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,6152191,9859231]
private def pick476 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=54 then some (quoteOffer s 67108351 644859739 0 2 0 [(1663,12),(8191,12),(24481,13),(6152191,14),(9859231,9)]) else 
  if tag=3842 then some (quoteOffer s 54493183 789610429 0 2 0 [(1663,15),(8191,15),(24481,16),(131071,48),(9859231,11),(49217527,33)]) else 
  if tag=2893 then some (quoteOffer s 108973063 848757403 0 2 0 [(24481,17),(6152191,18),(9859231,11),(67108351,7)]) else 
  if tag=2979 then some (quoteOffer s 108973063 1897176245 0 2 0 [(24481,38),(6152191,39),(9859231,25),(67108351,15)]) else none
private def state477 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,1048447]
private def pick477 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2274 then some (quoteOffer s 9859231 200068597 0 2 0 [(1663,15),(24481,64),(4194271,24),(6152191,17)]) else 
  if tag=1414 then some (quoteOffer s 33554167 3259792309 2147483646 2 0 [(24481,66),(6152191,265),(9859231,42)]) else none
private def state478 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101]
private def pick478 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3945 then some (quoteOffer s 12534271 190255505 0 2 0 [(751,8),(1663,14),(8191,8),(131071,12),(499423,12)]) else 
  if tag=3410 then some (quoteOffer s 12534271 281514277 0 2 0 [(751,11),(1663,21),(8191,13),(24481,6),(131071,17),(524287,68)]) else 
  if tag=3242 then some (quoteOffer s 12534271 170724741 0 2 0 [(751,7),(1663,13),(8191,7),(131071,11),(499423,11)]) else 
  if tag=1189 then some (quoteOffer s 12534271 130794213 0 16 0 [(751,43),(1663,77),(8191,43),(131071,63),(524287,250)]) else 
  if tag=2801 then some (quoteOffer s 16777183 558346257 0 2 0 [(1663,41),(8191,11),(131071,34),(6152191,46)]) else 
  if tag=589 then some (quoteOffer s 16777183 489426061 0 2 0 [(1663,36),(8191,9),(24481,10),(131071,30),(6152191,40)]) else 
  if tag=3385 then some (quoteOffer s 63926143 781400017 0 2 0 [(1663,15),(8191,15),(24481,16),(131071,47),(49217527,32)]) else none
private def state479 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,1689607,16777183]
private def pick479 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2576 then some (quoteOffer s 635961343 4945731997 2147483646 16 0 [(751,101),(24481,198)]) else 
  if tag=2290 then some (quoteOffer s 635961343 4530237705 2147483646 2 0 [(751,12),(24481,23)]) else 
  if tag=1718 then some (quoteOffer s 635961343 11482870009 2147483646 4 0 [(751,59),(24481,115),(499423,16),(1048447,11)]) else 
  if tag=1032 then some (quoteOffer s 635961343 11023632229 2147483646 2 0 [(751,28),(24481,55),(499423,8),(1048447,6)]) else none
private def state480 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,49217527,98435053]
private def state481 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,54493183,63926143]
private def pick481 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3447 then some (quoteOffer s 4261412863 25065373949 0 2 0 [(127,8),(1213,12),(24481,7),(131071,9),(2096893,10),(6152191,8),(63926143,13)]) else 
  if tag=1380 then some (quoteOffer s 5047943167 223299367561 0 2 0 [(127,48),(1213,90),(24481,44),(131071,97),(2096893,87),(6152191,71),(63926143,110)]) else 
  if tag=1463 then some (quoteOffer s 4261412863 28933173613 0 4 0 [(1213,23),(24481,19),(131071,19),(2096893,23),(6152191,19),(63926143,29)]) else none
private def state482 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,54493183]
private def state483 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,63926143,67108351]
private def pick483 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3472 then some (quoteOffer s 2147483647 24859153921 0 2 0 [(127,24),(1663,9),(524287,8),(6152191,8),(63926143,13)]) else 
  if tag=10424 then some (quoteOffer s 2147483647 20994247603 0 2 0 [(127,20),(1213,10),(1663,8),(524287,7),(2096893,9),(6152191,7),(63926143,11)]) else 
  if tag=16225 then some (quoteOffer s 2147483647 16685593981 0 2 0 [(127,16),(1213,8),(1663,6),(524287,5),(2096893,7),(6152191,6),(63926143,9)]) else 
  if tag=2451 then some (quoteOffer s 1302287979007 13129626371829 0 2 0 [(1213,21),(67108351,24),(196870111,9)]) else 
  if tag=10599 then some (quoteOffer s 2147483647 88071377665 0 2 0 [(1663,26),(524287,26),(6152191,28),(63926143,44),(532610821,21)]) else 
  if tag=5388 then some (quoteOffer s 2147483647 34123702393 0 2 0 [(1663,10),(524287,10),(6152191,11),(63926143,17),(532610821,9)]) else 
  if tag=797 then some (quoteOffer s 2147483647 220806326077 0 2 0 [(127,208),(1663,94),(524287,64),(6152191,71),(63926143,108)]) else 
  if tag=2959 then some (quoteOffer s 4261412863 58890253605 0 2 0 [(127,18),(1213,30),(1663,24),(524287,17),(2096893,24),(6152191,19),(63926143,29)]) else 
  if tag=5028 then some (quoteOffer s 2147483647 24994953185 0 2 0 [(127,24),(1663,9),(524287,8),(6152191,8),(63926143,13)]) else 
  if tag=45 then some (quoteOffer s 4261412863 68793190993 0 2 0 [(1213,28),(1663,20),(524287,20),(2096893,28),(6152191,22),(63926143,34)]) else none
private def state484 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191]
private def pick484 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10488 then some (quoteOffer s 67108351 7384743397 2147483646 2 0 [(127,30),(1213,77),(1663,39),(24481,148),(131071,9),(2096893,27),(6152191,151)]) else 
  if tag=12119 then some (quoteOffer s 200548351 2188365715 2147483646 4 0 [(127,17),(1213,44),(1663,25),(24481,22),(2096893,17)]) else 
  if tag=16222 then some (quoteOffer s 258204031 2110503495 0 2 0 [(127,8),(1213,14),(24481,11),(2096893,8),(67108351,16)]) else 
  if tag=6965 then some (quoteOffer s 258204031 16742117581 2147483646 2 0 [(127,68),(1213,106),(1663,6),(24481,84),(524287,5),(2096893,59),(67108351,125)]) else none
private def state485 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,12534271]
private def state486 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893]
private def pick486 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4055 then some (quoteOffer s 16777183 221893793 0 2 0 [(127,9),(1663,17),(24481,5),(131071,18),(499423,14)]) else 
  if tag=912 then some (quoteOffer s 33292033 634516325 0 2 0 [(751,8),(1213,5),(1663,47),(24481,13),(131071,38),(499423,40)]) else none
private def state487 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,3405823]
private def pick487 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3334 then some (quoteOffer s 16777183 200885219 0 2 0 [(127,9),(24481,5),(131071,17),(499423,13),(6152191,17)]) else 
  if tag=3745 then some (quoteOffer s 33292033 631960069 0 2 0 [(131071,38),(499423,40),(6152191,52)]) else 
  if tag=1844 then some (quoteOffer s 16777183 1655942725 0 2 0 [(127,53),(1213,11),(24481,34),(131071,147),(499423,104),(6152191,135)]) else 
  if tag=1549 then some (quoteOffer s 2147483647 20041810005 0 2 0 [(127,19),(751,14),(499423,14),(1048447,10)]) else none
private def state488 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,4194271,6152191,6758431,12534271]
private def pick488 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2155 then some (quoteOffer s 2147483647 77317185245 0 2 0 [(1213,16),(1048447,37),(6152191,25),(63926143,38)]) else none
private def state489 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,4194271,6152191]
private def pick489 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2861 then some (quoteOffer s 16777183 160452269 0 2 0 [(1663,12),(499423,11),(4194271,20),(6152191,14)]) else 
  if tag=2908 then some (quoteOffer s 33554167 316802671 0 16 0 [(24481,51),(499423,159),(6152191,206)]) else 
  if tag=4062 then some (quoteOffer s 16777183 1357720081 0 2 0 [(1213,13),(1663,100),(499423,85),(4194271,162),(6152191,111)]) else 
  if tag=917 then some (quoteOffer s 16777183 410026813 0 2 0 [(1663,31),(24481,9),(499423,26),(4194271,49),(6152191,34)]) else 
  if tag=744 then some (quoteOffer s 33554167 652630833 0 4 0 [(1213,11),(1663,96),(499423,82),(6152191,107)]) else 
  if tag=2092 then some (quoteOffer s 33554167 2488103545 2147483646 2 0 [(1213,16),(24481,50),(499423,156),(6152191,203),(33554167,10)]) else none
private def state490 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447]
private def pick490 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1666 then some (quoteOffer s 7287703 604439197 0 2 0 [(751,8),(1213,5),(1663,45),(24481,193),(499423,38),(524287,145),(4194271,73)]) else 
  if tag=273 then some (quoteOffer s 6758431 171658689 0 2 0 [(127,8),(1663,13),(24481,55),(131071,14),(499423,11),(524287,41),(6152191,14)]) else 
  if tag=1718 then some (quoteOffer s 12534271 267066273 0 2 0 [(1663,20),(24481,6),(499423,17),(524287,64),(4194271,32)]) else 
  if tag=2193 then some (quoteOffer s 12534271 280799601 0 2 0 [(131071,17),(499423,18),(524287,67),(6152191,23)]) else none
private def state491 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048573,4194271,6152191,6758431,12534271]
private def pick491 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2792 then some (quoteOffer s 59700861463 417675220119 0 4 0 [(1213,29),(8191,17),(6152191,17),(6758431,23),(12534271,33)]) else 
  if tag=3888 then some (quoteOffer s 12599687167 918827695645 0 2 0 [(1213,42),(8191,18),(6152191,20),(6758431,16),(12534271,36),(33554167,18)]) else none
private def state492 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048573]
private def pick492 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15860 then some (quoteOffer s 7287703 115277153 0 16 0 [(127,44),(751,38),(8191,38),(24481,295),(131071,67),(499423,58)]) else 
  if tag=15960 then some (quoteOffer s 7287703 100713439 0 4 0 [(751,9),(1663,15),(8191,9),(24481,65),(499423,13),(4194271,25)]) else 
  if tag=11521 then some (quoteOffer s 12534271 200780157 0 4 0 [(127,17),(1213,11),(8191,11),(24481,9),(131071,33),(499423,26),(6152191,33)]) else 
  if tag=9404 then some (quoteOffer s 12534271 160385237 0 2 0 [(1213,5),(1663,12),(8191,5),(499423,11),(4194271,20),(6152191,14)]) else 
  if tag=3606 then some (quoteOffer s 33554167 633030725 0 2 0 [(1213,16),(8191,16),(24481,13),(499423,40),(6152191,52)]) else 
  if tag=8213 then some (quoteOffer s 33292033 1894321057 0 2 0 [(1213,52),(8191,44),(131071,113),(499423,119),(6152191,154)]) else 
  if tag=14214 then some (quoteOffer s 33554167 226153381 0 2 0 [(1213,6),(1663,17),(8191,6),(499423,15),(6152191,19)]) else 
  if tag=5468 then some (quoteOffer s 12534271 191260723 0 2 0 [(751,8),(1213,5),(8191,9),(499423,12),(4194271,23)]) else 
  if tag=2660 then some (quoteOffer s 49217527 828383581 0 2 0 [(1213,22),(8191,21),(24481,17),(499423,52),(6152191,17)]) else 
  if tag=8565 then some (quoteOffer s 33292033 2195255077 2147483646 2 0 [(1213,61),(8191,51),(499423,138),(1048573,5),(6152191,179)]) else 
  if tag=4625 then some (quoteOffer s 33554167 534124249 0 2 0 [(1213,11),(1663,40),(8191,17),(499423,34),(6152191,44)]) else 
  if tag=2624 then some (quoteOffer s 1073733343 14650196233 2147483646 2 0 [(127,14),(751,38),(1048573,28),(63926143,8)]) else none
private def state493 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071]
private def pick493 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2345 then some (quoteOffer s 524287 7222013 0 2 0 [(127,7),(751,5),(1663,11),(8191,28),(131071,7)]) else 
  if tag=392 then some (quoteOffer s 3405823 46418049 0 2 0 [(127,14),(751,31),(1213,13),(1663,14),(24481,15),(131071,45)]) else 
  if tag=1067 then some (quoteOffer s 3405823 162064717 0 2 0 [(127,46),(751,106),(1213,44),(1663,51),(8191,7),(24481,52),(131071,155),(499423,11),(524287,39)]) else 
  if tag=3458 then some (quoteOffer s 2096893 15488653 0 2 0 [(127,5),(751,11),(1213,5),(1663,19),(24481,5),(131071,15)]) else 
  if tag=84 then some (quoteOffer s 2096893 16433279 0 2 0 [(127,5),(751,11),(1213,5),(1663,20),(24481,6),(131071,16)]) else 
  if tag=1830 then some (quoteOffer s 1048573 32865149 0 2 0 [(127,25),(751,22),(1213,10),(1663,54),(24481,11),(131071,32)]) else 
  if tag=3318 then some (quoteOffer s 3405823 55949797 0 2 0 [(751,37),(1213,16),(24481,18),(131071,54)]) else 
  if tag=2865 then some (quoteOffer s 3405823 51049429 0 2 0 [(127,16),(751,34),(1213,15),(1663,16),(24481,17),(131071,49)]) else 
  if tag=2161 then some (quoteOffer s 3405823 197698825 0 2 0 [(127,8),(751,129),(1213,53),(8191,9),(24481,64),(131071,189),(499423,13),(524287,48)]) else 
  if tag=3612 then some (quoteOffer s 2096893 37993177 0 2 0 [(127,12),(751,25),(1213,11),(1663,45),(24481,13),(131071,37)]) else 
  if tag=850 then some (quoteOffer s 2096893 39989109 0 2 0 [(127,12),(751,26),(1213,11),(1663,47),(24481,13),(131071,39),(524287,10)]) else 
  if tag=3556 then some (quoteOffer s 4194271 70573649 0 2 0 [(127,21),(751,46),(1213,20),(1663,22),(24481,23),(131071,5)]) else 
  if tag=3639 then some (quoteOffer s 3405823 61529629 0 2 0 [(751,41),(1213,17),(24481,20),(131071,59)]) else 
  if tag=3373 then some (quoteOffer s 635961343 3712231469 2147483646 2 0 [(1213,6),(8191,6),(24481,19),(190753,5),(33554167,14)]) else none
private def state494 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,262111,308101,499423,524221,524287,6152191]
private def pick494 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=83 then some (quoteOffer s 16777183 1695239125 0 2 0 [(1663,125),(24481,34),(499423,107),(6152191,138)]) else none
private def state495 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,262111]
private def state496 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481]
private def pick496 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=916 then some (quoteOffer s 524287 4320421 0 2 0 [(127,5),(1663,6),(8191,17),(524287,17)]) else none
private def state497 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,16381,24481,131071,190753,524287]
private def pick497 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2647 then some (quoteOffer s 18932503 356961897 0 2 0 [(1663,27),(1951,12),(16381,43),(24481,8),(4194271,43)]) else 
  if tag=2716 then some (quoteOffer s 3995647 275127409 0 2 0 [(16381,33),(24481,88),(131071,263),(524287,66)]) else none
private def state498 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,16381]
private def pick498 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=19072 then some (quoteOffer s 3405823 164148769 0 2 0 [(751,107),(1663,13),(16381,20),(24481,53),(131071,157),(249727,6),(308101,67)]) else 
  if tag=25965 then some (quoteOffer s 1048573 33154877 0 16 0 [(127,198),(751,173),(1213,73),(1663,431),(24481,85),(131071,253),(524287,64)]) else 
  if tag=22863 then some (quoteOffer s 1048573 11720279 0 2 0 [(751,8),(1663,14),(1951,12),(131071,12),(308101,5)]) else 
  if tag=22054 then some (quoteOffer s 3405823 51748405 0 2 0 [(127,16),(751,34),(1213,15),(1663,16),(16381,7),(24481,17),(131071,50)]) else 
  if tag=12037 then some (quoteOffer s 1048573 97592125 0 2 0 [(751,64),(1663,115),(1951,98),(16381,12),(24481,32),(131071,94),(308101,40)]) else 
  if tag=27508 then some (quoteOffer s 3405823 62547925 0 2 0 [(751,41),(1213,18),(16381,8),(24481,20),(131071,60)]) else none
private def state499 : State := follow initial [383,607,751,1213,1531,1663,1951,3061]
private def pick499 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=997 then some (quoteOffer s 249727 1228129 524286 16 0 [(127,64),(1213,64),(6121,51),(8191,150)]) else 
  if tag=1830 then some (quoteOffer s 131071 862355 524286 2 0 [(127,10),(751,9),(1213,6),(8191,14),(12241,9),(15607,7)]) else 
  if tag=576 then some (quoteOffer s 262111 3689409 524286 2 0 [(127,25),(1213,24),(1663,5),(6121,19),(8191,15)]) else 
  if tag=1696 then some (quoteOffer s 308101 1828749 524286 2 0 [(6121,10),(262111,14)]) else 
  if tag=2591 then some (quoteOffer s 131071 2211565 524286 4 0 [(127,57),(751,37),(1213,29),(8191,68),(15607,36)]) else 
  if tag=1538 then some (quoteOffer s 308101 4477125 524286 2 0 [(127,7),(1663,6),(6121,23),(131071,5),(262111,35)]) else 
  if tag=2358 then some (quoteOffer s 308101 3865301 524286 2 0 [(1663,5),(6121,20),(262111,30)]) else none
private def state500 : State := follow initial [383,607,751,1213,1531,1951,3061,3301]
private def pick500 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=352 then some (quoteOffer s 8191 123477 0 2 0 [(1951,32),(3301,19),(6121,41)]) else none
private def state501 : State := follow initial [383,607,751]
private def pick501 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2698 then some (quoteOffer s 3301 40065 8190 4 0 [(13,24),(61,28),(127,10),(751,54),(3061,53)]) else 
  if tag=846 then some (quoteOffer s 6007 192553 8190 2 0 [(61,36),(127,15),(751,5),(3061,126)]) else 
  if tag=200 then some (quoteOffer s 6007 58949 8190 16 0 [(1951,121),(3061,309)]) else 
  if tag=1192 then some (quoteOffer s 6007 24459 8190 4 0 [(607,11),(1951,13),(3061,32)]) else 
  if tag=1687 then some (quoteOffer s 6007 168109 8190 2 0 [(607,35),(1951,44),(3061,110)]) else 
  if tag=3265 then some (quoteOffer s 8191 131969 131070 2 0 [(61,24),(127,11),(6121,44),(8191,33)]) else 
  if tag=3636 then some (quoteOffer s 8191 56761 0 2 0 [(1951,15),(6121,19),(8191,14)]) else none
private def pick502 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3508 then some (quoteOffer s 563 23389 8190 16 0 [(13,451),(19,1236),(61,384),(127,100),(563,333)]) else 
  if tag=3724 then some (quoteOffer s 751 8753 8190 4 48 [(13,43),(61,36),(127,45),(607,58)]) else 
  if tag=710 then some (quoteOffer s 751 4197 0 2 14 [(13,11),(19,9),(61,9),(127,9)]) else 
  if tag=677 then some (quoteOffer s 751 7411 0 4 0 [(13,36),(19,9),(47,9),(127,9),(383,39)]) else 
  if tag=1928 then some (quoteOffer s 1213 13557 8190 2 0 [(13,33),(61,28),(127,9),(383,36)]) else 
  if tag=1792 then some (quoteOffer s 751 12713 8190 2 0 [(13,31),(61,27),(127,8),(383,34),(751,9)]) else 
  if tag=3183 then some (quoteOffer s 1663 27337 8190 2 0 [(13,17),(127,17),(487,8),(751,19),(1531,36)]) else 
  if tag=1080 then some (quoteOffer s 1663 110245 8190 2 0 [(19,8),(487,29),(751,74),(1531,145)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state391,state501,state80,state314,state186,state88,state93,state67,state287,state274] := by
  have checked64 : impossible state64 := replay [] True.intro pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [state64] ⟨checked64,True.intro⟩ (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state65,state66] ⟨checked65,checked66,True.intro⟩ (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro (fun _ => none) state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state69] ⟨checked69,True.intro⟩ pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state71,state72] ⟨checked71,checked72,True.intro⟩ pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state70,state73] ⟨checked70,checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [state74,state75,state76] ⟨checked74,checked75,checked76,True.intro⟩ pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state68,state78,state79] ⟨checked68,checked78,checked79,True.intro⟩ pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state82,state83] ⟨checked82,checked83,True.intro⟩ (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state85] ⟨checked85,True.intro⟩ pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state81,state84,state86,state87] ⟨checked81,checked84,checked86,checked87,True.intro⟩ (fun _ => none) state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state89] ⟨checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state90,state92] ⟨checked90,checked92,True.intro⟩ (fun _ => none) state93 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro (fun _ => none) state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state176,state177,state178] ⟨checked176,checked177,checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [] True.intro (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [state182] ⟨checked182,True.intro⟩ pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro (fun _ => none) state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state184] ⟨checked184,True.intro⟩ pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state181,state183,state185] ⟨checked181,checked183,checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro (fun _ => none) state274 (by decide +kernel)
  have checked285 : impossible state285 := replay [] True.intro (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state285] ⟨checked285,True.intro⟩ (fun _ => none) state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [state286] ⟨checked286,True.intro⟩ (fun _ => none) state287 (by decide +kernel)
  have checked303 : impossible state303 := replay [] True.intro (fun _ => none) state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro pick304 state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [] True.intro (fun _ => none) state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [state304,state305] ⟨checked304,checked305,True.intro⟩ pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [] True.intro (fun _ => none) state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [] True.intro (fun _ => none) state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [state307,state308] ⟨checked307,checked308,True.intro⟩ pick309 state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [] True.intro (fun _ => none) state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [] True.intro (fun _ => none) state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [state311] ⟨checked311,True.intro⟩ pick312 state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [state309,state310,state312] ⟨checked309,checked310,checked312,True.intro⟩ pick313 state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [state303,state306,state313] ⟨checked303,checked306,checked313,True.intro⟩ pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro (fun _ => none) state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [state315] ⟨checked315,True.intro⟩ pick316 state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro (fun _ => none) state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [state317] ⟨checked317,True.intro⟩ (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [] True.intro pick319 state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [] True.intro pick320 state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro (fun _ => none) state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [] True.intro (fun _ => none) state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [state320,state321,state322] ⟨checked320,checked321,checked322,True.intro⟩ pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [state324] ⟨checked324,True.intro⟩ pick325 state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [state319,state323,state325] ⟨checked319,checked323,checked325,True.intro⟩ pick326 state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [] True.intro pick327 state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [] True.intro pick328 state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [state327,state328] ⟨checked327,checked328,True.intro⟩ pick329 state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro pick330 state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [state329,state330] ⟨checked329,checked330,True.intro⟩ pick331 state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [] True.intro pick332 state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [state331,state332] ⟨checked331,checked332,True.intro⟩ pick333 state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [] True.intro pick334 state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [] True.intro pick335 state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [state334,state335] ⟨checked334,checked335,True.intro⟩ pick336 state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [state336] ⟨checked336,True.intro⟩ pick337 state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [] True.intro (fun _ => none) state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [] True.intro pick339 state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [state339] ⟨checked339,True.intro⟩ pick340 state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [] True.intro (fun _ => none) state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [state338,state340,state341] ⟨checked338,checked340,checked341,True.intro⟩ pick342 state342 (by decide +kernel)
  have checked343 : impossible state343 := replay [state342] ⟨checked342,True.intro⟩ pick343 state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state318,state326,state333,state337,state343] ⟨checked318,checked326,checked333,checked337,checked343,True.intro⟩ pick344 state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [] True.intro (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [] True.intro pick346 state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [] True.intro (fun _ => none) state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [] True.intro pick348 state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [] True.intro pick349 state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [state348,state349] ⟨checked348,checked349,True.intro⟩ pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [state346,state347,state350] ⟨checked346,checked347,checked350,True.intro⟩ pick351 state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [] True.intro (fun _ => none) state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [state352] ⟨checked352,True.intro⟩ pick353 state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [state345,state351,state353] ⟨checked345,checked351,checked353,True.intro⟩ pick354 state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [] True.intro pick355 state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [state355] ⟨checked355,True.intro⟩ pick356 state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [] True.intro pick357 state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [] True.intro pick358 state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [state358] ⟨checked358,True.intro⟩ pick359 state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [state359] ⟨checked359,True.intro⟩ pick360 state360 (by decide +kernel)
  have checked361 : impossible state361 := replay [] True.intro pick361 state361 (by decide +kernel)
  have checked362 : impossible state362 := replay [state361] ⟨checked361,True.intro⟩ pick362 state362 (by decide +kernel)
  have checked363 : impossible state363 := replay [state356,state357,state360,state362] ⟨checked356,checked357,checked360,checked362,True.intro⟩ pick363 state363 (by decide +kernel)
  have checked364 : impossible state364 := replay [] True.intro (fun _ => none) state364 (by decide +kernel)
  have checked365 : impossible state365 := replay [state364] ⟨checked364,True.intro⟩ pick365 state365 (by decide +kernel)
  have checked366 : impossible state366 := replay [state363,state365] ⟨checked363,checked365,True.intro⟩ pick366 state366 (by decide +kernel)
  have checked367 : impossible state367 := replay [] True.intro (fun _ => none) state367 (by decide +kernel)
  have checked368 : impossible state368 := replay [] True.intro (fun _ => none) state368 (by decide +kernel)
  have checked369 : impossible state369 := replay [state368] ⟨checked368,True.intro⟩ pick369 state369 (by decide +kernel)
  have checked370 : impossible state370 := replay [state369] ⟨checked369,True.intro⟩ pick370 state370 (by decide +kernel)
  have checked371 : impossible state371 := replay [state367,state370] ⟨checked367,checked370,True.intro⟩ pick371 state371 (by decide +kernel)
  have checked372 : impossible state372 := replay [state316,state344,state354,state366,state371] ⟨checked316,checked344,checked354,checked366,checked371,True.intro⟩ pick372 state372 (by decide +kernel)
  have checked373 : impossible state373 := replay [] True.intro pick373 state373 (by decide +kernel)
  have checked374 : impossible state374 := replay [state373] ⟨checked373,True.intro⟩ pick374 state374 (by decide +kernel)
  have checked375 : impossible state375 := replay [state374] ⟨checked374,True.intro⟩ pick375 state375 (by decide +kernel)
  have checked376 : impossible state376 := replay [] True.intro pick376 state376 (by decide +kernel)
  have checked377 : impossible state377 := replay [] True.intro (fun _ => none) state377 (by decide +kernel)
  have checked378 : impossible state378 := replay [] True.intro pick378 state378 (by decide +kernel)
  have checked379 : impossible state379 := replay [state377,state378] ⟨checked377,checked378,True.intro⟩ (fun _ => none) state379 (by decide +kernel)
  have checked380 : impossible state380 := replay [] True.intro (fun _ => none) state380 (by decide +kernel)
  have checked381 : impossible state381 := replay [state380] ⟨checked380,True.intro⟩ (fun _ => none) state381 (by decide +kernel)
  have checked382 : impossible state382 := replay [] True.intro pick382 state382 (by decide +kernel)
  have checked383 : impossible state383 := replay [] True.intro pick383 state383 (by decide +kernel)
  have checked384 : impossible state384 := replay [state379,state381,state382,state383] ⟨checked379,checked381,checked382,checked383,True.intro⟩ pick384 state384 (by decide +kernel)
  have checked385 : impossible state385 := replay [] True.intro (fun _ => none) state385 (by decide +kernel)
  have checked386 : impossible state386 := replay [state385] ⟨checked385,True.intro⟩ pick386 state386 (by decide +kernel)
  have checked387 : impossible state387 := replay [state375,state376,state384,state386] ⟨checked375,checked376,checked384,checked386,True.intro⟩ pick387 state387 (by decide +kernel)
  have checked388 : impossible state388 := replay [] True.intro pick388 state388 (by decide +kernel)
  have checked389 : impossible state389 := replay [] True.intro pick389 state389 (by decide +kernel)
  have checked390 : impossible state390 := replay [state389] ⟨checked389,True.intro⟩ pick390 state390 (by decide +kernel)
  have checked391 : impossible state391 := replay [state372,state387,state388,state390] ⟨checked372,checked387,checked388,checked390,True.intro⟩ pick391 state391 (by decide +kernel)
  have checked465 : impossible state465 := replay [] True.intro pick465 state465 (by decide +kernel)
  have checked466 : impossible state466 := replay [] True.intro pick466 state466 (by decide +kernel)
  have checked467 : impossible state467 := replay [state466] ⟨checked466,True.intro⟩ pick467 state467 (by decide +kernel)
  have checked468 : impossible state468 := replay [state465,state467] ⟨checked465,checked467,True.intro⟩ pick468 state468 (by decide +kernel)
  have checked469 : impossible state469 := replay [] True.intro pick469 state469 (by decide +kernel)
  have checked470 : impossible state470 := replay [] True.intro (fun _ => none) state470 (by decide +kernel)
  have checked471 : impossible state471 := replay [state470] ⟨checked470,True.intro⟩ (fun _ => none) state471 (by decide +kernel)
  have checked472 : impossible state472 := replay [] True.intro (fun _ => none) state472 (by decide +kernel)
  have checked473 : impossible state473 := replay [] True.intro (fun _ => none) state473 (by decide +kernel)
  have checked474 : impossible state474 := replay [state473] ⟨checked473,True.intro⟩ (fun _ => none) state474 (by decide +kernel)
  have checked475 : impossible state475 := replay [] True.intro (fun _ => none) state475 (by decide +kernel)
  have checked476 : impossible state476 := replay [state475] ⟨checked475,True.intro⟩ pick476 state476 (by decide +kernel)
  have checked477 : impossible state477 := replay [] True.intro pick477 state477 (by decide +kernel)
  have checked478 : impossible state478 := replay [state469,state471,state472,state474,state476,state477] ⟨checked469,checked471,checked472,checked474,checked476,checked477,True.intro⟩ pick478 state478 (by decide +kernel)
  have checked479 : impossible state479 := replay [] True.intro pick479 state479 (by decide +kernel)
  have checked480 : impossible state480 := replay [] True.intro (fun _ => none) state480 (by decide +kernel)
  have checked481 : impossible state481 := replay [] True.intro pick481 state481 (by decide +kernel)
  have checked482 : impossible state482 := replay [state481] ⟨checked481,True.intro⟩ (fun _ => none) state482 (by decide +kernel)
  have checked483 : impossible state483 := replay [] True.intro pick483 state483 (by decide +kernel)
  have checked484 : impossible state484 := replay [state480,state482,state483] ⟨checked480,checked482,checked483,True.intro⟩ pick484 state484 (by decide +kernel)
  have checked485 : impossible state485 := replay [] True.intro (fun _ => none) state485 (by decide +kernel)
  have checked486 : impossible state486 := replay [state484,state485] ⟨checked484,checked485,True.intro⟩ pick486 state486 (by decide +kernel)
  have checked487 : impossible state487 := replay [] True.intro pick487 state487 (by decide +kernel)
  have checked488 : impossible state488 := replay [] True.intro pick488 state488 (by decide +kernel)
  have checked489 : impossible state489 := replay [state488] ⟨checked488,True.intro⟩ pick489 state489 (by decide +kernel)
  have checked490 : impossible state490 := replay [state479,state486,state487,state489] ⟨checked479,checked486,checked487,checked489,True.intro⟩ pick490 state490 (by decide +kernel)
  have checked491 : impossible state491 := replay [] True.intro pick491 state491 (by decide +kernel)
  have checked492 : impossible state492 := replay [state491] ⟨checked491,True.intro⟩ pick492 state492 (by decide +kernel)
  have checked493 : impossible state493 := replay [state478,state490,state492] ⟨checked478,checked490,checked492,True.intro⟩ pick493 state493 (by decide +kernel)
  have checked494 : impossible state494 := replay [] True.intro pick494 state494 (by decide +kernel)
  have checked495 : impossible state495 := replay [state494] ⟨checked494,True.intro⟩ (fun _ => none) state495 (by decide +kernel)
  have checked496 : impossible state496 := replay [state493,state495] ⟨checked493,checked495,True.intro⟩ pick496 state496 (by decide +kernel)
  have checked497 : impossible state497 := replay [] True.intro pick497 state497 (by decide +kernel)
  have checked498 : impossible state498 := replay [state497] ⟨checked497,True.intro⟩ pick498 state498 (by decide +kernel)
  have checked499 : impossible state499 := replay [state468,state496,state498] ⟨checked468,checked496,checked498,True.intro⟩ pick499 state499 (by decide +kernel)
  have checked500 : impossible state500 := replay [] True.intro pick500 state500 (by decide +kernel)
  have checked501 : impossible state501 := replay [state499,state500] ⟨checked499,checked500,True.intro⟩ pick501 state501 (by decide +kernel)
  exact ⟨checked391,checked501,checked80,checked314,checked186,checked88,checked93,checked67,checked287,checked274,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state165,state464,state174,state10,state302,state417,state292,state63,state293,state175,state271] := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [state1] ⟨checked1,True.intro⟩ pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state3] ⟨checked3,True.intro⟩ pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state5] ⟨checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state2,state4,state6] ⟨checked2,checked4,checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state0,state7] ⟨checked0,checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state8,state9] ⟨checked8,checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state61,state62] ⟨checked61,checked62,True.intro⟩ pick63 state63 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro (fun _ => none) state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state94] ⟨checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state98] ⟨checked98,True.intro⟩ (fun _ => none) state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state103] ⟨checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [] True.intro (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state105,state106] ⟨checked105,checked106,True.intro⟩ pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro (fun _ => none) state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state108] ⟨checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [state102,state104,state107,state109,state111] ⟨checked102,checked104,checked107,checked109,checked111,True.intro⟩ pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state113] ⟨checked113,True.intro⟩ (fun _ => none) state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro (fun _ => none) state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state112,state114,state115,state116] ⟨checked112,checked114,checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state118] ⟨checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro (fun _ => none) state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro (fun _ => none) state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state120,state121] ⟨checked120,checked121,True.intro⟩ pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro (fun _ => none) state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state122,state123] ⟨checked122,checked123,True.intro⟩ (fun _ => none) state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state124,state125] ⟨checked124,checked125,True.intro⟩ pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro (fun _ => none) state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [] True.intro pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state129] ⟨checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state127,state128,state131] ⟨checked127,checked128,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro (fun _ => none) state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state134,state135] ⟨checked134,checked135,True.intro⟩ (fun _ => none) state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state133,state136] ⟨checked133,checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state138] ⟨checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state132,state137,state139,state140] ⟨checked132,checked137,checked139,checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state145,state146] ⟨checked145,checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [state144,state147,state148] ⟨checked144,checked147,checked148,True.intro⟩ (fun _ => none) state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state143,state149] ⟨checked143,checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro (fun _ => none) state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state151,state152,state153,state154] ⟨checked151,checked152,checked153,checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state156] ⟨checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state157,state158] ⟨checked157,checked158,True.intro⟩ (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state159] ⟨checked159,True.intro⟩ pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state119,state126,state141,state142,state150,state155,state160] ⟨checked119,checked126,checked141,checked142,checked150,checked155,checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro (fun _ => none) state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state162] ⟨checked162,True.intro⟩ pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state117,state161,state163] ⟨checked117,checked161,checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state96,state97,state100,state101,state164] ⟨checked96,checked97,checked100,checked101,checked164,True.intro⟩ pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state166,state167] ⟨checked166,checked167,True.intro⟩ (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state169] ⟨checked169,True.intro⟩ pick170 state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state168,state170,state171] ⟨checked168,checked170,checked171,True.intro⟩ pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state172] ⟨checked172,True.intro⟩ pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro pick175 state175 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked288 : impossible state288 := replay [] True.intro (fun _ => none) state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [] True.intro (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [] True.intro (fun _ => none) state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [state289,state290] ⟨checked289,checked290,True.intro⟩ pick291 state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state288,state291] ⟨checked288,checked291,True.intro⟩ pick292 state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro pick293 state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state294] ⟨checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [] True.intro (fun _ => none) state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [state296] ⟨checked296,True.intro⟩ pick297 state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [state297] ⟨checked297,True.intro⟩ pick298 state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [state298] ⟨checked298,True.intro⟩ pick299 state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [] True.intro (fun _ => none) state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [state300] ⟨checked300,True.intro⟩ pick301 state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [state295,state299,state301] ⟨checked295,checked299,checked301,True.intro⟩ (fun _ => none) state302 (by decide +kernel)
  have checked412 : impossible state412 := replay [] True.intro (fun _ => none) state412 (by decide +kernel)
  have checked413 : impossible state413 := replay [state412] ⟨checked412,True.intro⟩ pick413 state413 (by decide +kernel)
  have checked414 : impossible state414 := replay [] True.intro pick414 state414 (by decide +kernel)
  have checked415 : impossible state415 := replay [] True.intro pick415 state415 (by decide +kernel)
  have checked416 : impossible state416 := replay [state415] ⟨checked415,True.intro⟩ pick416 state416 (by decide +kernel)
  have checked417 : impossible state417 := replay [state413,state414,state416] ⟨checked413,checked414,checked416,True.intro⟩ (fun _ => none) state417 (by decide +kernel)
  have checked418 : impossible state418 := replay [] True.intro pick418 state418 (by decide +kernel)
  have checked419 : impossible state419 := replay [state418] ⟨checked418,True.intro⟩ pick419 state419 (by decide +kernel)
  have checked420 : impossible state420 := replay [state419] ⟨checked419,True.intro⟩ (fun _ => none) state420 (by decide +kernel)
  have checked421 : impossible state421 := replay [] True.intro pick421 state421 (by decide +kernel)
  have checked422 : impossible state422 := replay [] True.intro pick422 state422 (by decide +kernel)
  have checked423 : impossible state423 := replay [] True.intro (fun _ => none) state423 (by decide +kernel)
  have checked424 : impossible state424 := replay [] True.intro pick424 state424 (by decide +kernel)
  have checked425 : impossible state425 := replay [] True.intro pick425 state425 (by decide +kernel)
  have checked426 : impossible state426 := replay [state422,state423,state424,state425] ⟨checked422,checked423,checked424,checked425,True.intro⟩ pick426 state426 (by decide +kernel)
  have checked427 : impossible state427 := replay [] True.intro (fun _ => none) state427 (by decide +kernel)
  have checked428 : impossible state428 := replay [] True.intro pick428 state428 (by decide +kernel)
  have checked429 : impossible state429 := replay [] True.intro (fun _ => none) state429 (by decide +kernel)
  have checked430 : impossible state430 := replay [] True.intro pick430 state430 (by decide +kernel)
  have checked431 : impossible state431 := replay [state429,state430] ⟨checked429,checked430,True.intro⟩ pick431 state431 (by decide +kernel)
  have checked432 : impossible state432 := replay [state428,state431] ⟨checked428,checked431,True.intro⟩ pick432 state432 (by decide +kernel)
  have checked433 : impossible state433 := replay [state427,state432] ⟨checked427,checked432,True.intro⟩ (fun _ => none) state433 (by decide +kernel)
  have checked434 : impossible state434 := replay [] True.intro pick434 state434 (by decide +kernel)
  have checked435 : impossible state435 := replay [] True.intro pick435 state435 (by decide +kernel)
  have checked436 : impossible state436 := replay [state434,state435] ⟨checked434,checked435,True.intro⟩ pick436 state436 (by decide +kernel)
  have checked437 : impossible state437 := replay [] True.intro (fun _ => none) state437 (by decide +kernel)
  have checked438 : impossible state438 := replay [] True.intro pick438 state438 (by decide +kernel)
  have checked439 : impossible state439 := replay [state438] ⟨checked438,True.intro⟩ (fun _ => none) state439 (by decide +kernel)
  have checked440 : impossible state440 := replay [state437,state439] ⟨checked437,checked439,True.intro⟩ pick440 state440 (by decide +kernel)
  have checked441 : impossible state441 := replay [] True.intro pick441 state441 (by decide +kernel)
  have checked442 : impossible state442 := replay [state433,state436,state440,state441] ⟨checked433,checked436,checked440,checked441,True.intro⟩ pick442 state442 (by decide +kernel)
  have checked443 : impossible state443 := replay [] True.intro (fun _ => none) state443 (by decide +kernel)
  have checked444 : impossible state444 := replay [state443] ⟨checked443,True.intro⟩ (fun _ => none) state444 (by decide +kernel)
  have checked445 : impossible state445 := replay [] True.intro pick445 state445 (by decide +kernel)
  have checked446 : impossible state446 := replay [state445] ⟨checked445,True.intro⟩ (fun _ => none) state446 (by decide +kernel)
  have checked447 : impossible state447 := replay [state446] ⟨checked446,True.intro⟩ pick447 state447 (by decide +kernel)
  have checked448 : impossible state448 := replay [] True.intro (fun _ => none) state448 (by decide +kernel)
  have checked449 : impossible state449 := replay [state447,state448] ⟨checked447,checked448,True.intro⟩ pick449 state449 (by decide +kernel)
  have checked450 : impossible state450 := replay [] True.intro (fun _ => none) state450 (by decide +kernel)
  have checked451 : impossible state451 := replay [state444,state449,state450] ⟨checked444,checked449,checked450,True.intro⟩ pick451 state451 (by decide +kernel)
  have checked452 : impossible state452 := replay [] True.intro pick452 state452 (by decide +kernel)
  have checked453 : impossible state453 := replay [state426,state442,state451,state452] ⟨checked426,checked442,checked451,checked452,True.intro⟩ pick453 state453 (by decide +kernel)
  have checked454 : impossible state454 := replay [] True.intro pick454 state454 (by decide +kernel)
  have checked455 : impossible state455 := replay [state454] ⟨checked454,True.intro⟩ pick455 state455 (by decide +kernel)
  have checked456 : impossible state456 := replay [] True.intro pick456 state456 (by decide +kernel)
  have checked457 : impossible state457 := replay [] True.intro pick457 state457 (by decide +kernel)
  have checked458 : impossible state458 := replay [state457] ⟨checked457,True.intro⟩ pick458 state458 (by decide +kernel)
  have checked459 : impossible state459 := replay [state458] ⟨checked458,True.intro⟩ (fun _ => none) state459 (by decide +kernel)
  have checked460 : impossible state460 := replay [state455,state456,state459] ⟨checked455,checked456,checked459,True.intro⟩ pick460 state460 (by decide +kernel)
  have checked461 : impossible state461 := replay [] True.intro (fun _ => none) state461 (by decide +kernel)
  have checked462 : impossible state462 := replay [] True.intro pick462 state462 (by decide +kernel)
  have checked463 : impossible state463 := replay [state462] ⟨checked462,True.intro⟩ pick463 state463 (by decide +kernel)
  have checked464 : impossible state464 := replay [state420,state421,state453,state460,state461,state463] ⟨checked420,checked421,checked453,checked460,checked461,checked463,True.intro⟩ pick464 state464 (by decide +kernel)
  exact ⟨checked165,checked464,checked174,checked10,checked302,checked417,checked292,checked63,checked293,checked175,checked271,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state247,state53,state270,state404,state283,state60,state411,state251,state273,state54,state405] := by
  have checked11 : impossible state11 := replay [] True.intro pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [] True.intro pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state13] ⟨checked13,True.intro⟩ (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state15] ⟨checked15,True.intro⟩ pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16,state17] ⟨checked16,checked17,True.intro⟩ (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state12,state14,state18] ⟨checked12,checked14,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state20] ⟨checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state19,state21,state22,state23] ⟨checked19,checked21,checked22,checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [state26,state27] ⟨checked26,checked27,True.intro⟩ (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro (fun _ => none) state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state30,state31] ⟨checked30,checked31,True.intro⟩ (fun _ => none) state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state28,state29,state32,state33] ⟨checked28,checked29,checked32,checked33,True.intro⟩ pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [state35,state36] ⟨checked35,checked36,True.intro⟩ pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro (fun _ => none) state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state34,state37,state38,state39,state40] ⟨checked34,checked37,checked38,checked39,checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro (fun _ => none) state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state43,state44] ⟨checked43,checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state42,state45] ⟨checked42,checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state46,state47,state48,state49] ⟨checked46,checked47,checked48,checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state11,state24,state25,state41,state50,state52] ⟨checked11,checked24,checked25,checked41,checked50,checked52,True.intro⟩ (fun _ => none) state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro (fun _ => none) state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state55,state56] ⟨checked55,checked56,True.intro⟩ pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro (fun _ => none) state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state57,state59] ⟨checked57,checked59,True.intro⟩ pick60 state60 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state190] ⟨checked190,True.intro⟩ pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state194] ⟨checked194,True.intro⟩ pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [] True.intro pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state197] ⟨checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state189,state192,state193,state195,state196,state198] ⟨checked189,checked192,checked193,checked195,checked196,checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state199] ⟨checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state187,state188,state200,state201,state202] ⟨checked187,checked188,checked200,checked201,checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state205] ⟨checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state206] ⟨checked206,True.intro⟩ pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [] True.intro (fun _ => none) state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [state208] ⟨checked208,True.intro⟩ pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro (fun _ => none) state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro (fun _ => none) state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [state211] ⟨checked211,True.intro⟩ (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro (fun _ => none) state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [state210,state212,state213] ⟨checked210,checked212,checked213,True.intro⟩ pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [] True.intro (fun _ => none) state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state216] ⟨checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [state217] ⟨checked217,True.intro⟩ pick218 state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state218] ⟨checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state219] ⟨checked219,True.intro⟩ pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [state214,state220] ⟨checked214,checked220,True.intro⟩ pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro (fun _ => none) state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state222] ⟨checked222,True.intro⟩ (fun _ => none) state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state224] ⟨checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [state225,state226] ⟨checked225,checked226,True.intro⟩ pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state229] ⟨checked229,True.intro⟩ (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [state230] ⟨checked230,True.intro⟩ (fun _ => none) state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state231,state232] ⟨checked231,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state233,state234,state235] ⟨checked233,checked234,checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state236] ⟨checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro (fun _ => none) state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro (fun _ => none) state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state227,state228,state237,state238,state239,state240] ⟨checked227,checked228,checked237,checked238,checked239,checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state243] ⟨checked243,True.intro⟩ pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state209,state221,state223,state241,state242,state244] ⟨checked209,checked221,checked223,checked241,checked242,checked244,True.intro⟩ pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state203,state204,state207,state245,state246] ⟨checked203,checked204,checked207,checked245,checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [] True.intro pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro (fun _ => none) state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state249,state250] ⟨checked249,checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [] True.intro (fun _ => none) state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [] True.intro pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro (fun _ => none) state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [state256] ⟨checked256,True.intro⟩ pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro (fun _ => none) state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [state252,state253,state254,state255,state258,state259] ⟨checked252,checked253,checked254,checked255,checked258,checked259,True.intro⟩ pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [] True.intro pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state261] ⟨checked261,True.intro⟩ pick262 state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [state260,state262] ⟨checked260,checked262,True.intro⟩ pick263 state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [] True.intro pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state265] ⟨checked265,True.intro⟩ pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [state263,state264,state266] ⟨checked263,checked264,checked266,True.intro⟩ pick267 state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state267,state268,state269] ⟨checked267,checked268,checked269,True.intro⟩ (fun _ => none) state270 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  have checked275 : impossible state275 := replay [] True.intro (fun _ => none) state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state275,state276] ⟨checked275,checked276,True.intro⟩ pick277 state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro pick278 state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state278] ⟨checked278,True.intro⟩ (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro (fun _ => none) state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [] True.intro pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state277,state279,state280,state281] ⟨checked277,checked279,checked280,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [state282] ⟨checked282,True.intro⟩ pick283 state283 (by decide +kernel)
  have checked393 : impossible state393 := replay [] True.intro (fun _ => none) state393 (by decide +kernel)
  have checked394 : impossible state394 := replay [] True.intro (fun _ => none) state394 (by decide +kernel)
  have checked395 : impossible state395 := replay [state394] ⟨checked394,True.intro⟩ pick395 state395 (by decide +kernel)
  have checked396 : impossible state396 := replay [] True.intro (fun _ => none) state396 (by decide +kernel)
  have checked397 : impossible state397 := replay [] True.intro pick397 state397 (by decide +kernel)
  have checked398 : impossible state398 := replay [state397] ⟨checked397,True.intro⟩ pick398 state398 (by decide +kernel)
  have checked399 : impossible state399 := replay [] True.intro (fun _ => none) state399 (by decide +kernel)
  have checked400 : impossible state400 := replay [state399] ⟨checked399,True.intro⟩ (fun _ => none) state400 (by decide +kernel)
  have checked401 : impossible state401 := replay [state400] ⟨checked400,True.intro⟩ pick401 state401 (by decide +kernel)
  have checked402 : impossible state402 := replay [state401] ⟨checked401,True.intro⟩ pick402 state402 (by decide +kernel)
  have checked403 : impossible state403 := replay [state395,state396,state398,state402] ⟨checked395,checked396,checked398,checked402,True.intro⟩ pick403 state403 (by decide +kernel)
  have checked404 : impossible state404 := replay [state393,state403] ⟨checked393,checked403,True.intro⟩ (fun _ => none) state404 (by decide +kernel)
  have checked405 : impossible state405 := replay [] True.intro (fun _ => none) state405 (by decide +kernel)
  have checked408 : impossible state408 := replay [] True.intro (fun _ => none) state408 (by decide +kernel)
  have checked409 : impossible state409 := replay [] True.intro (fun _ => none) state409 (by decide +kernel)
  have checked410 : impossible state410 := replay [state408,state409] ⟨checked408,checked409,True.intro⟩ pick410 state410 (by decide +kernel)
  have checked411 : impossible state411 := replay [state410] ⟨checked410,True.intro⟩ pick411 state411 (by decide +kernel)
  exact ⟨checked247,checked53,checked270,checked404,checked283,checked60,checked411,checked251,checked273,checked54,checked405,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked391 : impossible state391 := @group0.1
  have checked501 : impossible state501 := @group0.2.1
  have checked80 : impossible state80 := @group0.2.2.1
  have checked314 : impossible state314 := @group0.2.2.2.1
  have checked186 : impossible state186 := @group0.2.2.2.2.1
  have checked88 : impossible state88 := @group0.2.2.2.2.2.1
  have checked93 : impossible state93 := @group0.2.2.2.2.2.2.1
  have checked67 : impossible state67 := @group0.2.2.2.2.2.2.2.1
  have checked287 : impossible state287 := @group0.2.2.2.2.2.2.2.2.1
  have checked274 : impossible state274 := @group0.2.2.2.2.2.2.2.2.2.1
  have checked165 : impossible state165 := @group1.1
  have checked464 : impossible state464 := @group1.2.1
  have checked174 : impossible state174 := @group1.2.2.1
  have checked10 : impossible state10 := @group1.2.2.2.1
  have checked302 : impossible state302 := @group1.2.2.2.2.1
  have checked417 : impossible state417 := @group1.2.2.2.2.2.1
  have checked292 : impossible state292 := @group1.2.2.2.2.2.2.1
  have checked63 : impossible state63 := @group1.2.2.2.2.2.2.2.1
  have checked293 : impossible state293 := @group1.2.2.2.2.2.2.2.2.1
  have checked175 : impossible state175 := @group1.2.2.2.2.2.2.2.2.2.1
  have checked271 : impossible state271 := @group1.2.2.2.2.2.2.2.2.2.2.1
  have checked247 : impossible state247 := @group2.1
  have checked53 : impossible state53 := @group2.2.1
  have checked270 : impossible state270 := @group2.2.2.1
  have checked404 : impossible state404 := @group2.2.2.2.1
  have checked283 : impossible state283 := @group2.2.2.2.2.1
  have checked60 : impossible state60 := @group2.2.2.2.2.2.1
  have checked411 : impossible state411 := @group2.2.2.2.2.2.2.1
  have checked251 : impossible state251 := @group2.2.2.2.2.2.2.2.1
  have checked273 : impossible state273 := @group2.2.2.2.2.2.2.2.2.1
  have checked54 : impossible state54 := @group2.2.2.2.2.2.2.2.2.2.1
  have checked405 : impossible state405 := @group2.2.2.2.2.2.2.2.2.2.2.1
  have checked272 : impossible state272 := replay [state88,state93,state165,state174,state175,state186,state247,state251,state270,state271] ⟨checked88,checked93,checked165,checked174,checked175,checked186,checked247,checked251,checked270,checked271,True.intro⟩ pick272 state272 (by decide +kernel)
  have checked284 : impossible state284 := replay [state53,state54,state60,state63,state67,state80,state272,state273,state274,state283] ⟨checked53,checked54,checked60,checked63,checked67,checked80,checked272,checked273,checked274,checked283,True.intro⟩ pick284 state284 (by decide +kernel)
  have checked392 : impossible state392 := replay [state314,state391] ⟨checked314,checked391,True.intro⟩ pick392 state392 (by decide +kernel)
  have checked406 : impossible state406 := replay [state392,state404,state405] ⟨checked392,checked404,checked405,True.intro⟩ pick406 state406 (by decide +kernel)
  have checked407 : impossible state407 := replay [state287,state292,state293,state302,state406] ⟨checked287,checked292,checked293,checked302,checked406,True.intro⟩ pick407 state407 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state10,state284,state407,state411,state417,state464,state501] ⟨checked10,checked284,checked407,checked411,checked417,checked464,checked501,True.intro⟩ pick502 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT127.Search


namespace OMA.SuppliersT127.Search

/-- This prime alternative contradicts the exact product balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h19 : 19∈P) (h31 : 31∈P)
    (h37 : 37∉P)
    (h47 : 47∈P) (h61 : 61∈P) (primeChoice : 127∈P) (other : 103∉P) : False := by
  have known : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact base (by decide)
  let C : Conditions a P := ⟨pr,known,ends,eqn,h13,h37,other⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT127.Search

#print axioms OMA.SuppliersT127.Search.branch_impossible
