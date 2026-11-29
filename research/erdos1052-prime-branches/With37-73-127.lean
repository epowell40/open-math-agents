import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT73127.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,73,127,137,257,547}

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
  noNine : ∀ p∈P, p∉core → ¬9∣p+1
  no47 : 47∉P
  no61 : 61∉P
  no103 : 103∉P

theorem budget {a P} (C : Conditions a P) : ∑ p ∈ P \ core, cost p ≤ 2 := by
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
  have hc : ∑ p ∈ core, cost p = 5 := by decide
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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠61 ∧ q≠103)) && decide (¬9∣q+1) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have nine := C.noNine p pP pc
  have n47 : p≠47 := fun eq => C.no47 (eq ▸ pP)
  have n61 : p≠61 := fun eq => C.no61 (eq ▸ pP)
  have n103 : p≠103 := fun eq => C.no103 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n61,n103]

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

def initial : State := ⟨3,[13,31,73,127],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 37 73 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT73127.Search

namespace OMA.SuppliersT73127.Search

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

end OMA.SuppliersT73127.Search


namespace OMA.SuppliersT73127.Search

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

end OMA.SuppliersT73127.Search


namespace OMA.SuppliersT73127.Search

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

end OMA.SuppliersT73127.Search

namespace OMA.SuppliersT73127.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 4063 then (if q < 2291 then (if q < 1751 then (if q < 1247 then 19 else 29) else (if q < 2047 then 17 else (if q < 2231 then 23 else 23))) else (if q < 3043 then (if q < 2627 then 29 else 37) else (if q < 3071 then 17 else (if q < 3503 then 37 else 31)))) else (if q < 9983 then (if q < 7463 then (if q < 5947 then 17 else 19) else (if q < 9167 then 17 else (if q < 9671 then 89 else 19))) else (if q < 12191 then (if q < 11387 then 67 else 59) else (if q < 12223 then 73 else (if q < 12247 then 17 else 37)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 23791 then (if q < 18103 then (if q < 15181 then (if q < 13303 then 47 else 53) else (if q < 15853 then 17 else (if q < 15871 then 83 else 59))) else (if q < 19343 then (if q < 18331 then 43 else 23) else (if q < 19967 then 23 else (if q < 23783 then 41 else 17)))) else (if q < 31711 then (if q < 24487 then (if q < 24383 then 37 else 37) else (if q < 24511 then 47 else (if q < 26623 then 127 else 79))) else (if q < 36731 then (if q < 32761 then 19 else 181) else (if q < 39911 then 23 else (if q < 47561 then 107 else 199)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 71051 then (if q < 49151 then (if q < 48703 then (if q < 47611 then 181 else 47) else (if q < 48967 then 113 else (if q < 49141 then 23 else 157))) else (if q < 55771 then (if q < 52831 then 23 else 23) else (if q < 56057 then 43 else (if q < 58837 then 29 else 17)))) else (if q < 91087 then (if q < 74743 then (if q < 73343 then 227 else 71) else (if q < 79223 then 41 else (if q < 79447 then 227 else 53))) else (if q < 94363 then (if q < 91103 then 79 else 17) else (if q < 94487 then 197 else (if q < 94981 then 19 else 19)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 157987 then (if q < 108623 then (if q < 98303 then (if q < 98291 then 59 else 227) else (if q < 103063 then 197 else (if q < 105631 then 23 else 73))) else (if q < 146687 then (if q < 112127 then 19 else 31) else (if q < 148327 then 47 else (if q < 148333 then 23 else 19)))) else (if q < 158887 then (if q < 158441 then (if q < 158287 then 23 else 17) else (if q < 158447 then 19 else (if q < 158491 then 23 else 17))) else (if q < 159647 then (if q < 158911 then 59 else 367) else (if q < 159743 then 17 else (if q < 182183 then 31 else 23)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 211327 then (if q < 196093 then (if q < 195067 then (if q < 194563 then 43 else 53) else (if q < 195583 then 97 else (if q < 195847 then 131 else 151))) else (if q < 196607 then (if q < 196571 then 157 else 17) else (if q < 204661 then 421 else (if q < 206257 then 103 else 239)))) else (if q < 238351 then (if q < 222491 then (if q < 217247 then 17 else 53) else (if q < 222503 then 271 else (if q < 235351 then 101 else 59))) else (if q < 253663 then (if q < 242917 then 29 else 421) else (if q < 296671 then 29 else (if q < 317791 then 241 else 23)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 389821 then (if q < 379933 then (if q < 363247 then (if q < 318463 then 23 else 31) else (if q < 364367 then 233 else (if q < 378943 then 41 else 29))) else (if q < 380921 then (if q < 380671 then 17 else 151) else (if q < 380923 then 313 else (if q < 380927 then 113 else 167)))) else (if q < 393167 then (if q < 391927 then (if q < 389887 then 457 else 31) else (if q < 391933 then 349 else (if q < 392191 then 31 else 173))) else (if q < 425983 then (if q < 422503 then 19 else 19) else (if q < 445007 then 23 else (if q < 448463 then 43 else 277)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 615781 then (if q < 507841 then (if q < 485887 then (if q < 476687 then 29 else 31) else (if q < 503863 then 19 else (if q < 507391 then 17 else 67))) else (if q < 568291 then (if q < 524191 then 17 else 19) else (if q < 579181 then 739 else (if q < 593311 then 47 else 29)))) else (if q < 728393 then (if q < 635647 then (if q < 631951 then 229 else 163) else (if q < 636583 then 17 else (if q < 638591 then 53 else 199))) else (if q < 759853 then (if q < 755407 then 29 else 547) else (if q < 760831 then 41 else (if q < 761791 then 37 else 281)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 845023 then (if q < 818647 then (if q < 779263 then (if q < 777493 then 19 else 199) else (if q < 780271 then 17 else (if q < 786287 then 41 else 37))) else (if q < 825031 then (if q < 824407 then 41 else 59) else (if q < 825127 then 263 else (if q < 825133 then 31 else 103)))) else (if q < 897023 then (if q < 868927 then (if q < 845311 then 83 else 887) else (if q < 868991 then 19 else (if q < 888847 then 137 else 83))) else (if q < 953327 then (if q < 953263 then 23 else 59) else (if q < 971623 then 23 else (if q < 971647 then 401 else 229)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 1186687 then (if q < 1040383 then (if q < 1015543 then (if q < 971743 then 43 else 881) else (if q < 1015621 then 211 else (if q < 1015801 then 683 else 17))) else (if q < 1149541 then (if q < 1048441 then 17 else 17) else (if q < 1173247 then 997 else (if q < 1173503 then 193 else 199)))) else (if q < 1237267 then (if q < 1196023 then (if q < 1195903 then 523 else 331) else (if q < 1231567 then 23 else (if q < 1237183 then 239 else 199))) else (if q < 1277167 then (if q < 1267583 then 541 else 37) else (if q < 1277183 then 23 else (if q < 1338527 then 211 else 41)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 1566841 then (if q < 1521151 then (if q < 1456787 then (if q < 1456781 then 317 else 17) else (if q < 1457471 then 19 else (if q < 1517821 then 19 else 83))) else (if q < 1523111 then (if q < 1522687 then 23 else 349) else (if q < 1523461 then 67 else (if q < 1559287 then 1193 else 113)))) else (if q < 1572671 then (if q < 1567231 then (if q < 1566973 then 29 else 373) else (if q < 1567711 then 661 else (if q < 1572541 then 29 else 89))) else (if q < 1650037 then (if q < 1572863 then 23 else 71) else (if q < 1650247 then 17 else (if q < 1650661 then 173 else 271)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 1928263 then (if q < 1784701 then (if q < 1728931 then (if q < 1703623 then 701 else 509) else (if q < 1735501 then 1109 else (if q < 1778863 then 67 else 17))) else (if q < 1794047 then (if q < 1787623 then 31 else 631) else (if q < 1882567 then 797 else (if q < 1906501 then 419 else 709)))) else (if q < 2015743 then (if q < 1943287 then (if q < 1928341 then 97 else 569) else (if q < 1943551 then 17 else (if q < 2014981 then 29 else 97))) else (if q < 2031607 then (if q < 2031583 then 23 else 1051) else (if q < 2080513 then 587 else (if q < 2096767 then 71 else 233)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 2521963 then (if q < 2346943 then (if q < 2314681 then (if q < 2299207 then 317 else 29) else (if q < 2328163 then 461 else (if q < 2328671 then 257 else 29))) else (if q < 2392063 then (if q < 2373121 then 23 else 41) else (if q < 2463073 then 41 else (if q < 2463127 then 59 else 37)))) else (if q < 2542207 then (if q < 2534263 then (if q < 2527807 then 727 else 349) else (if q < 2535023 then 853 else (if q < 2535167 then 17 else 1097))) else (if q < 2546023 then (if q < 2542333 then 83 else 17) else (if q < 2554367 then 89 else (if q < 2555383 then 71 else 173)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 3042271 then (if q < 3019297 then (if q < 2913557 then (if q < 2900143 then 19 else 31) else (if q < 3007867 then 181 else (if q < 3016603 then 1433 else 97))) else (if q < 3021631 then (if q < 3021583 then 1019 else 47) else (if q < 3023611 then 17 else (if q < 3030787 then 131 else 173)))) else (if q < 3121147 then (if q < 3046223 then (if q < 3046213 then 197 else 17) else (if q < 3046271 then 109 else (if q < 3113023 then 157 else 17))) else (if q < 3133687 then (if q < 3133567 then 937 else 37) else (if q < 3133693 then 577 else (if q < 3133951 then 79 else 379)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 3469981 then (if q < 3297631 then (if q < 3145213 then (if q < 3145151 then 17 else 41) else (if q < 3145343 then 761 else (if q < 3274591 then 61 else 17))) else (if q < 3379213 then (if q < 3300487 then 1801 else 67) else (if q < 3381247 then 251 else (if q < 3448811 then 1069 else 227)))) else (if q < 3588071 then (if q < 3557143 then (if q < 3475091 then 83 else 547) else (if q < 3569407 then 37 else (if q < 3574663 then 29 else 139))) else (if q < 3884743 then (if q < 3855421 then 17 else 23) else (if q < 3886591 then 593 else (if q < 3887077 then 17 else 19)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 4547327 then (if q < 4193767 then (if q < 4063207 then (if q < 4058623 then 857 else 1367) else (if q < 4063231 then 19 else (if q < 4160773 then 1567 else 113))) else (if q < 4546181 then (if q < 4544263 then 41 else 1061) else (if q < 4546273 then 31 else (if q < 4547203 then 139 else 47)))) else (if q < 4746751 then (if q < 4629367 then (if q < 4598353 then 19 else 79) else (if q < 4660363 then 137 else (if q < 4692991 then 17 else 53))) else (if q < 4949071 then (if q < 4783543 then 19 else 59) else (if q < 5044693 then 23 else (if q < 5065201 then 149 else 17)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 5644651 then (if q < 5085181 then (if q < 5068823 then (if q < 5068543 then 103 else 41) else (if q < 5070047 then 29 else (if q < 5082127 then 59 else 43))) else (if q < 5108671 then (if q < 5095423 then 587 else 109) else (if q < 5186413 then 839 else (if q < 5352943 then 251 else 17)))) else (if q < 6038341 then (if q < 5800141 then (if q < 5799523 then 139 else 59) else (if q < 5800261 then 43 else (if q < 5827127 then 29 else 1741))) else (if q < 6060811 then (if q < 6046723 then 73 else 23) else (if q < 6063103 then 89 else (if q < 6066901 then 151 else 47)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 6209767 then (if q < 6092447 then (if q < 6078913 then (if q < 6078847 then 23 else 1447) else (if q < 6084223 then 1709 else (if q < 6084607 then 239 else 211))) else (if q < 6093847 then (if q < 6092543 then 23 else 577) else (if q < 6094783 then 1871 else (if q < 6094811 then 491 else 1291)))) else (if q < 6270973 then (if q < 6238207 then (if q < 6237151 then 103 else 313) else (if q < 6241541 then 107 else (if q < 6242303 then 829 else 73))) else (if q < 6290303 then (if q < 6290287 then 23 else 1019) else (if q < 6290651 then 29 else (if q < 6290663 then 29 else 17)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 6949307 then (if q < 6760063 then (if q < 6598783 then (if q < 6291443 then 1873 else 23) else (if q < 6600151 then 1613 else (if q < 6602647 then 89 else 17))) else (if q < 6814903 then (if q < 6760447 then 191 else 19) else (if q < 6942007 then 953 else (if q < 6949301 then 163 else 31)))) else (if q < 7138783 then (if q < 6951421 then (if q < 6950183 then 19 else 79) else (if q < 7120027 then 113 else (if q < 7138051 then 137 else 1447))) else (if q < 7175423 then (if q < 7174877 then 47 else 41) else (if q < 7526737 then 163 else (if q < 7563217 then 157 else 1867)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 8053831 then (if q < 7713217 then (if q < 7626007 then (if q < 7623191 then 31 else 17) else (if q < 7626623 then 43 else (if q < 7710697 then 29 else 1069))) else (if q < 7769533 then (if q < 7713367 then 29 else 2129) else (if q < 7773151 then 59 else (if q < 7773823 then 71 else 673)))) else (if q < 8388607 then (if q < 8123263 then (if q < 8059927 then 31 else 151) else (if q < 8125471 then 17 else (if q < 8387551 then 1321 else 137))) else (if q < 9091217 then (if q < 9023603 then 47 else 71) else (if q < 9258727 then 41 else (if q < 9259903 then 17 else 29)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 9872383 then (if q < 9314687 then (if q < 9314651 then (if q < 9269101 then 449 else 241) else (if q < 9314663 then 89 else (if q < 9314671 then 31 else 107))) else (if q < 9385951 then (if q < 9317683 then 307 else 17) else (if q < 9492487 then 487 else (if q < 9566503 then 71 else 541)))) else (if q < 10124341 then (if q < 9898171 then (if q < 9898051 then 29 else 139) else (if q < 10090657 then 97 else (if q < 10090903 then 809 else 31))) else (if q < 10140671 then (if q < 10137641 then 59 else 23) else (if q < 10164247 then 97 else (if q < 10170367 then 61 else 1667)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 12094463 then (if q < 11566703 then (if q < 10705741 then (if q < 10221943 then 647 else 19) else (if q < 10708211 then 23 else (if q < 10708223 then 2713 else 2801))) else (if q < 11654303 then (if q < 11654231 then 977 else 17) else (if q < 12086527 then 1019 else (if q < 12094447 then 19 else 101)))) else (if q < 12181501 then (if q < 12168703 then (if q < 12157687 then 17 else 251) else (if q < 12169063 then 89 else (if q < 12173311 then 19 else 1613))) else (if q < 12185071 then (if q < 12185023 then 103 else 19) else (if q < 12185087 then 53 else (if q < 12185983 then 73 else 1549)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 12534733 then (if q < 12189691 then (if q < 12186623 then (if q < 12186617 then 23 else 197) else (if q < 12187711 then 463 else (if q < 12189643 then 47 else 1867))) else (if q < 12437863 then (if q < 12419551 then 61 else 907) else (if q < 12468223 then 17 else (if q < 12484607 then 37 else 23)))) else (if q < 12582883 then (if q < 12541951 then (if q < 12534751 then 449 else 113) else (if q < 12581311 then 563 else (if q < 12581363 then 61 else 19))) else (if q < 13098367 then (if q < 12582887 then 19 else 47) else (if q < 13184263 then 53 else (if q < 13192183 then 151 else 1039)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 14221567 then (if q < 13631461 then (if q < 13516861 then (if q < 13200511 then 223 else 181) else (if q < 13524991 then 2113 else (if q < 13629823 then 29 else 23))) else (if q < 13879927 then (if q < 13879633 then 557 else 17) else (if q < 13883431 then 43 else (if q < 14165323 then 29 else 1987)))) else (if q < 14277631 then (if q < 14239487 then (if q < 14239481 then 23 else 251) else (if q < 14239963 then 37 else (if q < 14240063 then 499 else 19))) else (if q < 14350627 then (if q < 14297341 then 461 else 71) else (if q < 14352287 then 89 else (if q < 14352383 then 31 else 2837)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 16250881 then (if q < 15421687 then (if q < 15053413 then (if q < 15045361 then 47 else 89) else (if q < 15246383 then 37 else (if q < 15246463 then 41 else 2179))) else (if q < 15545983 then (if q < 15539071 then 47 else 17) else (if q < 15546367 then 83 else (if q < 16119601 then 23 else 41)))) else (if q < 16777087 then (if q < 16646143 then (if q < 16252927 then 37 else 23) else (if q < 16775071 then 113 else (if q < 16775167 then 1447 else 1531))) else (if q < 18047207 then (if q < 17397067 then 71 else 37) else (if q < 18531481 then 19 else (if q < 18533677 then 2683 else 1459)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 20338687 then (if q < 19796351 then (if q < 18776063 then (if q < 18632323 then 149 else 17) else (if q < 19134463 then 89 else (if q < 19640293 then 19 else 43))) else (if q < 20281343 then (if q < 20260861 then 599 else 23) else (if q < 20328487 then 137 else (if q < 20337661 then 47 else 17)))) else (if q < 20434943 then (if q < 20369023 then (if q < 20340223 then 1621 else 29) else (if q < 20377963 then 137 else (if q < 20434937 then 223 else 19))) else (if q < 21249131 then (if q < 20443903 then 691 else 3299) else (if q < 21416347 then 53 else (if q < 23107003 then 79 else 181)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 24188431 then (if q < 23308463 then (if q < 23201047 then (if q < 23132093 then 433 else 239) else (if q < 23243641 then 113 else (if q < 23247871 then 17 else 23))) else (if q < 24062881 then (if q < 23308511 then 173 else 151) else (if q < 24147271 then 199 else (if q < 24148687 then 19 else 17)))) else (if q < 24344503 then (if q < 24246301 then (if q < 24188803 then 191 else 487) else (if q < 24272473 then 17 else (if q < 24315391 then 31 else 4643))) else (if q < 24374431 then (if q < 24363007 then 127 else 4903) else (if q < 24375391 then 101 else (if q < 24379007 then 569 else 73)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 25095691 then (if q < 24948733 then (if q < 24873703 then (if q < 24839167 then 41 else 29) else (if q < 24875743 then 17 else (if q < 24903937 then 17 else 47))) else (if q < 25069567 then (if q < 25068541 then 941 else 89) else (if q < 25071583 then 1307 else (if q < 25075711 then 17 else 83)))) else (if q < 25162751 then (if q < 25161151 then (if q < 25160671 then 23 else 2531) else (if q < 25162723 then 2027 else (if q < 25162727 then 227 else 113))) else (if q < 25165747 then (if q < 25165631 then 787 else 233) else (if q < 25165823 then 19 else (if q < 26190133 then 19 else 31)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 27761023 then (if q < 27259543 then (if q < 26400607 then (if q < 26384383 then 37 else 659) else (if q < 26410591 then 1123 else (if q < 26410903 then 101 else 307))) else (if q < 27262897 then (if q < 27259621 then 53 else 4007) else (if q < 27589987 then 59 else (if q < 27759271 then 47 else 523)))) else (if q < 28478963 then (if q < 27807557 then (if q < 27768031 then 23 else 101) else (if q < 28406341 then 317 else (if q < 28440091 then 29 else 61))) else (if q < 28480511 then (if q < 28480093 then 317 else 197) else (if q < 28552207 then 107 else (if q < 28555231 then 181 else 37)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 30852223 then (if q < 30492767 then (if q < 30254701 then (if q < 30113641 then 3491 else 397) else (if q < 30492731 then 607 else (if q < 30492751 then 1801 else 3779))) else (if q < 30844543 then (if q < 30504031 then 3931 else 31) else (if q < 30849061 then 19 else (if q < 30849823 then 31 else 29)))) else (if q < 32215327 then (if q < 31092223 then (if q < 31074817 then 23 else 23) else (if q < 31096621 then 1307 else (if q < 31096831 then 17 else 5087))) else (if q < 32473087 then (if q < 32243521 then 71 else 181) else (if q < 32501701 then 37 else (if q < 32505601 then 283 else 23)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 36380251 then (if q < 33554431 then (if q < 33288223 then (if q < 32505721 then 29 else 37) else (if q < 33550207 then 887 else (if q < 33550303 then 761 else 29))) else (if q < 36370687 then (if q < 36364871 then 31 else 103) else (if q < 36370981 then 4349 else (if q < 36378623 then 23 else 17)))) else (if q < 37076407 then (if q < 37034911 then (if q < 36787327 then 1889 else 23) else (if q < 37062391 then 43 else (if q < 37062943 then 31 else 109))) else (if q < 37250623 then (if q < 37234303 then 97 else 853) else (if q < 37258643 then 31 else (if q < 37258687 then 23 else 1613)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 39592207 then (if q < 37969951 then (if q < 37545251 then (if q < 37543423 then 179 else 593) else (if q < 37551103 then 103 else (if q < 37552127 then 157 else 1283))) else (if q < 37973503 then (if q < 37971943 then 257 else 173) else (if q < 39215851 then 41 else (if q < 39410047 then 23 else 19)))) else (if q < 40521727 then (if q < 39592703 then (if q < 39592687 then 43 else 709) else (if q < 40362631 then 479 else (if q < 40444927 then 19 else 157))) else (if q < 40548223 then (if q < 40523983 then 17 else 1979) else (if q < 40550591 then 19 else (if q < 40560383 then 43 else 19)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 45157213 then (if q < 41493601 then (if q < 40737943 then (if q < 40736383 then 41 else 53) else (if q < 40869887 then 67 else (if q < 40886143 then 17 else 29))) else (if q < 42498263 then (if q < 42470377 then 137 else 19) else (if q < 42832703 then 41 else (if q < 42832847 then 773 else 229)))) else (if q < 46617203 then (if q < 46464937 then (if q < 46244371 then 257 else 197) else (if q < 46495711 then 19 else (if q < 46617007 then 1637 else 29))) else (if q < 48265663 then (if q < 48125887 then 19 else 59) else (if q < 48289447 then 47 else (if q < 48312577 then 1823 else 1213)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 48758011 then (if q < 48684331 then (if q < 48492607 then (if q < 48377347 then 37 else 613) else (if q < 48504067 then 37 else (if q < 48527287 then 1847 else 157))) else (if q < 48693247 then (if q < 48692983 then 1361 else 5923) else (if q < 48750847 then 251 else (if q < 48754687 then 2677 else 23)))) else (if q < 49808383 then (if q < 48758767 then (if q < 48758587 then 227 else 461) else (if q < 49678183 then 523 else (if q < 49678207 then 23 else 311))) else (if q < 49897213 then (if q < 49863763 then 83 else 89) else (if q < 49899571 then 1499 else (if q < 49929283 then 47 else 19)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 50325503 then (if q < 50322431 then (if q < 50143231 then (if q < 50139007 then 17 else 53) else (if q < 50200063 then 233 else (if q < 50321407 then 53 else 2213))) else (if q < 50323453 then (if q < 50323423 then 17 else 4099) else (if q < 50325311 then 197 else (if q < 50325427 then 23 else 61)))) else (if q < 50331583 then (if q < 50331263 then (if q < 50331251 then 1201 else 2707) else (if q < 50331503 then 97 else (if q < 50331551 then 53 else 19))) else (if q < 52762111 then (if q < 50331647 then 1289 else 6563) else (if q < 54067423 then 37 else (if q < 54090061 then 59 else 211)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 56812687 then (if q < 55469341 then (if q < 54519217 then (if q < 54518983 then 17 else 17) else (if q < 54525847 then 29 else (if q < 55325821 then 23 else 43))) else (if q < 55533727 then (if q < 55521901 then 19 else 43) else (if q < 55601033 then 1553 else (if q < 55614463 then 17 else 17)))) else (if q < 57409097 then (if q < 56960731 then (if q < 56957951 then 421 else 59) else (if q < 57194623 then 2237 else (if q < 57403327 then 137 else 1019))) else (if q < 59075431 then (if q < 57409151 then 283 else 67) else (if q < 59079737 then 23 else (if q < 60181447 then 311 else 31)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 62193247 then (if q < 62155903 then (if q < 61670437 then (if q < 60985487 then 271 else 197) else (if q < 61698631 then 41 else (if q < 61704421 then 29 else 1447))) else (if q < 62185471 then (if q < 62156287 then 29 else 41) else (if q < 62186071 then 241 else (if q < 62187007 then 601 else 109)))) else (if q < 64987393 then (if q < 64487551 then (if q < 64430623 then 593 else 197) else (if q < 64503553 then 167 else (if q < 64987063 then 367 else 53))) else (if q < 65003527 then (if q < 64999807 then 149 else 4027) else (if q < 65011207 then 313 else (if q < 65011327 then 89 else 83)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 73570687 then (if q < 69561991 then (if q < 67096573 then (if q < 66576193 then 19 else 61) else (if q < 67100287 then 397 else (if q < 67108333 then 29 else 17))) else (if q < 72140317 then (if q < 69588271 then 149 else 23) else (if q < 72741127 then 31 else (if q < 72757247 then 3467 else 41)))) else (if q < 74517503 then (if q < 74125951 then (if q < 74071303 then 41 else 1699) else (if q < 74153983 then 499 else (if q < 74517307 then 17 else 17))) else (if q < 75087871 then (if q < 74520163 then 7213 else 17) else (if q < 75095087 then 5701 else (if q < 75943927 then 19 else 439)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 80994733 then (if q < 78772921 then (if q < 76545463 then (if q < 76536703 then 41 else 17) else (if q < 76545901 then 4987 else (if q < 78458167 then 97 else 37))) else (if q < 80699791 then (if q < 79185151 then 89 else 887) else (if q < 80726983 then 1129 else (if q < 80727061 then 1013 else 263)))) else (if q < 81101171 then (if q < 81083263 then (if q < 81043447 then 541 else 71) else (if q < 81083383 then 113 else (if q < 81096703 then 31 else 167))) else (if q < 81313951 then (if q < 81101183 then 6113 else 53) else (if q < 81354751 then 887 else (if q < 81433783 then 19 else 293)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 90320297 then (if q < 82982623 then (if q < 81738751 then (if q < 81729797 then 83 else 1453) else (if q < 81739751 then 977 else (if q < 81772183 then 971 else 37))) else (if q < 85665343 then (if q < 85647103 then 3221 else 89) else (if q < 85665791 then 691 else (if q < 90314431 then 163 else 41)))) else (if q < 92991487 then (if q < 92500927 then (if q < 92079571 then 29 else 809) else (if q < 92790091 then 17 else (if q < 92804191 then 19 else 43))) else (if q < 93234047 then (if q < 93233263 then 29 else 3881) else (if q < 93234403 then 61 else (if q < 93234431 then 131 else 71)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 97140607 then (if q < 96972991 then (if q < 96613471 then (if q < 96519151 then 23 else 31) else (if q < 96625663 then 29 else (if q < 96754187 then 1999 else 3697))) else (if q < 97009663 then (if q < 96984451 then 23 else 971) else (if q < 97042333 then 53 else (if q < 97070431 then 1063 else 89)))) else (if q < 97492217 then (if q < 97347583 then (if q < 97262083 then 907 else 17) else (if q < 97352701 then 19 else (if q < 97477123 then 1327 else 53))) else (if q < 97492991 then (if q < 97492223 then 1823 else 43) else (if q < 97497601 then 4339 else (if q < 97497727 then 17 else 43)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 97517171 then (if q < 97516031 then (if q < 97499711 then (if q < 97499707 then 23 else 9403) else (if q < 97501567 then 29 else (if q < 97501633 then 29 else 823))) else (if q < 97516823 then (if q < 97516543 then 457 else 163) else (if q < 97516981 then 127 else (if q < 97516987 then 17 else 19)))) else (if q < 99876863 then (if q < 99493831 then (if q < 97517443 then 23 else 19) else (if q < 99856543 then 199 else (if q < 99874783 then 103 else 1597))) else (if q < 100138243 then (if q < 100126783 then 19 else 8807) else (if q < 100277887 then 37 else (if q < 100290601 then 1777 else 379)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 104755633 then (if q < 100650911 then (if q < 100401151 then (if q < 100333567 then 887 else 23) else (if q < 100642687 then 131 else (if q < 100650863 then 23 else 17))) else (if q < 100662503 then (if q < 100651007 then 5821 else 6761) else (if q < 100663007 then 41 else (if q < 100663103 then 19 else 17)))) else (if q < 110651143 then (if q < 108134911 then (if q < 105580543 then 113 else 67) else (if q < 108167167 then 89 else (if q < 109038463 then 709 else 29))) else (if q < 111069583 then (if q < 111042781 then 211 else 23) else (if q < 111072127 then 109 else (if q < 111202067 then 151 else 487)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 113920381 then (if q < 113828023 then (if q < 113328703 then (if q < 111222751 then 157 else 19) else (if q < 113623843 then 47 else (if q < 113625367 then 73 else 47))) else (if q < 113915887 then (if q < 113915831 then 541 else 1523) else (if q < 113915891 then 19 else (if q < 113915903 then 3229 else 157)))) else (if q < 118151071 then (if q < 114220291 then (if q < 113920447 then 29 else 19) else (if q < 114221053 then 1021 else (if q < 114819071 then 29 else 17))) else (if q < 120427807 then (if q < 120427063 then 17 else 313) else (if q < 121011487 then 29 else (if q < 121054267 then 23 else 23)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 124299271 then (if q < 121971071 then (if q < 121969543 then (if q < 121129891 then 47 else 23) else (if q < 121970467 then 17 else (if q < 121970971 then 733 else 17))) else (if q < 123340621 then (if q < 122016127 then 29 else 23) else (if q < 123371167 then 59 else (if q < 123413887 then 4297 else 2137)))) else (if q < 124387327 then (if q < 124364551 then (if q < 124312543 then 67 else 113) else (if q < 124370431 then 139 else (if q < 124386487 then 37 else 43))) else (if q < 129005581 then (if q < 128983993 then 883 else 137) else (if q < 129868567 then 173 else (if q < 129892351 then 47 else 227)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 133168897 then (if q < 130007551 then (if q < 129989623 then (if q < 129972223 then 17 else 373) else (if q < 129990583 then 2239 else (if q < 129999607 then 37 else 113))) else (if q < 130022887 then (if q < 130022407 then 17 else 139) else (if q < 130022911 then 23 else (if q < 133152133 then 577 else 19)))) else (if q < 134217463 then (if q < 134200831 then (if q < 134193151 then 109 else 1381) else (if q < 134216671 then 41 else (if q < 134216701 then 229 else 31))) else (if q < 145416703 then (if q < 144377291 then 19 else 151) else (if q < 145477823 then 271 else (if q < 145512203 then 17 else 19)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 149034427 then (if q < 148249567 then (if q < 147149311 then (if q < 145521007 then 1061 else 1009) else (if q < 148139647 then 43 else (if q < 148236037 then 103 else 1361))) else (if q < 148251853 then (if q < 148251757 then 2999 else 1289) else (if q < 148251871 then 541 else (if q < 149031943 then 149 else 1033)))) else (if q < 150181007 then (if q < 149034623 then (if q < 149034551 then 17 else 83) else (if q < 149034751 then 479 else (if q < 149132041 then 71 else 17))) else (if q < 151877521 then (if q < 150208511 then 23 else 4817) else (if q < 151879807 then 89 else (if q < 153072823 then 313 else 31)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 162627967 then (if q < 157640173 then (if q < 156910393 then (if q < 156863407 then 23 else 29) else (if q < 157122367 then 23 else (if q < 157545967 then 101 else 19))) else (if q < 161454463 then (if q < 157955653 then 4871 else 17) else (if q < 161779711 then 97 else (if q < 162202267 then 59 else 10369)))) else (if q < 162725887 then (if q < 162701311 then (if q < 162696091 then 17 else 31) else (if q < 162706021 then 107 else (if q < 162709471 then 1291 else 7237))) else (if q < 162952081 then (if q < 162950527 then 17 else 73) else (if q < 162952087 then 41 else (if q < 163449617 then 101 else 131)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 184527493 then (if q < 169983887 then (if q < 163551127 then (if q < 163551103 then 17 else 163) else (if q < 165865927 then 59 else (if q < 165974407 then 1979 else 503))) else (if q < 171291871 then (if q < 169990763 then 103 else 31) else (if q < 171330437 then 389 else (if q < 171331583 then 17 else 5021)))) else (if q < 185982847 then (if q < 184977487 then (if q < 184947121 then 29 else 19) else (if q < 185011313 then 3469 else (if q < 185056747 then 9547 else 17))) else (if q < 192502993 then (if q < 186467711 then 41 else 6473) else (if q < 192503533 then 67 else (if q < 193157791 then 10957 else 17)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 194109151 then (if q < 193942927 then (if q < 193250311 then (if q < 193181371 then 31 else 137) else (if q < 193509391 then 19 else (if q < 193510661 then 199 else 23))) else (if q < 194016271 then (if q < 193970431 then 101 else 23) else (if q < 194018563 then 37 else (if q < 194068813 then 139 else 1297)))) else (if q < 194737327 then (if q < 194705143 then (if q < 194705023 then 29 else 41) else (if q < 194706943 then 23 else (if q < 194707453 then 3331 else 2273))) else (if q < 194985983 then (if q < 194782243 then 19 else 17) else (if q < 194999411 then 79 else (if q < 195018751 then 293 else 5323)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 199491583 then (if q < 195034361 then (if q < 195033967 then (if q < 195033623 then 137 else 37) else (if q < 195034303 then 2999 else (if q < 195034331 then 2309 else 79))) else (if q < 195035131 then (if q < 195034757 then 31 else 73) else (if q < 198712573 then 223 else (if q < 198713341 then 31 else 1699)))) else (if q < 199752703 then (if q < 199717151 then (if q < 199712833 then 17 else 3109) else (if q < 199749631 then 19 else (if q < 199752197 then 547 else 97))) else (if q < 200241343 then (if q < 199753727 then 17 else 109) else (if q < 200252803 then 461 else (if q < 200532061 then 1487 else 19)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 201326207 then (if q < 201285631 then (if q < 200572927 then (if q < 200556541 then 677 else 331) else (if q < 200667127 then 11813 else (if q < 201269251 then 12823 else 23))) else (if q < 201289727 then (if q < 201289721 then 47 else 23) else (if q < 201293821 then 31 else (if q < 201301823 then 17 else 1319)))) else (if q < 211157761 then (if q < 209561983 then (if q < 201326591 then 29 else 1223) else (if q < 210948223 then 109 else (if q < 211048447 then 17 else 19))) else (if q < 216269791 then (if q < 211207957 then 617 else 29) else (if q < 216360247 then 29 else (if q < 216373447 then 73 else 37)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 222078847 then (if q < 218077183 then (if q < 218063863 then (if q < 217932823 then 31 else 313) else (if q < 218076871 then 2503 else (if q < 218076973 then 1307 else 3229))) else (if q < 220575631 then (if q < 219574363 then 14639 else 17) else (if q < 221303287 then 3823 else (if q < 221303293 then 5171 else 149)))) else (if q < 222460463 then (if q < 222405881 then (if q < 222377783 then 37 else 73) else (if q < 222445567 then 9661 else (if q < 222458447 then 593 else 17))) else (if q < 226657153 then (if q < 226645183 then 137 else 2659) else (if q < 227831663 then 37 else (if q < 227831711 then 131 else 41)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 229591423 then (if q < 228442111 then (if q < 227831783 then (if q < 227831767 then 307 else 23) else (if q < 227841023 then 107 else (if q < 228441853 then 29 else 337))) else (if q < 228757471 then (if q < 228750463 then 19 else 29) else (if q < 228791383 then 23 else (if q < 229037791 then 2081 else 653)))) else (if q < 242094791 then (if q < 229636391 then (if q < 229613311 then 151 else 31) else (if q < 229638137 then 17 else (if q < 240612817 then 4643 else 13337))) else (if q < 242108543 then (if q < 242108161 then 41 else 401) else (if q < 243935491 then 17 else (if q < 243943423 then 9743 else 6793)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 248772991 then (if q < 246818911 then (if q < 246669463 then (if q < 244039171 then 29 else 2087) else (if q < 246681751 then 89 else (if q < 246817687 then 281 else 1667))) else (if q < 248711521 then (if q < 248696341 then 19 else 313) else (if q < 248741887 then 37 else (if q < 248772757 then 3931 else 19)))) else (if q < 258015223 then (if q < 257950183 then (if q < 257913631 then 23 else 167) else (if q < 257950207 then 59 else (if q < 258011167 then 6079 else 773))) else (if q < 259948543 then (if q < 259704373 then 5261 else 41) else (if q < 259999231 then 67 else (if q < 260044801 then 71 else 17)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 278353087 then (if q < 266336263 then (if q < 260046103 then (if q < 260045311 then 23 else 17) else (if q < 260046343 then 19 else (if q < 266305537 then 127 else 41))) else (if q < 268401151 then (if q < 266337541 then 17 else 131) else (if q < 278245361 then 17 else (if q < 278247967 then 197 else 719)))) else (if q < 291025927 then (if q < 288754211 then (if q < 288561271 then 17 else 59) else (if q < 290955647 then 113 else (if q < 290964511 then 379 else 29))) else (if q < 293949013 then (if q < 291039043 then 47 else 2411) else (if q < 296279551 then 977 else (if q < 296316781 then 769 else 127)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 300351487 then (if q < 298068487 then (if q < 296614183 then (if q < 296611261 then 37 else 19) else (if q < 298021501 then 397 else (if q < 298063903 then 47 else 1129))) else (if q < 298069151 then (if q < 298068863 then 97 else 67) else (if q < 298069231 then 37 else (if q < 300350461 then 461 else 19)))) else (if q < 303738661 then (if q < 300406783 then (if q < 300355903 then 19 else 43) else (if q < 300417023 then 157 else (if q < 303736501 then 37 else 17))) else (if q < 303790093 then (if q < 303775711 then 37 else 47) else (if q < 306146377 then 47 else (if q < 306182143 then 14447 else 839)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 322876417 then (if q < 316289293 then (if q < 315091687 then (if q < 306184183 then 43 else 19) else (if q < 315091927 then 19 else (if q < 315911311 then 23 else 59))) else (if q < 316741631 then (if q < 316315903 then 41 else 8263) else (if q < 322793047 then 4271 else (if q < 322799167 then 181 else 6481)))) else (if q < 324173791 then (if q < 322909183 then (if q < 322908247 then 47 else 23) else (if q < 323274493 then 59 else (if q < 323979001 then 19 else 683))) else (if q < 324404687 then (if q < 324404543 then 16433 else 733) else (if q < 324501503 then 67 else (if q < 325255807 then 23 else 73)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 327102463 then (if q < 325451647 then (if q < 325402591 then (if q < 325359421 then 19 else 53) else (if q < 325412047 then 29 else (if q < 325443583 then 17627 else 23))) else (if q < 325904167 then (if q < 325705201 then 347 else 19) else (if q < 326892583 then 2693 else (if q < 326959007 then 23 else 23)))) else (if q < 342663161 then (if q < 339984797 then (if q < 339984587 then 4201 else 41) else (if q < 342626113 then 1759 else (if q < 342661567 then 271 else 23))) else (if q < 361281191 then (if q < 361257727 then 883 else 29) else (if q < 368298421 then 3527 else (if q < 368318287 then 17 else 19)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 386313601 then (if q < 371719477 then (if q < 370995343 then (if q < 370993813 then 233 else 251) else (if q < 371160367 then 89 else (if q < 371218423 then 1597 else 397))) else (if q < 372936181 then (if q < 372936061 then 19 else 37) else (if q < 372936191 then 83 else (if q < 385007071 then 17 else 4967)))) else (if q < 386762743 then (if q < 386414491 then (if q < 386367781 then 241 else 97) else (if q < 386470141 then 103 else (if q < 386514943 then 41 else 227))) else (if q < 387020561 then (if q < 387014911 then 1223 else 17) else (if q < 387020863 then 601 else (if q < 387891967 then 29 else 1951)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 389548633 then (if q < 389414911 then (if q < 387967603 then (if q < 387940831 then 17 else 251) else (if q < 388281727 then 419 else (if q < 389410303 then 31 else 661))) else (if q < 389496703 then (if q < 389441893 then 61 else 83) else (if q < 389512063 then 101 else (if q < 389512183 then 3251 else 397)))) else (if q < 389997847 then (if q < 389900561 then (if q < 389808127 then 2081 else 13183) else (if q < 389968871 then 37 else (if q < 389971951 then 31 else 41))) else (if q < 389998823 then (if q < 389998813 then 59 else 1019) else (if q < 390064127 then 83 else (if q < 390067247 then 89 else 1879)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 398980123 then (if q < 390070271 then (if q < 390068681 then (if q < 390067967 then 127 else 19) else (if q < 390068687 then 6037 else (if q < 390069527 then 1117 else 71))) else (if q < 397979137 then (if q < 397975327 then 23 else 2423) else (if q < 398463007 then 73 else (if q < 398934463 then 857 else 313)))) else (if q < 399442423 then (if q < 399245311 then (if q < 399179743 then 17 else 23) else (if q < 399434303 then 31 else (if q < 399442177 then 17597 else 6329))) else (if q < 399506693 then (if q < 399504407 then 3673 else 53) else (if q < 399506941 then 233 else (if q < 401039641 then 23 else 3463)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 402513931 then (if q < 401145343 then (if q < 401096701 then (if q < 401096671 then 1607 else 1009) else (if q < 401111551 then 23 else (if q < 401113087 then 2269 else 47))) else (if q < 401531071 then (if q < 401162413 then 97 else 17) else (if q < 401604583 then 29 else (if q < 401604607 then 17 else 127)))) else (if q < 402604031 then (if q < 402578431 then (if q < 402522121 then 157 else 53) else (if q < 402602491 then 31 else (if q < 402603583 then 1321 else 71))) else (if q < 402652387 then (if q < 402652031 then 103 else 967) else (if q < 402652391 then 43 else (if q < 402653183 then 2551 else 47)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 436127743 then (if q < 432539647 then (if q < 422415967 then (if q < 422409727 then 373 else 17) else (if q < 422569471 then 83 else (if q < 422574463 then 43 else 71))) else (if q < 432746911 then (if q < 432668671 then 227 else 191) else (if q < 435945343 then 79 else (if q < 435945463 then 31 else 79)))) else (if q < 444171127 then (if q < 440830813 then (if q < 436153951 then 409 else 277) else (if q < 441438883 then 47 else (if q < 444148351 then 61 else 19))) else (if q < 444755561 then (if q < 444171703 then 227 else 379) else (if q < 444755567 then 10883 else (if q < 444836827 then 137 else 61)))))

private def factor63 (q : ℕ) : ℕ :=
  (if q < 455682047 then (if q < 455389183 then (if q < 455041471 then (if q < 453313501 then 79 else 1801) else (if q < 455087131 then 1699 else (if q < 455265703 then 23 else 23))) else (if q < 455663567 then (if q < 455589451 then 17 else 23) else (if q < 455681503 then 19 else (if q < 455681983 then 19 else 853)))) else (if q < 457631743 then (if q < 456828451 then (if q < 455685143 then 37 else 59) else (if q < 456881167 then 61 else (if q < 456883711 then 29 else 2617))) else (if q < 459192191 then (if q < 459191023 then 199 else 43) else (if q < 459272783 then 751 else (if q < 459273211 then 107 else 107)))))

private def factor64 (q : ℕ) : ℕ :=
  (if q < 484189583 then (if q < 481802821 then (if q < 472604287 then (if q < 459276287 then 19 else 467) else (if q < 481438417 then 13037 else (if q < 481711231 then 101 else 8069))) else (if q < 484072691 then (if q < 484045951 then 127 else 37) else (if q < 484075231 then 41 else (if q < 484189571 then 47 else 563)))) else (if q < 487884031 then (if q < 484258111 then (if q < 484217087 then 23 else 5813) else (if q < 487881871 then 19 else (if q < 487883887 then 2351 else 37))) else (if q < 488024491 then (if q < 487884281 then 1619 else 271) else (if q < 488069503 then 17 else (if q < 488071141 then 89 else 9181)))))

private def factor65 (q : ℕ) : ℕ :=
  (if q < 497458207 then (if q < 493635271 then (if q < 493512703 then (if q < 493362487 then 467 else 3323) else (if q < 493584991 then 17 else (if q < 493597183 then 23 else 71))) else (if q < 497246977 then (if q < 497197087 then 73 else 73) else (if q < 497250157 then 10139 else (if q < 497250301 then 12547 else 12269)))) else (if q < 515900383 then (if q < 515834881 then (if q < 497481727 then 41 else 17) else (if q < 515835391 then 421 else (if q < 515896351 then 41 else 347))) else (if q < 519474271 then (if q < 516022327 then 1291 else 73) else (if q < 519569143 then 43 else (if q < 519833623 then 211 else 269)))))

private def factor66 (q : ℕ) : ℕ :=
  (if q < 556490723 then (if q < 520091581 then (if q < 520030207 then (if q < 520027231 then 17 else 41) else (if q < 520089631 then 23 else (if q < 520089727 then 587 else 173))) else (if q < 532579063 then (if q < 520091647 then 347 else 37) else (if q < 536803327 then 19 else (if q < 536870911 then 5197 else 233)))) else (if q < 581911247 then (if q < 577508423 then (if q < 577498813 then 1511 else 1103) else (if q < 581864407 then 1109 else (if q < 581911243 then 103 else 71))) else (if q < 582084031 then (if q < 582051871 then 23 else 19) else (if q < 592558591 then 373 else (if q < 592944151 then 23 else 47)))))

private def factor67 (q : ℕ) : ℕ :=
  (if q < 596139871 then (if q < 595748863 then (if q < 593168383 then (if q < 593082367 then 14723 else 683) else (if q < 593222527 then 1951 else (if q < 593227903 then 14533 else 17))) else (if q < 596137721 then (if q < 596009983 then 163 else 149) else (if q < 596138303 then 761 else (if q < 596139007 then 17 else 6971)))) else (if q < 600724021 then (if q < 600700927 then (if q < 596626111 then 2591 else 193) else (if q < 600711043 then 43 else (if q < 600722503 then 353 else 107))) else (if q < 600833983 then (if q < 600832901 then 229 else 41) else (if q < 607440241 then 151 else (if q < 607510087 then 19 else 157)))))

private def factor68 (q : ℕ) : ℕ :=
  (if q < 632578591 then (if q < 627658741 then (if q < 607584253 then (if q < 607580191 then 389 else 31) else (if q < 612293047 then 421 else (if q < 625423387 then 53 else 17))) else (if q < 628489471 then (if q < 627689371 then 281 else 47) else (if q < 630183871 then 11971 else (if q < 630552883 then 313 else 59)))) else (if q < 645818113 then (if q < 633360883 then (if q < 632628481 then 23 else 191) else (if q < 633476611 then 15859 else (if q < 645802111 then 709 else 41))) else (if q < 647118847 then (if q < 646520647 then 19 else 37) else (if q < 647957983 then 29 else (if q < 647958007 then 179 else 19)))))

private def factor69 (q : ℕ) : ℕ :=
  (if q < 650784367 then (if q < 648966137 then (if q < 648809087 then (if q < 648809071 then 41 else 131) else (if q < 648809467 then 4903 else (if q < 648809471 then 37 else 17))) else (if q < 650686081 then (if q < 649003007 then 23 else 19) else (if q < 650758561 then 827 else (if q < 650758567 then 7873 else 293)))) else (if q < 651786241 then (if q < 650837503 then (if q < 650805247 then 71 else 37) else (if q < 650903551 then 17 else (if q < 651576703 then 73 else 613))) else (if q < 651808351 then (if q < 651807103 then 19 else 19) else (if q < 652213027 then 479 else (if q < 653910013 then 211 else 47)))))

private def factor70 (q : ℕ) : ℕ :=
  (if q < 736485601 then (if q < 679526047 then (if q < 654204511 then (if q < 654178303 then 263 else 19) else (if q < 663463711 then 37 else (if q < 663897631 then 29 else 199))) else (if q < 685321751 then (if q < 679970471 then 47 else 17) else (if q < 685323263 then 17923 else (if q < 722562383 then 409 else 101)))) else (if q < 742338721 then (if q < 736634677 then (if q < 736626643 then 107 else 17) else (if q < 741990103 then 43 else (if q < 742282663 then 461 else 1327))) else (if q < 745870847 then (if q < 742339063 then 19 else 19) else (if q < 745872367 then 251 else (if q < 745872377 then 43 else 233)))))

private def factor71 (q : ℕ) : ℕ :=
  (if q < 776436607 then (if q < 772835071 then (if q < 772533703 then (if q < 746104207 then 4789 else 197) else (if q < 772712701 then 17 else (if q < 772725487 then 1483 else 193))) else (if q < 773525503 then (if q < 773001247 then 71 else 113) else (if q < 774037567 then 683 else (if q < 774041117 then 149 else 29)))) else (if q < 779087863 then (if q < 778092031 then (if q < 777024223 then 131 else 97) else (if q < 778092541 then 109 else (if q < 778654453 then 19 else 449))) else (if q < 779521081 then (if q < 779091967 then 41 else 20201) else (if q < 779616127 then 67 else (if q < 779616247 then 149 else 359)))))

private def factor72 (q : ℕ) : ℕ :=
  (if q < 780138311 then (if q < 780135871 then (if q < 780075007 then (if q < 779997661 then 53 else 53) else (if q < 780128191 then 73 else (if q < 780134447 then 23 else 23))) else (if q < 780137327 then (if q < 780135931 then 191 else 29) else (if q < 780137447 then 17 else (if q < 780137471 then 12799 else 59)))) else (if q < 796022791 then (if q < 780140527 then (if q < 780140287 then 23 else 401) else (if q < 794850943 then 11243 else (if q < 795958783 then 31 else 311))) else (if q < 798490591 then (if q < 797865883 then 4789 else 23) else (if q < 798868591 then 31 else (if q < 798868607 then 23 else 17)))))

private def factor73 (q : ℕ) : ℕ :=
  (if q < 805206847 then (if q < 802416661 then (if q < 802144807 then (if q < 801112063 then 929 else 17) else (if q < 802225663 then 89 else (if q < 802226167 then 71 else 191))) else (if q < 804995101 then (if q < 803201023 then 53 else 17) else (if q < 805158911 then 17 else (if q < 805175263 then 109 else 5059)))) else (if q < 805305343 then (if q < 805300031 then (if q < 805206911 then 1201 else 7681) else (if q < 805304063 then 3037 else (if q < 805304783 then 47 else 113))) else (if q < 838219303 then (if q < 805306367 then 211 else 15683) else (if q < 844311751 then 1979 else (if q < 844644103 then 43 else 37)))))

private def factor74 (q : ℕ) : ℕ :=
  (if q < 872303743 then (if q < 865146133 then (if q < 865078783 then (if q < 845148823 then 16301 else 19) else (if q < 865079041 then 23 else (if q < 865079167 then 487 else 823))) else (if q < 865288183 then (if q < 865178893 then 17 else 1019) else (if q < 865440991 then 43 else (if q < 871784503 then 157 else 67)))) else (if q < 885118447 then (if q < 872415223 then (if q < 872412733 then 271 else 157) else (if q < 881661631 then 547 else (if q < 882302527 then 673 else 641))) else (if q < 888315391 then (if q < 885213151 then 17 else 61) else (if q < 888350431 then 107 else (if q < 888481927 then 47 else 23)))))

private def factor75 (q : ℕ) : ℕ :=
  (if q < 911370287 then (if q < 910180351 then (if q < 889511123 then (if q < 889249783 then 31 else 167) else (if q < 906625567 then 89 else (if q < 906626857 then 79 else 19))) else (if q < 911327047 then (if q < 911326847 then 19 else 409) else (if q < 911327071 then 2659 else (if q < 911327231 then 283 else 5431)))) else (if q < 915001783 then (if q < 913601131 then (if q < 911371711 then 863 else 23) else (if q < 913768447 then 17 else (if q < 914941303 then 43 else 16763))) else (if q < 916160383 then (if q < 915029887 then 73 else 47) else (if q < 918384377 then 103 else (if q < 918546427 then 461 else 47)))))

private def factor76 (q : ℕ) : ℕ :=
  (if q < 968379161 then (if q < 962879383 then (if q < 945258373 then (if q < 918551407 then 359 else 79) else (if q < 945260863 then 1583 else (if q < 962860981 then 41 else 193))) else (if q < 963608101 then (if q < 962903167 then 23 else 181) else (if q < 968145377 then 463 else (if q < 968145383 then 67 else 4639)))) else (if q < 976009261 then (if q < 975767423 then (if q < 975741967 then 149 else 5413) else (if q < 975767783 then 47 else (if q < 975768557 then 59 else 14401))) else (if q < 976196383 then (if q < 976171843 then 607 else 67) else (if q < 986988031 then 19 else (if q < 987270751 then 983 else 29)))))

private def factor77 (q : ℕ) : ℕ :=
  (if q < 1031669767 then (if q < 994992127 then (if q < 994846087 then (if q < 994785367 then 83 else 37) else (if q < 994883653 then 307 else (if q < 994967551 then 23 else 17))) else (if q < 995091967 then (if q < 995049463 then 25013 else 173) else (if q < 1030890493 then 179 else (if q < 1031654527 then 12437 else 1993)))) else (if q < 1039007743 then (if q < 1032054823 then (if q < 1031800831 then 24337 else 29) else (if q < 1032056863 then 167 else (if q < 1038880903 then 53 else 43))) else (if q < 1039793023 then (if q < 1039130887 then 3343 else 5879) else (if q < 1039798303 then 79 else (if q < 1039996927 then 89 else 29)))))

private def factor78 (q : ℕ) : ℕ :=
  (if q < 1163759941 then (if q < 1073610751 then (if q < 1040187391 then (if q < 1040183167 then 107 else 2063) else (if q < 1073545183 then 79 else (if q < 1073604607 then 1483 else 43))) else (if q < 1073733631 then (if q < 1073733613 then 19 else 29) else (if q < 1112981447 then 8941 else (if q < 1154245087 then 541 else 23)))) else (if q < 1185267703 then (if q < 1164097631 then (if q < 1164084223 then 73 else 163) else (if q < 1164111383 then 137 else (if q < 1177175953 then 877 else 71))) else (if q < 1186014943 then (if q < 1185869617 then 163 else 14437) else (if q < 1186037791 then 29 else (if q < 1186156801 then 41 else 53)))))

private def factor79 (q : ℕ) : ℕ :=
  (if q < 1192359151 then (if q < 1192276607 then (if q < 1186463743 then (if q < 1186445047 then 61 else 1237) else (if q < 1192003711 then 3803 else (if q < 1192275443 then 337 else 2437))) else (if q < 1192276991 then (if q < 1192276927 then 193 else 79) else (if q < 1192279807 then 149 else (if q < 1192280051 then 67 else 197)))) else (if q < 1201488643 then (if q < 1201401847 then (if q < 1192663543 then 37 else 17) else (if q < 1201405951 then 5741 else (if q < 1201448047 then 107 else 29))) else (if q < 1201664657 then (if q < 1201658923 then 79 else 17) else (if q < 1201666567 then 16927 else (if q < 1214954647 then 20789 else 27827)))))

private def factor80 (q : ℕ) : ℕ :=
  (if q < 1263645247 then (if q < 1224587263 then (if q < 1215168511 then (if q < 1215102463 then 127 else 59) else (if q < 1224381463 then 571 else (if q < 1224585511 then 17 else 19))) else (if q < 1224733261 then (if q < 1224727423 then 29 else 359) else (if q < 1255230337 then 17 else (if q < 1255251463 then 8219 else 541)))) else (if q < 1292972521 then (if q < 1266859903 then (if q < 1264784671 then 139 else 43) else (if q < 1290859747 then 19 else (if q < 1291172191 then 31 else 29))) else (if q < 1295915773 then (if q < 1295915743 then 31 else 137) else (if q < 1295916007 then 53 else (if q < 1295916031 then 47 else 727)))))

private def factor81 (q : ℕ) : ℕ :=
  (if q < 1301675743 then (if q < 1301024743 then (if q < 1297618943 then (if q < 1297612291 then 2311 else 31) else (if q < 1297932287 then 2297 else (if q < 1301023231 then 37 else 613))) else (if q < 1301535973 then (if q < 1301451607 then 317 else 19) else (if q < 1301610367 then 109 else (if q < 1301648191 then 73 else 227)))) else (if q < 1303604221 then (if q < 1301797171 then (if q < 1301676031 then 683 else 3049) else (if q < 1301806591 then 23 else (if q < 1302940543 then 31 else 3083))) else (if q < 1304268067 then (if q < 1303616653 then 61 else 34061) else (if q < 1304424811 then 17 else (if q < 1307596943 then 8783 else 23)))))

private def factor82 (q : ℕ) : ℕ :=
  (if q < 1370646527 then (if q < 1359926107 then (if q < 1359052087 then (if q < 1307836391 then 23 else 73) else (if q < 1359871103 then 11321 else (if q < 1359924583 then 29 else 27611))) else (if q < 1359938351 then (if q < 1359926111 then 577 else 431) else (if q < 1370643503 then 97 else (if q < 1370645503 then 37 else 19)))) else (if q < 1473104953 then (if q < 1445124767 then (if q < 1444857577 then 5741 else 43) else (if q < 1472820373 then 3251 else (if q < 1473079093 then 1453 else 349))) else (if q < 1476219967 then (if q < 1473253261 then 97 else 1597) else (if q < 1479613537 then 4703 else (if q < 1480454011 then 1171 else 31)))))

private def factor83 (q : ℕ) : ℕ :=
  (if q < 1545471127 then (if q < 1491750527 then (if q < 1487863807 then (if q < 1484641471 then 31 else 131) else (if q < 1491740933 then 1373 else (if q < 1491750473 then 197 else 31))) else (if q < 1540023703 then (if q < 1492208407 then 17 else 41) else (if q < 1545067423 then 53 else (if q < 1545425407 then 17 else 23)))) else (if q < 1548066983 then (if q < 1546010623 then (if q < 1545516031 then 43 else 19) else (if q < 1546050643 then 1619 else (if q < 1548059647 then 1181 else 61))) else (if q < 1548084787 then (if q < 1548082247 then 53 else 19) else (if q < 1551763327 then 17 else (if q < 1551763453 then 47 else 293)))))

private def factor84 (q : ℕ) : ℕ :=
  (if q < 1559232511 then (if q < 1557984811 then (if q < 1556185087 then (if q < 1554081943 then 163 else 199) else (if q < 1557643231 then 47 else (if q < 1557659647 then 271 else 619))) else (if q < 1558175743 then (if q < 1558052863 then 47 else 227) else (if q < 1558180963 then 1613 else (if q < 1559042167 then 37 else 499)))) else (if q < 1559995231 then (if q < 1559633983 then (if q < 1559570503 then 19 else 421) else (if q < 1559887807 then 439 else (if q < 1559961631 then 23 else 47))) else (if q < 1560264703 then (if q < 1560025087 then 29 else 79) else (if q < 1560268991 then 103 else (if q < 1560269173 then 29 else 53)))))

private def factor85 (q : ℕ) : ℕ :=
  (if q < 1592046583 then (if q < 1560281081 then (if q < 1560274927 then (if q < 1560271807 then 22717 else 631) else (if q < 1560274943 then 19 else (if q < 1560276623 then 17 else 79))) else (if q < 1589706751 then (if q < 1589702143 then 137 else 41) else (if q < 1591913503 then 53 else (if q < 1591916551 then 4451 else 109)))) else (if q < 1597737191 then (if q < 1596706921 then (if q < 1596524191 then 17 else 19) else (if q < 1596710911 then 27457 else (if q < 1596981247 then 1777 else 67))) else (if q < 1598026267 then (if q < 1598017583 then 151 else 307) else (if q < 1598027791 then 53 else (if q < 1602028543 then 43 else 61)))))

private def factor86 (q : ℕ) : ℕ :=
  (if q < 1610350591 then (if q < 1604571181 then (if q < 1604386807 then (if q < 1604386687 then 17 else 1693) else (if q < 1604386813 then 29 else (if q < 1604448253 then 103 else 17))) else (if q < 1605337087 then (if q < 1605337021 then 619 else 29) else (if q < 1605361663 then 53 else (if q < 1610317823 then 17 else 1663)))) else (if q < 1610600443 then (if q < 1610414587 then (if q < 1610413823 then 839 else 31) else (if q < 1610414591 then 137 else (if q < 1610600423 then 3929 else 71))) else (if q < 1610607871 then (if q < 1610600447 then 31 else 1823) else (if q < 1610608127 then 43 else (if q < 1610609551 then 349 else 197)))))

private def factor87 (q : ℕ) : ℕ :=
  (if q < 1731185767 then (if q < 1689663847 then (if q < 1688849671 then (if q < 1687372927 then 17 else 17) else (if q < 1689288703 then 73 else (if q < 1689638911 then 39103 else 31))) else (if q < 1730357791 then (if q < 1690277887 then 17 else 17) else (if q < 1730456821 then 11351 else (if q < 1730987647 then 349 else 19)))) else (if q < 1776593407 then (if q < 1744825471 then (if q < 1731195673 then 863 else 7529) else (if q < 1744830463 then 23 else (if q < 1776440647 then 229 else 31))) else (if q < 1779355663 then (if q < 1777113343 then 839 else 17) else (if q < 1779667583 then 2551 else (if q < 1813160707 then 179 else 29)))))

private def factor88 (q : ℕ) : ℕ :=
  (if q < 1822726141 then (if q < 1822653691 then (if q < 1820348527 then (if q < 1813259263 then 34721 else 8741) else (if q < 1822283641 then 67 else (if q < 1822653311 then 359 else 59))) else (if q < 1822654271 then (if q < 1822654111 then 17 else 36919) else (if q < 1822654451 then 149 else (if q < 1822726111 then 19157 else 17)))) else (if q < 1830227821 then (if q < 1827534847 then (if q < 1827341311 then 89 else 37) else (if q < 1827536863 then 29 else (if q < 1830003583 then 379 else 131))) else (if q < 1836731263 then (if q < 1836534823 then 373 else 29) else (if q < 1836768767 then 23 else (if q < 1837092863 then 283 else 41)))))

private def factor89 (q : ℕ) : ℕ :=
  (if q < 1951537141 then (if q < 1927211287 then (if q < 1837105103 then (if q < 1837102807 then 911 else 17) else (if q < 1925753671 then 179 else (if q < 1926833023 then 29 else 17))) else (if q < 1951534847 then (if q < 1927244383 then 19 else 307) else (if q < 1951535567 then 31 else (if q < 1951537127 then 1031 else 8171)))) else (if q < 1974551167 then (if q < 1952097967 then (if q < 1951537151 then 31 else 17) else (if q < 1973975917 then 29 else (if q < 1974541087 then 8803 else 163))) else (if q < 1988993023 then (if q < 1974622207 then 2683 else 59) else (if q < 1989000631 then 61 else (if q < 1989000703 then 733 else 31)))))

private def factor90 (q : ℕ) : ℕ :=
  (if q < 2077999633 then (if q < 1990181917 then (if q < 1989692191 then (if q < 1989001213 then 17 else 1033) else (if q < 1989741337 then 2357 else (if q < 1989885943 then 4637 else 103))) else (if q < 2061780991 then (if q < 1990183807 then 107 else 4597) else (if q < 2063339527 then 19 else (if q < 2064089311 then 47 else 43)))) else (if q < 2079993793 then (if q < 2079469663 then (if q < 2078277631 then 251 else 23) else (if q < 2079586303 then 6131 else (if q < 2079834103 then 281 else 4021))) else (if q < 2080358353 then (if q < 2080120831 then 479 else 863) else (if q < 2080358911 then 607 else (if q < 2080366207 then 67 else 19753)))))

private def factor91 (q : ℕ) : ℕ :=
  (if q < 2354261023 then (if q < 2147479423 then (if q < 2147090431 then (if q < 2130702367 then 29 else 61) else (if q < 2147213311 then 7247 else (if q < 2147466751 then 71 else 31))) else (if q < 2326667263 then (if q < 2225962883 then 17 else 37) else (if q < 2327457631 then 37 else (if q < 2328195263 then 79 else 23)))) else (if q < 2372329471 then (if q < 2371993087 then (if q < 2371776607 then 61 else 17) else (if q < 2372310637 then 2053 else (if q < 2372310781 then 139 else 17))) else (if q < 2384550907 then (if q < 2384550887 then 367 else 733) else (if q < 2384550911 then 31 else (if q < 2384552831 then 401 else 43)))))

private def factor92 (q : ℕ) : ℕ :=
  (if q < 2403039377 then (if q < 2384733523 then (if q < 2384560063 then (if q < 2384559487 then 29 else 251) else (if q < 2384560103 then 17 else (if q < 2384560127 then 24239 else 37))) else (if q < 2402896123 then (if q < 2402896087 then 101 else 31) else (if q < 2402896127 then 19 else (if q < 2402945023 then 17 else 12241)))) else (if q < 2430040351 then (if q < 2403336191 then (if q < 2403331607 then 359 else 67) else (if q < 2429760967 then 17359 else (if q < 2429859253 then 43 else 53))) else (if q < 2430318481 then (if q < 2430076927 then 353 else 883) else (if q < 2449025023 then 19 else (if q < 2449172191 then 347 else 37)))))

private def factor93 (q : ℕ) : ℕ :=
  (if q < 2533893143 then (if q < 2514120823 then (if q < 2449466527 then (if q < 2449454263 then 41 else 6199) else (if q < 2449468717 then 29 else (if q < 2510734537 then 107 else 19))) else (if q < 2521234783 then (if q < 2521234327 then 23 else 53) else (if q < 2521258063 then 5741 else (if q < 2527290463 then 6481 else 29)))) else (if q < 2582883073 then (if q < 2533932307 then (if q < 2533932031 then 19 else 79) else (if q < 2533932311 then 41 else (if q < 2582344441 then 163 else 37))) else (if q < 2583208447 then (if q < 2583011341 then 47 else 73) else (if q < 2586082591 then 491 else (if q < 2591831551 then 149 else 67)))))

private def factor94 (q : ℕ) : ℕ :=
  (if q < 2607208447 then (if q < 2595237871 then (if q < 2595094423 then (if q < 2594668543 then 2039 else 4003) else (if q < 2595236351 then 19 else (if q < 2595237487 then 37 else 269))) else (if q < 2602903207 then (if q < 2602744327 then 613 else 769) else (if q < 2603332201 then 29 else (if q < 2603614207 then 18191 else 1303)))) else (if q < 2616817663 then (if q < 2615193883 then (if q < 2608837183 then 23 else 40253) else (if q < 2615672783 then 31 else (if q < 2615672831 then 37 else 67))) else (if q < 2719742203 then (if q < 2616819607 then 23 else 7043) else (if q < 2719832977 then 23 else (if q < 2719876703 then 337 else 32971)))))

private def factor95 (q : ℕ) : ℕ :=
  (if q < 2967961987 then (if q < 2952319267 then (if q < 2741293031 then (if q < 2741287007 then 1877 else 757) else (if q < 2890061821 then 71 else (if q < 2946158191 then 13463 else 17))) else (if q < 2960908031 then (if q < 2960033567 then 41 else 29) else (if q < 2967949441 then 36037 else (if q < 2967950527 then 83 else 4679)))) else (if q < 2983489511 then (if q < 2973716461 then (if q < 2969354887 then 52561 else 25189) else (if q < 2983481867 then 47 else (if q < 2983489471 then 1619 else 911))) else (if q < 3080044927 then (if q < 2984490547 then 17 else 13063) else (if q < 3080047903 then 41 else (if q < 3090901951 then 43 else 8599)))))

private def factor96 (q : ℕ) : ℕ :=
  (if q < 3115797247 then (if q < 3106860817 then (if q < 3104260351 then (if q < 3096164471 then 2221 else 13313) else (if q < 3104285563 then 101 else (if q < 3105069313 then 47 else 661))) else (if q < 3115280383 then (if q < 3112370167 then 127 else 173) else (if q < 3115286527 then 43 else (if q < 3115311103 then 2621 else 8053)))) else (if q < 3118084351 then (if q < 3115984483 then (if q < 3115971073 then 17 else 61) else (if q < 3116081953 then 173 else (if q < 3118084327 then 2767 else 43))) else (if q < 3118464991 then (if q < 3118441231 then 71 else 139) else (if q < 3119141023 then 101 else (if q < 3119611903 then 19 else 2917)))))

private def factor97 (q : ℕ) : ℕ :=
  (if q < 3120543487 then (if q < 3120300031 then (if q < 3119982847 then (if q < 3119923327 then 37 else 29) else (if q < 3119990647 then 16747 else (if q < 3120132101 then 827 else 19))) else (if q < 3120513007 then (if q < 3120512767 then 43 else 61) else (if q < 3120513023 then 67 else (if q < 3120538367 then 9091 else 103)))) else (if q < 3120549503 then (if q < 3120548863 then (if q < 3120543743 then 53 else 41) else (if q < 3120549451 then 8011 else (if q < 3120549491 then 1693 else 103))) else (if q < 3120549791 then (if q < 3120549631 then 17957 else 17) else (if q < 3120553231 then 16763 else (if q < 3120561151 then 19001 else 23509)))))

private def factor98 (q : ℕ) : ℕ :=
  (if q < 3195994111 then (if q < 3184093183 then (if q < 3179025391 then (if q < 3120562163 then 41 else 1019) else (if q < 3179405287 then 271 else (if q < 3179405311 then 47 else 41))) else (if q < 3193962367 then (if q < 3191856211 then 17 else 23) else (if q < 3195466303 then 23 else (if q < 3195474383 then 19 else 1847)))) else (if q < 3204038743 then (if q < 3196053551 then (if q < 3196053547 then 269 else 29) else (if q < 3196059583 then 239 else (if q < 3203861503 then 53 else 83))) else (if q < 3204054031 then (if q < 3204044863 then 3313 else 109) else (if q < 3204423043 then 23 else (if q < 3208762861 then 23 else 67)))))

private def factor99 (q : ℕ) : ℕ :=
  (if q < 3221200847 then (if q < 3220635647 then (if q < 3209280961 then (if q < 3208904701 then 44699 else 89) else (if q < 3209685013 then 17 else (if q < 3220308031 then 3463 else 953))) else (if q < 3220827391 then (if q < 3220701151 then 2141 else 79) else (if q < 3221200027 then 971 else (if q < 3221200841 then 29 else 691)))) else (if q < 3374745823 then (if q < 3221225471 then (if q < 3221218303 then 73 else 227) else (if q < 3348380653 then 431 else (if q < 3352991743 then 3797 else 7643))) else (if q < 3377725951 then (if q < 3377247007 then 43 else 173) else (if q < 3378164983 then 3511 else (if q < 3378564103 then 19 else 42331)))))

private def factor100 (q : ℕ) : ℕ :=
  (if q < 3489231583 then (if q < 3461971993 then (if q < 3461218303 then (if q < 3460730263 then 10939 else 61) else (if q < 3461322967 then 59 else (if q < 3461763967 then 19 else 11083))) else (if q < 3462397951 then (if q < 3462371281 then 41023 else 59) else (if q < 3487124743 then 37 else (if q < 3489021847 then 41 else 4261)))) else (if q < 3540473791 then (if q < 3489654061 then (if q < 3489234943 then 23 else 89) else (if q < 3526459291 then 59 else (if q < 3526646527 then 23 else 37))) else (if q < 3553368877 then (if q < 3540829051 then 18049 else 6079) else (if q < 3553401727 then 23 else (if q < 3554208001 then 17 else 19)))))

private def factor101 (q : ℕ) : ℕ :=
  (if q < 3645308903 then (if q < 3626508013 then (if q < 3559370207 then (if q < 3559367423 then 53 else 109) else (if q < 3626322943 then 47 else (if q < 3626469631 then 883 else 17))) else (if q < 3644567287 then (if q < 3643089103 then 991 else 17) else (if q < 3645306617 then 17 else (if q < 3645308543 then 17 else 239)))) else (if q < 3645486553 then (if q < 3645452287 then (if q < 3645446143 then 29 else 97) else (if q < 3645456343 then 101 else (if q < 3645481127 then 79 else 223))) else (if q < 3660662143 then (if q < 3645486847 then 16223 else 29) else (if q < 3674185693 then 2293 else (if q < 3674185727 then 15391 else 53)))))

private def factor102 (q : ℕ) : ℕ :=
  (if q < 3903074303 then (if q < 3674210303 then (if q < 3674202127 then (if q < 3674202121 then 23 else 19) else (if q < 3674205631 then 293 else (if q < 3674210207 then 17 else 43))) else (if q < 3854041783 then (if q < 3851612671 then 29 else 509) else (if q < 3903071231 then 47 else (if q < 3903073157 then 193 else 19)))) else (if q < 3948075223 then (if q < 3904555903 then (if q < 3903092293 then 6131 else 31) else (if q < 3904569133 then 17 else (if q < 3947454871 then 31 else 653))) else (if q < 3949244407 then (if q < 3949102327 then 17 else 43) else (if q < 3949270993 then 40949 else (if q < 3949297663 then 101 else 167)))))

private def factor103 (q : ℕ) : ℕ :=
  (if q < 3980394391 then (if q < 3979968511 then (if q < 3979771903 then (if q < 3979141471 then 59 else 41) else (if q < 3979870207 then 23 else (if q < 3979908607 then 19 else 17))) else (if q < 3980364127 then (if q < 3980263423 then 31 else 83) else (if q < 3980367871 then 26723 else (if q < 3980386903 then 56821 else 137)))) else (if q < 4128243583 then (if q < 4123561951 then (if q < 3980394493 then 29 else 19) else (if q < 4126678561 then 487 else (if q < 4127201041 then 23 else 55819))) else (if q < 4159698943 then (if q < 4155269983 then 29 else 2617) else (if q < 4160717311 then 79 else (if q < 4160717761 then 7823 else 41)))))

private def factor104 (q : ℕ) : ℕ :=
  (if q < 4294967293 then (if q < 4261404481 then (if q < 4160737663 then (if q < 4160732671 then 67 else 151) else (if q < 4160741503 then 43 else (if q < 4261380223 then 71 else 23))) else (if q < 4294436863 then (if q < 4294418431 then 3931 else 37) else (if q < 4294443007 then 21407 else (if q < 4294959103 then 33601 else 59)))) else (if q < 4653614863 then (if q < 4620067391 then (if q < 4616980351 then 9241 else 29) else (if q < 4620071111 then 9679 else (if q < 4652766493 then 23 else 19))) else (if q < 4655289983 then (if q < 4655289823 then 23 else 29473) else (if q < 4656390511 then 199 else (if q < 4656444007 then 109 else 17)))))

private def factor105 (q : ℕ) : ℕ :=
  (if q < 4769107711 then (if q < 4769022463 then (if q < 4739965501 then (if q < 4706923783 then 37 else 109) else (if q < 4744627207 then 107 else (if q < 4745780191 then 101 else 13159))) else (if q < 4769101823 then (if q < 4769101811 then 37 else 313) else (if q < 4769105647 then 29 else (if q < 4769106431 then 1873 else 67)))) else (if q < 4769874943 then (if q < 4769107961 then (if q < 4769107943 then 19 else 7583) else (if q < 4769118943 then 4657 else (if q < 4769119231 then 1867 else 1451))) else (if q < 4804743871 then (if q < 4771823401 then 17 else 29873) else (if q < 4805694463 then 47 else (if q < 4805792191 then 73 else 3863)))))

private def factor106 (q : ℕ) : ℕ :=
  (if q < 4898321023 then (if q < 4860374821 then (if q < 4806658631 then (if q < 4806635711 then 103 else 29) else (if q < 4806672383 then 193 else (if q < 4859818591 then 19 else 43))) else (if q < 4860641503 then (if q < 4860408823 then 73 else 36979) else (if q < 4860674047 then 19 else (if q < 4897824823 then 31 else 67559)))) else (if q < 5021269933 then (if q < 4898914303 then (if q < 4898422783 then 67 else 1129) else (if q < 4898933047 then 71 else (if q < 5020826281 then 23 else 307))) else (if q < 5059291681 then (if q < 5041467007 then 10723 else 53) else (if q < 5061054463 then 17 else (if q < 5067440383 then 43 else 149)))))

private def factor107 (q : ℕ) : ℕ :=
  (if q < 5183664127 then (if q < 5164786687 then (if q < 5163438991 then (if q < 5067864623 then 31 else 19) else (if q < 5164688863 then 26119 else (if q < 5164688887 then 2999 else 71))) else (if q < 5166546943 then (if q < 5166531967 then 41 else 32479) else (if q < 5171041957 then 421 else (if q < 5172145441 then 19 else 2153)))) else (if q < 5204099071 then (if q < 5190449167 then (if q < 5186780671 then 1451 else 12253) else (if q < 5190474251 then 193 else (if q < 5191728823 then 73 else 293))) else (if q < 5206703101 then (if q < 5205750751 then 23 else 42899) else (if q < 5206704127 then 17 else (if q < 5207188687 then 149 else 21803)))))

private def factor108 (q : ℕ) : ℕ :=
  (if q < 5231344123 then (if q < 5217057343 then (if q < 5214416887 then (if q < 5211333121 then 167 else 32569) else (if q < 5214466687 then 43 else (if q < 5216758783 then 67 else 53))) else (if q < 5217699247 then (if q < 5217072271 then 467 else 211) else (if q < 5231280127 then 23 else (if q < 5231339011 then 19 else 7901)))) else (if q < 5482610101 then (if q < 5231345653 then (if q < 5231344127 then 37 else 34589) else (if q < 5231345663 then 23 else (if q < 5233639423 then 83 else 173))) else (if q < 5893092607 then (if q < 5780123647 then 57271 else 101) else (if q < 5935898893 then 19583 else (if q < 5935925503 then 3203 else 37)))))

private def factor109 (q : ℕ) : ℕ :=
  (if q < 6206264611 then (if q < 5968833631 then (if q < 5966976991 then (if q < 5966966783 then 2549 else 73) else (if q < 5966978911 then 199 else (if q < 5966979071 then 41 else 29))) else (if q < 6184008967 then (if q < 6182064127 then 827 else 17) else (if q < 6184009981 then 41 else (if q < 6192339151 then 17 else 23)))) else (if q < 6210138631 then (if q < 6207053821 then (if q < 6207053311 then 107 else 17) else (if q < 6208581823 then 17 else (if q < 6208593283 then 31 else 22447))) else (if q < 6230564863 then (if q < 6229812487 then 53 else 97) else (if q < 6230638591 then 103 else (if q < 6231947263 then 101 else 97)))))

private def factor110 (q : ℕ) : ℕ :=
  (if q < 6240264203 then (if q < 6239883281 then (if q < 6236168671 then (if q < 6232778143 then 389 else 2251) else (if q < 6236912203 then 29 else (if q < 6236930047 then 19 else 24419))) else (if q < 6239981311 then (if q < 6239981023 then 29 else 53) else (if q < 6239981381 then 19 else (if q < 6240100351 then 73 else 113)))) else (if q < 6241099583 then (if q < 6241086847 then (if q < 6241026047 then 151 else 113) else (if q < 6241087231 then 59 else (if q < 6241098911 then 16183 else 277))) else (if q < 6358034401 then (if q < 6241124327 then 31 else 83) else (if q < 6358802413 then 127 else (if q < 6358802431 then 347 else 1447)))))

private def factor111 (q : ℕ) : ℕ :=
  (if q < 6392069003 then (if q < 6386864233 then (if q < 6386096767 then (if q < 6385674181 then 173 else 17) else (if q < 6386827687 then 17 else (if q < 6386843647 then 113 else 7741))) else (if q < 6391076863 then (if q < 6386875903 then 2677 else 107) else (if q < 6391078657 then 1999 else (if q < 6391078783 then 12211 else 29)))) else (if q < 6408878173 then (if q < 6392107103 then (if q < 6392070527 then 17 else 101) else (if q < 6392111071 then 73 else (if q < 6408077503 then 131 else 19))) else (if q < 6417513481 then (if q < 6417009601 then 97 else 17) else (if q < 6417547231 then 17 else (if q < 6417743743 then 2879 else 163)))))

private def factor112 (q : ℕ) : ℕ :=
  (if q < 6441402367 then (if q < 6419382271 then (if q < 6418325503 then (if q < 6418321453 then 19 else 271) else (if q < 6418598503 then 17 else (if q < 6418598623 then 41 else 29))) else (if q < 6440222911 then (if q < 6420270853 then 23 else 23) else (if q < 6441091081 then 79 else (if q < 6441132031 then 29 else 19)))) else (if q < 6442400057 then (if q < 6441658367 then (if q < 6441658351 then 29 else 3109) else (if q < 6441664511 then 47 else (if q < 6442400023 then 30431 else 193))) else (if q < 6442438207 then (if q < 6442401683 then 13789 else 23) else (if q < 6442438271 then 23 else (if q < 6442450943 then 59 else 101)))))

private def factor113 (q : ℕ) : ℕ :=
  (if q < 6975125503 then (if q < 6921827287 then (if q < 6755398687 then (if q < 6752725873 then 58537 else 17) else (if q < 6758555647 then 1601 else (if q < 6921038023 then 29 else 677))) else (if q < 6923950591 then (if q < 6922698751 then 17 else 41) else (if q < 6924743071 then 3691 else (if q < 6974236183 then 653 else 45757)))) else (if q < 7052699743 then (if q < 6979268503 then (if q < 6978043903 then 43 else 67) else (if q < 6979301887 then 3313 else (if q < 6979308541 then 1367 else 50647))) else (if q < 7106733343 then (if q < 7106523133 then 1019 else 389) else (if q < 7106822143 then 19 else (if q < 7107836737 then 179 else 331)))))

private def factor114 (q : ℕ) : ℕ :=
  (if q < 7290614783 then (if q < 7253016031 then (if q < 7118707711 then (if q < 7118670287 then 157 else 17) else (if q < 7252641301 then 191 else (if q < 7252645123 then 31 else 22013))) else (if q < 7281394111 then (if q < 7264805983 then 3187 else 53) else (if q < 7286226943 then 19 else (if q < 7290614767 then 131 else 151)))) else (if q < 7290973111 then (if q < 7290617843 then (if q < 7290617783 then 43 else 16069) else (if q < 7290896383 then 547 else (if q < 7290962303 then 67 else 23))) else (if q < 7309365247 then (if q < 7309255231 then 31 else 277) else (if q < 7310098687 then 23 else (if q < 7310114743 then 193 else 31)))))

private def factor115 (q : ℕ) : ℕ :=
  (if q < 7806142207 then (if q < 7348371391 then (if q < 7320911287 then (if q < 7320238957 then 5261 else 23) else (if q < 7347056383 then 1033 else (if q < 7347075017 then 109 else 101))) else (if q < 7348404247 then (if q < 7348399571 then 19 else 5407) else (if q < 7747032961 then 467 else (if q < 7806139391 then 359 else 7237)))) else (if q < 7893799807 then (if q < 7806148463 then (if q < 7806142271 then 89 else 31) else (if q < 7806184591 then 71 else (if q < 7809571327 then 29 else 29))) else (if q < 7895754751 then (if q < 7895059231 then 53 else 60953) else (if q < 7895903671 then 743 else (if q < 7897554943 then 839 else 55793)))))

private def factor116 (q : ℕ) : ℕ :=
  (if q < 7960735231 then (if q < 7958965351 then (if q < 7955153407 then (if q < 7898595301 then 19 else 17) else (if q < 7956004717 then 1181 else (if q < 7958768767 then 4603 else 487))) else (if q < 7959725233 then (if q < 7959679687 then 24077 else 397) else (if q < 7959809623 then 19 else (if q < 7959936997 then 6007 else 419)))) else (if q < 8313110527 then (if q < 8253366271 then (if q < 7960788991 then 17 else 31391) else (if q < 8256357247 then 269 else (if q < 8313106303 then 41 else 57329))) else (if q < 8318289943 then (if q < 8317337983 then 19 else 61) else (if q < 8318320903 then 181 else (if q < 8318337541 then 53 else 17)))))

private def factor117 (q : ℕ) : ℕ :=
  (if q < 8521265023 then (if q < 8321434111 then (if q < 8319942661 then (if q < 8319401983 then 101 else 353) else (if q < 8320434181 then 19 else (if q < 8321368063 then 17989 else 17))) else (if q < 8321466367 then (if q < 8321464831 then 79 else 50047) else (if q < 8321499103 then 3089 else (if q < 8521264897 then 19 else 3079)))) else (if q < 8588869633 then (if q < 8521777213 then (if q < 8521773151 then 191 else 2267) else (if q < 8521785343 then 821 else (if q < 8588296201 then 29 else 61))) else (if q < 8589867007 then (if q < 8589866743 then 1447 else 17) else (if q < 8589868927 then 43 else (if q < 9307102801 then 761 else 223)))))

private def factor118 (q : ℕ) : ℕ :=
  (if q < 9489317503 then (if q < 9413339863 then (if q < 9312829951 then (if q < 9310079551 then 2383 else 41) else (if q < 9312872731 then 173 else (if q < 9312888007 then 17 else 353))) else (if q < 9482136877 then (if q < 9417280657 then 401 else 31) else (if q < 9488227591 then 67 else (if q < 9489242551 then 3769 else 941)))) else (if q < 9536494007 then (if q < 9491671261 then (if q < 9491560447 then 307 else 19) else (if q < 9536299951 then 29 else (if q < 9536494003 then 23 else 19))) else (if q < 9538211327 then (if q < 9538203551 then 71 else 41) else (if q < 9538212863 then 53507 else (if q < 9538238431 then 54167 else 19)))))

private def factor119 (q : ℕ) : ℕ :=
  (if q < 9720817663 then (if q < 9613326431 then (if q < 9611584511 then (if q < 9611376703 then 19309 else 113) else (if q < 9613082623 then 19 else (if q < 9613269131 then 19 else 29))) else (if q < 9719043871 then (if q < 9613343743 then 19 else 229) else (if q < 9719567917 then 17 else (if q < 9719600101 then 17191 else 55889)))) else (if q < 9721347841 then (if q < 9720823807 then (if q < 9720823711 then 149 else 14071) else (if q < 9721273927 then 3011 else (if q < 9721283071 then 10891 else 14813))) else (if q < 9796100023 then (if q < 9795649663 then 157 else 97) else (if q < 9796688767 then 73 else (if q < 9796826881 then 3919 else 1511)))))

private def factor120 (q : ℕ) : ℕ :=
  (if q < 10135011223 then (if q < 10041652567 then (if q < 9797875447 then (if q < 9797874871 then 383 else 389) else (if q < 9797875453 then 1553 else (if q < 9797894143 then 257 else 277))) else (if q < 10109280163 then (if q < 10042938151 then 8237 else 41) else (if q < 10133774143 then 17 else (if q < 10134934003 then 41 else 9137)))) else (if q < 10329572611 then (if q < 10326844183 then (if q < 10135728103 then 653 else 163) else (if q < 10329377767 then 47 else (if q < 10329377791 then 101 else 313))) else (if q < 10331832523 then (if q < 10329964543 then 29 else 3083) else (if q < 10333067263 then 29 else (if q < 10343637301 then 4789 else 17)))))

private def factor121 (q : ℕ) : ℕ :=
  (if q < 10413406207 then (if q < 10408195087 then (if q < 10383457663 then (if q < 10380948503 then 821 else 1279) else (if q < 10383458207 then 23 else (if q < 10408189933 then 29 else 743))) else (if q < 10412883967 then (if q < 10411612831 then 71 else 659) else (if q < 10413175603 then 373 else (if q < 10413185533 then 42839 else 47)))) else (if q < 10460775547 then (if q < 10414115233 then (if q < 10413408223 then 37 else 19) else (if q < 10428833791 then 6737 else (if q < 10460748943 then 19 else 43159))) else (if q < 10462671371 then (if q < 10462560223 then 41 else 17) else (if q < 10462691101 then 421 else (if q < 10462691263 then 101 else 3041)))))

private def factor122 (q : ℕ) : ℕ :=
  (if q < 11560247287 then (if q < 10879513243 then (if q < 10877182207 then (if q < 10467272191 then 29 else 5801) else (if q < 10879395907 then 41 else (if q < 10879506751 then 29 else 37))) else (if q < 10965148031 then (if q < 10961656063 then 1619 else 14821) else (if q < 10965220207 then 379 else (if q < 11560247191 then 19 else 24137)))) else (if q < 11878989823 then (if q < 11809277071 then (if q < 11560998143 then 1223 else 223) else (if q < 11825231161 then 18233 else (if q < 11877419551 then 17 else 769))) else (if q < 11933927471 then (if q < 11891201383 then 37 else 29) else (if q < 11933933567 then 43 else (if q < 11933958143 then 233 else 59)))))

private def factor123 (q : ℕ) : ℕ :=
  (if q < 12462830053 then (if q < 12376408063 then (if q < 12317122423 then (if q < 11934004223 then 17 else 29) else (if q < 12360539263 then 7349 else (if q < 12368019967 then 31 else 47))) else (if q < 12414107647 then (if q < 12412347391 then 173 else 29) else (if q < 12417041407 then 239 else (if q < 12449480671 then 199 else 109)))) else (if q < 12473859967 then (if q < 12465403903 then (if q < 12465373411 then 233 else 23) else (if q < 12465435823 then 1171 else (if q < 12472337407 then 31 else 47))) else (if q < 12478431103 then (if q < 12476973583 then 41 else 1307) else (if q < 12479693311 then 17 else (if q < 12479931391 then 4007 else 37)))))

private def factor124 (q : ℕ) : ℕ :=
  (if q < 12482212991 then (if q < 12482197823 then (if q < 12480528407 then (if q < 12480200671 then 467 else 271) else (if q < 12482174911 then 8599 else (if q < 12482197817 then 17 else 101))) else (if q < 12482198527 then (if q < 12482197967 then 1361 else 197) else (if q < 12482199167 then 79 else (if q < 12482212927 then 163 else 139)))) else (if q < 12767424847 then (if q < 12715325341 then (if q < 12482248447 then 17 else 59) else (if q < 12717615103 then 641 else (if q < 12717621151 then 809 else 14557))) else (if q < 12781896703 then (if q < 12781635583 then 17 else 97) else (if q < 12781897727 then 47 else (if q < 12782149693 then 61 else 73)))))

private def factor125 (q : ℕ) : ℕ :=
  (if q < 12835094527 then (if q < 12816210013 then (if q < 12784214207 then (if q < 12784140671 then 35731 else 19) else (if q < 12784222207 then 113 else (if q < 12784238591 then 17 else 149))) else (if q < 12817767811 then (if q < 12817756351 then 151 else 43) else (if q < 12834002821 then 31 else (if q < 12835051447 then 31 else 47)))) else (if q < 12837123847 then (if q < 12835586047 then (if q < 12835567543 then 22147 else 41) else (if q < 12835618687 then 37 else (if q < 12836667391 then 74713 else 21227))) else (if q < 12880658761 then (if q < 12837197311 then 29 else 2659) else (if q < 12880691521 then 5003 else (if q < 12881232127 then 37273 else 31)))))

private def factor126 (q : ℕ) : ℕ :=
  (if q < 12884803367 then (if q < 12883329023 then (if q < 12882542591 then (if q < 12882542207 then 8039 else 59) else (if q < 12882804223 then 17 else (if q < 12883309567 then 229 else 163))) else (if q < 12884800111 then (if q < 12884800063 then 1237 else 2837) else (if q < 12884800127 then 293 else (if q < 12884800507 then 97 else 41)))) else (if q < 12884865023 then (if q < 12884803583 then (if q < 12884803391 then 6203 else 47) else (if q < 12884862943 then 19 else (if q < 12884865017 then 37 else 31))) else (if q < 12884901881 then (if q < 12884877311 then 84067 else 23) else (if q < 13510903807 then 109 else (if q < 13514096767 then 86729 else 229)))))

private def factor127 (q : ℕ) : ℕ :=
  (if q < 13948538887 then (if q < 13844610943 then (if q < 13841268481 then (if q < 13841266687 then 151 else 97) else (if q < 13841268733 then 193 else (if q < 13842862303 then 73 else 503))) else (if q < 13849485127 then (if q < 13844611063 then 17 else 251) else (if q < 13849552183 then 359 else (if q < 13849591807 then 55793 else 17)))) else (if q < 13958533471 then (if q < 13950255103 then (if q < 13950228493 then 53 else 41491) else (if q < 13956087391 then 10939 else (if q < 13956926461 then 109 else 569))) else (if q < 13958616247 then (if q < 13958536183 then 269 else 167) else (if q < 13958617087 then 19 else (if q < 13958643583 then 4519 else 421)))))

private def factor128 (q : ℕ) : ℕ :=
  (if q < 14506009087 then (if q < 14213494783 then (if q < 14116840447 then (if q < 14106586111 then 661 else 17) else (if q < 14163316207 then 137 else (if q < 14213046271 then 3209 else 197))) else (if q < 14215710841 then (if q < 14213644141 then 389 else 71) else (if q < 14505282607 then 179 else (if q < 14505878143 then 1439 else 31)))) else (if q < 14581233151 then (if q < 14572453303 then (if q < 14506017901 then 31 else 613) else (if q < 14578269151 then 23509 else (if q < 14581229567 then 83 else 53))) else (if q < 14581924607 then (if q < 14581235561 then 71 else 66403) else (if q < 14617618111 then 17 else (if q < 14620295167 then 41 else 59)))))

private def factor129 (q : ℕ) : ℕ :=
  (if q < 15490326143 then (if q < 14696799167 then (if q < 14694051857 then (if q < 14692876543 then 149 else 50321) else (if q < 14694150047 then 2203 else (if q < 14696742911 then 23 else 31))) else (if q < 14696840831 then (if q < 14696808487 then 223 else 229) else (if q < 15406070143 then 97 else (if q < 15489464371 then 19 else 17)))) else (if q < 15612297017 then (if q < 15612284543 then (if q < 15508307281 then 23 else 19) else (if q < 15612284927 then 17 else (if q < 15612296927 then 71 else 37))) else (if q < 15618276517 then (if q < 15616914601 then 19 else 23) else (if q < 15619132723 then 89 else (if q < 15786835717 then 19 else 40813)))))

private def factor130 (q : ℕ) : ℕ :=
  (if q < 16506472447 then (if q < 15912009661 then (if q < 15794719741 then (if q < 15791807197 then 17351 else 3539) else (if q < 15796409311 then 19 else (if q < 15911944063 then 593 else 151))) else (if q < 15919634431 then (if q < 15919480831 then 23 else 59) else (if q < 15920791423 then 33161 else (if q < 15921577543 then 53 else 47)))) else (if q < 16512907783 then (if q < 16506714253 then (if q < 16506714247 then 317 else 17) else (if q < 16508682247 then 61 else (if q < 16508813311 then 19 else 311))) else (if q < 16622094583 then (if q < 16512909823 then 1583 else 19) else (if q < 16624076341 then 11549 else (if q < 16624092193 then 1223 else 37)))))

private def factor131 (q : ℕ) : ℕ :=
  (if q < 17043505663 then (if q < 16642899967 then (if q < 16639852561 then (if q < 16638772231 then 19 else 1009) else (if q < 16642609153 then 76379 else (if q < 16642869247 then 17 else 29))) else (if q < 16642932223 then (if q < 16642930687 then 18671 else 337) else (if q < 16642998271 then 37 else (if q < 17043473143 then 227 else 193)))) else (if q < 17045602687 then (if q < 17045516833 then (if q < 17043554431 then 251 else 331) else (if q < 17045517343 then 41 else (if q < 17045521153 then 131 else 61))) else (if q < 17176722943 then (if q < 17176690693 then 17 else 263) else (if q < 17177640967 then 23 else (if q < 17177673727 then 67 else 73)))))

private def factor132 (q : ℕ) : ℕ :=
  (if q < 18625659391 then (if q < 18620035633 then (if q < 17179738111 then (if q < 17179737823 then 17 else 59) else (if q < 17179820023 then 61 else (if q < 18467873821 then 29 else 19))) else (if q < 18622397623 then (if q < 18622042363 then 71 else 61) else (if q < 18625562047 then 103787 else (if q < 18625562107 then 53 else 3847)))) else (if q < 18976604671 then (if q < 18625776031 then (if q < 18625745471 then 17 else 89) else (if q < 18961764487 then 29 else (if q < 18964283383 then 17 else 11489))) else (if q < 19072318471 then (if q < 18983120887 then 17 else 859) else (if q < 19072986487 then 17579 else (if q < 19076383231 then 2617 else 31)))))

private def factor133 (q : ℕ) : ℕ :=
  (if q < 19223169023 then (if q < 19076480831 then (if q < 19076431727 then (if q < 19076430847 then 43 else 17) else (if q < 19076480641 then 71 else (if q < 19076480827 then 53 else 17))) else (if q < 19077746431 then (if q < 19076481023 then 37 else 19) else (if q < 19087147423 then 179 else (if q < 19222495231 then 31 else 241)))) else (if q < 19226634521 then (if q < 19224315023 then (if q < 19223559427 then 11587 else 23669) else (if q < 19226538263 then 12511 else (if q < 19226542847 then 17 else 61))) else (if q < 19250220811 then (if q < 19226634527 then 127 else 19) else (if q < 19438242301 then 59 else (if q < 19439274367 then 1301 else 5209)))))

private def factor134 (q : ℕ) : ℕ :=
  (if q < 19592199607 then (if q < 19441647583 then (if q < 19441639423 then (if q < 19441610533 then 17 else 17) else (if q < 19441645567 then 241 else (if q < 19441647487 then 31 else 3911))) else (if q < 19442696191 then (if q < 19441647607 then 151 else 41) else (if q < 19591280641 then 23 else (if q < 19592069143 then 17 else 50459)))) else (if q < 20083305127 then (if q < 19593396223 then (if q < 19593368191 then 41 else 83) else (if q < 19593635077 then 17 else (if q < 19595633527 then 5399 else 19))) else (if q < 20267548261 then (if q < 20170877953 then 29 else 41) else (if q < 20269760383 then 2677 else (if q < 20271145151 then 1901 else 17)))))

private def factor135 (q : ℕ) : ℕ :=
  (if q < 20761897007 then (if q < 20666134501 then (if q < 20658755071 then (if q < 20653704997 then 89 else 311) else (if q < 20663066623 then 773 else (if q < 20664090751 then 23 else 79))) else (if q < 20734652383 then (if q < 20684168893 then 23 else 23) else (if q < 20734656127 then 38371 else (if q < 20734656511 then 109 else 8179)))) else (if q < 20816379901 then (if q < 20812584691 then (if q < 20761903103 then 29 else 13003) else (if q < 20816379391 then 523 else (if q < 20816379853 then 4133 else 47))) else (if q < 20823225727 then (if q < 20816395903 then 89 else 1429) else (if q < 20825099011 then 17 else (if q < 20825765887 then 47 else 53)))))

private def factor136 (q : ℕ) : ℕ :=
  (if q < 20925322787 then (if q < 20857866751 then (if q < 20828913661 then (if q < 20826812407 then 23 else 641) else (if q < 20857866487 then 61 else (if q < 20857866493 then 271 else 19))) else (if q < 20921551103 then (if q < 20921289007 then 239 else 89) else (if q < 20922798353 then 3011 else (if q < 20925120511 then 122839 else 101)))) else (if q < 21758999623 then (if q < 20925376501 then (if q < 20925356047 then 2591 else 23) else (if q < 20925382271 then 6329 else (if q < 21758756671 then 19 else 17))) else (if q < 23120494591 then (if q < 21930440407 then 135647 else 23) else (if q < 23572370431 then 53 else (if q < 23619519487 then 223 else 1367)))))

private def factor137 (q : ℕ) : ℕ :=
  (if q < 24730527487 then (if q < 23867854943 then (if q < 23754263551 then (if q < 23751849343 then 47 else 331) else (if q < 23755079503 then 37 else (if q < 23863545941 then 41 else 47819))) else (if q < 23867916091 then (if q < 23867907967 then 67273 else 23) else (if q < 23867916271 then 719 else (if q < 24727538047 then 601 else 313)))) else (if q < 24769356607 then (if q < 24736039681 then (if q < 24736035871 then 17 else 31) else (if q < 24736039927 then 37 else (if q < 24752815873 then 41 else 4217))) else (if q < 24828215287 then (if q < 24769362703 then 43 else 3001) else (if q < 24834375427 then 19 else (if q < 24834376183 then 257 else 647)))))

private def factor138 (q : ℕ) : ℕ :=
  (if q < 24953128063 then (if q < 24927756991 then (if q < 24922292221 then (if q < 24865311103 then 97 else 17) else (if q < 24922358281 then 147409 else (if q < 24922554367 then 5119 else 48781))) else (if q < 24930942961 then (if q < 24930811903 then 359 else 41) else (if q < 24944651023 then 523 else (if q < 24952931623 then 71 else 431)))) else (if q < 24964396921 then (if q < 24964349951 then (if q < 24964347391 then 827 else 17) else (if q < 24964395613 then 677 else (if q < 24964396031 then 97213 else 103))) else (if q < 24964497391 then (if q < 24964398847 then 53 else 111149) else (if q < 25430552401 then 83 else (if q < 25432137607 then 47 else 479)))))

private def factor139 (q : ℕ) : ℕ :=
  (if q < 25542696727 then (if q < 25435242367 then (if q < 25435209661 then (if q < 25435113973 then 19 else 1597) else (if q < 25435209727 then 491 else (if q < 25435234303 then 269 else 101))) else (if q < 25470616063 then (if q < 25435242463 then 29 else 59167) else (if q < 25472745343 then 59 else (if q < 25534874047 then 67 else 37)))) else (if q < 25563795007 then (if q < 25547374591 then (if q < 25547310751 then 22381 else 463) else (if q < 25563275263 then 23 else (if q < 25563794693 then 6091 else 17))) else (if q < 25564314631 then (if q < 25564299391 then 36307 else 89) else (if q < 25564315393 then 653 else (if q < 25568275253 then 29 else 229)))))

private def factor140 (q : ℕ) : ℕ :=
  (if q < 25670188927 then (if q < 25568477183 then (if q < 25568420287 then (if q < 25568344063 then 461 else 17) else (if q < 25568444287 then 41 else (if q < 25568477177 then 89899 else 839))) else (if q < 25635390463 then (if q < 25630891267 then 23 else 37) else (if q < 25666438801 then 19 else (if q < 25668633853 then 46141 else 1213)))) else (if q < 25677327061 then (if q < 25671135103 then (if q < 25670189023 then 461 else 17) else (if q < 25671139327 then 73613 else (if q < 25671172063 then 4909 else 5059))) else (if q < 25759843261 then (if q < 25759810501 then 101 else 41) else (if q < 25760891647 then 137 else (if q < 25762447873 then 1223 else 20399)))))

private def factor141 (q : ℕ) : ℕ :=
  (if q < 25769606783 then (if q < 25766621183 then (if q < 25765085183 then (if q < 25765019647 then 569 else 17) else (if q < 25765412887 then 39983 else (if q < 25765609213 then 277 else 41))) else (if q < 25769600231 then (if q < 25766633407 then 17 else 23) else (if q < 25769601007 then 19 else (if q < 25769601023 then 139 else 4241)))) else (if q < 25769754623 then (if q < 25769607167 then (if q < 25769607103 then 37 else 311) else (if q < 25769725951 then 3259 else (if q < 25769754613 then 449 else 10667))) else (if q < 26997966847 then (if q < 26817442303 then 17 else 65141) else (if q < 27001364743 then 83 else (if q < 27021594751 then 2687 else 109)))))

private def factor142 (q : ℕ) : ℕ :=
  (if q < 27900297343 then (if q < 27699130783 then (if q < 27682537471 then (if q < 27677468647 then 1217 else 17) else (if q < 27690795007 then 647 else (if q < 27695802367 then 23 else 61))) else (if q < 27699183583 then (if q < 27699183361 then 257 else 1987) else (if q < 27897064471 then 73 else (if q < 27897104383 then 53 else 31)))) else (if q < 27917287423 then (if q < 27917072383 then (if q < 27917066917 then 89 else 173) else (if q < 27917207551 then 647 else (if q < 27917234167 then 37 else 33479))) else (if q < 28326654571 then (if q < 28233680641 then 19 else 83) else (if q < 28424171527 then 23 else (if q < 28473024511 then 23201 else 37)))))

private def factor143 (q : ℕ) : ℕ :=
  (if q < 29237460991 then (if q < 29162468351 then (if q < 29010571327 then (if q < 28474939267 then 821 else 179) else (if q < 29012148223 then 557 else (if q < 29122654207 then 397 else 44621))) else (if q < 29162471231 then (if q < 29162471123 then 79 else 47) else (if q < 29163849023 then 3257 else (if q < 29163892447 then 151 else 10477)))) else (if q < 29278046983 then (if q < 29240589571 then (if q < 29240534563 then 25801 else 67) else (if q < 29240589823 then 179 else (if q < 29277822733 then 31 else 101))) else (if q < 29384557183 then (if q < 29280059383 then 29 else 19) else (if q < 29385734401 then 2131 else (if q < 29393598287 then 2861 else 61)))))

private def factor144 (q : ℕ) : ℕ :=
  (if q < 31575199231 then (if q < 31224569087 then (if q < 29393681663 then (if q < 29393644927 then 53 else 29) else (if q < 30985554811 then 19 else (if q < 31224568831 then 751 else 17))) else (if q < 31224738367 then (if q < 31224594431 then 19 else 47) else (if q < 31233567487 then 199 else (if q < 31574968441 then 19 else 107)))) else (if q < 31592657407 then (if q < 31583018911 then (if q < 31580236927 then 37 else 19) else (if q < 31583019007 then 241 else (if q < 31589439487 then 53 else 31))) else (if q < 31594381183 then (if q < 31592677063 then 113 else 19) else (if q < 31820613631 then 41 else (if q < 31823776657 then 29 else 47)))))

private def factor145 (q : ℕ) : ℕ :=
  (if q < 33017623543 then (if q < 31843064863 then (if q < 31824018871 then (if q < 31824010111 then 17 else 29) else (if q < 31824019453 then 103 else (if q < 31842913021 then 145121 else 1301))) else (if q < 33013464823 then (if q < 31843155103 then 23 else 3067) else (if q < 33017364487 then 17 else (if q < 33017366527 then 17 else 17)))) else (if q < 33272889343 then (if q < 33025754623 then (if q < 33025428991 then 58427 else 23) else (if q < 33025815583 then 139 else (if q < 33271514623 then 29 else 17))) else (if q < 33277589503 then (if q < 33277512727 then 59 else 150889) else (if q < 33277607863 then 68699 else (if q < 33279770647 then 26597 else 257)))))

private def factor146 (q : ℕ) : ℕ :=
  (if q < 34359670783 then (if q < 34087092607 then (if q < 33285861247 then (if q < 33285861241 then 179209 else 1249) else (if q < 34086946303 then 1259 else (if q < 34087092541 then 31 else 41))) else (if q < 34353184807 then (if q < 34091033671 then 182803 else 74887) else (if q < 34355281951 then 89519 else (if q < 34355412991 then 53 else 131)))) else (if q < 37251318751 then (if q < 36935747647 then (if q < 34359738367 then 33773 else 31) else (if q < 37240318207 then 53 else (if q < 37242319871 then 79 else 9013))) else (if q < 37251552031 then (if q < 37251490943 then 1021 else 23) else (if q < 37947827767 then 23 else (if q < 37951889407 then 19 else 31)))))

private def factor147 (q : ℕ) : ℕ :=
  (if q < 38152814591 then (if q < 38145976031 then (if q < 37966685047 then (if q < 37966241791 then 191 else 37) else (if q < 38145972967 then 67 else (if q < 38145975523 then 31 else 11057))) else (if q < 38152669817 then (if q < 38152177663 then 17 else 6547) else (if q < 38152814207 then 137 else (if q < 38152814527 then 19 else 2621)))) else (if q < 38155736383 then (if q < 38152951807 then (if q < 38152863743 then 643 else 43) else (if q < 38152953703 then 43 else (if q < 38152961663 then 53 else 67))) else (if q < 38448630041 then (if q < 38444859391 then 317 else 83) else (if q < 38448630047 then 23 else (if q < 38453076527 then 5503 else 19)))))

private def factor148 (q : ℕ) : ℕ :=
  (if q < 38885391367 then (if q < 38878511653 then (if q < 38453379071 then (if q < 38453305727 then 12049 else 31) else (if q < 38876175487 then 89 else (if q < 38878271671 then 31 else 293))) else (if q < 38883295207 then (if q < 38881230847 then 167 else 61) else (if q < 38884868023 then 29 else (if q < 38885132287 then 37 else 3499)))) else (if q < 39191268223 then (if q < 39184400383 then (if q < 39184399207 then 373 else 167) else (if q < 39187307527 then 433 else (if q < 39191267047 then 59 else 101))) else (if q < 39191464447 then (if q < 39191276983 then 17 else 24109) else (if q < 40016652187 then 71 else (if q < 40166610271 then 41 else 156631)))))

private def factor149 (q : ℕ) : ℕ :=
  (if q < 41523806201 then (if q < 41328181471 then (if q < 41307536383 then (if q < 40542290303 then 263 else 39847) else (if q < 41321088553 then 43 else (if q < 41326129183 then 10211 else 251))) else (if q < 41377321471 then (if q < 41331335167 then 12011 else 57947) else (if q < 41514696703 then 23 else (if q < 41522954743 then 19 else 31)))) else (if q < 41632780351 then (if q < 41627661301 then (if q < 41533832831 then 41 else 71) else (if q < 41632743421 then 1459 else (if q < 41632759807 then 59 else 17))) else (if q < 41632792573 then (if q < 41632792063 then 409 else 71) else (if q < 41657827327 then 29 else (if q < 41715732991 then 17 else 37)))))

private def factor150 (q : ℕ) : ℕ :=
  (if q < 43517635201 then (if q < 41850764413 then (if q < 41845596707 then (if q < 41843102207 then 47 else 311) else (if q < 41850753023 then 151 else (if q < 41850764407 then 59 else 17))) else (if q < 41869082623 then (if q < 41850765247 then 43 else 23) else (if q < 42487091263 then 53 else (if q < 43508728831 then 1277 else 131)))) else (if q < 47574111721 then (if q < 46240859143 then (if q < 43517931251 then 461 else 29) else (if q < 47132576041 then 467 else (if q < 47197182457 then 17 else 12497))) else (if q < 47735831551 then (if q < 47735709887 then 47 else 41) else (if q < 47735832191 then 23 else (if q < 49280618227 then 29 else 29)))))

private def factor151 (q : ℕ) : ℕ :=
  (if q < 49844583421 then (if q < 49668752383 then (if q < 49649389567 then (if q < 49461444607 then 53 else 3169) else (if q < 49656426493 then 71 else (if q < 49656430591 then 8647 else 2677))) else (if q < 49835457631 then (if q < 49687376383 then 167873 else 31) else (if q < 49844486143 then 10889 else (if q < 49844583223 then 263 else 19)))) else (if q < 49906256383 then (if q < 49889349247 then (if q < 49861885951 then 4003 else 67) else (if q < 49895439871 then 2297 else (if q < 49895440381 then 347 else 5641))) else (if q < 49927827461 then (if q < 49919725567 then 103 else 641) else (if q < 49928695807 then 23 else (if q < 49928699903 then 37 else 29)))))

private def factor152 (q : ℕ) : ℕ :=
  (if q < 50870484607 then (if q < 49928993791 then (if q < 49928793847 then (if q < 49928791271 then 23 else 1973) else (if q < 49928851711 then 210527 else (if q < 49928978431 then 41 else 83))) else (if q < 50864115187 then (if q < 50861301367 then 23 else 23) else (if q < 50870227951 then 23 else (if q < 50870418943 then 43 else 139)))) else (if q < 51069748063 then (if q < 50941167103 then (if q < 50870484991 then 41 else 23) else (if q < 50945490943 then 193 else (if q < 51069699391 then 29 else 547))) else (if q < 51094747063 then (if q < 51069845503 then 19 else 17) else (if q < 51096869311 then 41 else (if q < 51103397887 then 1723 else 83)))))

private def factor153 (q : ℕ) : ℕ :=
  (if q < 51136856767 then (if q < 51136552031 then (if q < 51127525387 then (if q < 51126485503 then 17 else 22787) else (if q < 51127590911 then 229 else (if q < 51136550501 then 577 else 97))) else (if q < 51136564223 then (if q < 51136564217 then 751 else 23) else (if q < 51136692223 then 19 else (if q < 51136853783 then 17 else 19)))) else (if q < 51337267711 then (if q < 51136954303 then (if q < 51136856831 then 719 else 151) else (if q < 51264840061 then 71 else (if q < 51270780163 then 139 else 1181))) else (if q < 51346665463 then (if q < 51346522663 then 95929 else 29) else (if q < 51346669567 then 19 else (if q < 51348495391 then 19 else 19)))))

private def factor154 (q : ℕ) : ℕ :=
  (if q < 51539200511 then (if q < 51530072081 then (if q < 51522782473 then (if q < 51519686527 then 43 else 151) else (if q < 51529056223 then 131 else (if q < 51529777223 then 223 else 241))) else (if q < 51533238271 then (if q < 51530168831 then 113 else 19) else (if q < 51533242363 then 23 else (if q < 51533242367 then 149 else 31)))) else (if q < 51539213567 then (if q < 51539202047 then (if q < 51539202031 then 41 else 211) else (if q < 51539213471 then 73061 else (if q < 51539213503 then 383 else 499))) else (if q < 51539509247 then (if q < 51539492863 then 119653 else 1487) else (if q < 51539607527 then 211 else (if q < 53995933183 then 1667 else 103)))))

private def factor155 (q : ℕ) : ℕ :=
  (if q < 55790802943 then (if q < 55365066751 then (if q < 54057025663 then (if q < 54056387071 then 29 else 7487) else (if q < 55354904533 then 17 else (if q < 55365058687 then 53 else 383))) else (if q < 55378338661 then (if q < 55365073927 then 83 else 191) else (if q < 55397940511 then 17 else (if q < 55398367231 then 17 else 1039)))) else (if q < 55834464991 then (if q < 55800910657 then (if q < 55800581383 then 37 else 28387) else (if q < 55827705847 then 29 else (if q < 55827759103 then 31 else 149))) else (if q < 56841775141 then (if q < 55834574821 then 29 else 67) else (if q < 56852185087 then 37 else (if q < 56911552483 then 151 else 29)))))

private def factor156 (q : ℕ) : ℕ :=
  (if q < 58327789567 then (if q < 58327301623 then (if q < 58324932607 then (if q < 58245308383 then 19 else 16451) else (if q < 58324942463 then 761 else (if q < 58327236607 then 13553 else 23))) else (if q < 58327698047 then (if q < 58327697983 then 9883 else 71) else (if q < 58327698431 then 113 else (if q < 58327784863 then 41 else 251)))) else (if q < 58561912831 then (if q < 58473986083 then (if q < 58470472447 then 101 else 43) else (if q < 58480789501 then 23 else (if q < 58481180671 then 6571 else 71))) else (if q < 58786971647 then (if q < 58776207431 then 199 else 563) else (if q < 58787233951 then 23 else (if q < 58787234047 then 163 else 17)))))

private def factor157 (q : ℕ) : ℕ :=
  (if q < 63636122503 then (if q < 62449476703 then (if q < 62449188071 then (if q < 62449170527 then 5281 else 209299) else (if q < 62449188481 then 68281 else (if q < 62449188863 then 31 else 2113))) else (if q < 63149936887 then (if q < 63147342871 then 2237 else 2647) else (if q < 63166037887 then 37 else (if q < 63185354101 then 263 else 37)))) else (if q < 63677661181 then (if q < 63641208577 then (if q < 63636384607 then 61 else 83) else (if q < 63648038647 then 10303 else (if q < 63648038911 then 31 else 50741))) else (if q < 63685826047 then (if q < 63679495981 then 3967 else 29) else (if q < 63686129623 then 83 else (if q < 63686311903 then 17 else 43)))))

private def factor158 (q : ℕ) : ℕ :=
  (if q < 66555183103 then (if q < 66492704833 then (if q < 66034732801 then (if q < 66026929663 then 45853 else 17) else (if q < 66035253247 then 31 else (if q < 66051630913 then 2203 else 19))) else (if q < 66545651761 then (if q < 66545270983 then 7283 else 2753) else (if q < 66554691583 then 23 else (if q < 66555088927 then 80909 else 17)))) else (if q < 66571730941 then (if q < 66559799287 then (if q < 66555215743 then 317 else 67) else (if q < 66571476991 then 17 else (if q < 66571722751 then 40343 else 47))) else (if q < 66571864063 then (if q < 66571862143 then 17 else 9043) else (if q < 66571993087 then 13451 else (if q < 68174185087 then 263 else 53)))))

private def factor159 (q : ℕ) : ℕ :=
  (if q < 71230811143 then (if q < 68710301761 then (if q < 68182471711 then (if q < 68182085623 then 17 else 17) else (if q < 68182605823 then 43 else (if q < 68706369631 then 17 else 139))) else (if q < 68710694911 then (if q < 68710563871 then 151 else 373) else (if q < 68719345663 then 17 else (if q < 68719476703 then 20897 else 17)))) else (if q < 74484639743 then (if q < 74453351683 then (if q < 73919844223 then 29 else 19) else (if q < 74457837823 then 19 else (if q < 74480636287 then 1019 else 29))) else (if q < 74503119407 then (if q < 74502637471 then 19 else 270833) else (if q < 75310780543 then 29 else (if q < 75857095021 then 29 else 347)))))

private def factor160 (q : ℕ) : ℕ :=
  (if q < 76305907423 then (if q < 76305627127 then (if q < 75933231103 then (if q < 75932483551 then 7741 else 9419) else (if q < 76291952063 then 59 else (if q < 76305341927 then 5351 else 83))) else (if q < 76305628991 then (if q < 76305628967 then 275399 else 571) else (if q < 76305727481 then 58417 else (if q < 76305778553 then 137 else 17)))) else (if q < 76892675071 then (if q < 76889718271 then (if q < 76310985727 then 29 else 62171) else (if q < 76889976703 then 349 else (if q < 76889980927 then 29 else 23))) else (if q < 76906758143 then (if q < 76892676031 then 211 else 19) else (if q < 77000883247 then 107 else (if q < 77752969207 then 23 else 17)))))

private def factor161 (q : ℕ) : ℕ :=
  (if q < 78373510141 then (if q < 77766590431 then (if q < 77762461687 then (if q < 77759797813 then 2087 else 43) else (if q < 77765997151 then 41 else (if q < 77766589951 then 317 else 5333))) else (if q < 77770264063 then (if q < 77769736063 then 7699 else 191) else (if q < 78365122567 then 268043 else (if q < 78373060663 then 1447 else 17)))) else (if q < 81070193047 then (if q < 78374764543 then (if q < 78374540311 then 171427 else 431) else (if q < 78383151103 then 41 else (if q < 80662265083 then 101 else 1549))) else (if q < 81089467471 then (if q < 81084580607 then 5879 else 67) else (if q < 82614859903 then 19 else (if q < 82615023871 then 41 else 37)))))

private def factor162 (q : ℕ) : ℕ :=
  (if q < 83047186687 then (if q < 82656363007 then (if q < 82635021571 then (if q < 82635020287 then 31 else 23) else (if q < 82635021823 then 41 else (if q < 82635022303 then 5279 else 3911))) else (if q < 82938626047 then (if q < 82938609661 then 53 else 23) else (if q < 82988490751 then 67 else (if q < 83032405943 then 59 else 293)))) else (if q < 83265486847 then (if q < 83067665663 then (if q < 83047588031 then 647 else 23) else (if q < 83250273241 then 1601 else (if q < 83250338767 then 181 else 17))) else (if q < 83265519607 then (if q < 83265519487 then 563 else 401) else (if q < 83292902911 then 6247 else (if q < 83303063551 then 1297 else 439)))))

private def factor163 (q : ℕ) : ℕ :=
  (if q < 83701505983 then (if q < 83468140543 then (if q < 83307249631 then (if q < 83305484287 then 20101 else 19) else (if q < 83315654647 then 47 else (if q < 83381329951 then 1747 else 31))) else (if q < 83701291151 then (if q < 83482788643 then 113 else 43) else (if q < 83701344367 then 29 else (if q < 83701370971 then 7727 else 4789)))) else (if q < 83701530623 then (if q < 83701528831 then (if q < 83701506047 then 17 else 53) else (if q < 83701530361 then 17 else (if q < 83701530463 then 17 else 17))) else (if q < 83738230783 then (if q < 83738177503 then 19 else 1097) else (if q < 84923354371 then 211 else (if q < 84928471267 then 36097 else 23)))))

private def factor164 (q : ℕ) : ℕ :=
  (if q < 95471468537 then (if q < 94692051841 then (if q < 87721183873 then (if q < 87035862503 then 37 else 56531) else (if q < 87721761661 then 101 else (if q < 94478077951 then 3793 else 1031))) else (if q < 95012106247 then (if q < 94974382303 then 71 else 38501) else (if q < 95017054207 then 26111 else (if q < 95019356413 then 41 else 2689)))) else (if q < 99077446751 then (if q < 95501338111 then (if q < 95471664367 then 181 else 23) else (if q < 98944158727 then 2347 else (if q < 98944159711 then 17 else 107))) else (if q < 99705508963 then (if q < 99337492543 then 17 else 1951) else (if q < 99722984323 then 17 else (if q < 99790880767 then 127 else 4549)))))

private def factor165 (q : ℕ) : ℕ :=
  (if q < 101722209607 then (if q < 99857399743 then (if q < 99855654923 then (if q < 99839700991 then 162143 else 101) else (if q < 99856416767 then 9413 else (if q < 99857399293 then 2837 else 2111))) else (if q < 99857582543 then (if q < 99857399791 then 809 else 37) else (if q < 99857583743 then 53 else (if q < 99857989247 then 41 else 617)))) else (if q < 101740969471 then (if q < 101722340647 then (if q < 101722307893 then 14639 else 991) else (if q < 101740838623 then 43 else (if q < 101740838911 then 593 else 37))) else (if q < 102139496191 then (if q < 101741232127 then 71 else 199) else (if q < 102189243007 then 127649 else (if q < 102189827743 then 24533 else 41)))))

private def factor166 (q : ℕ) : ℕ :=
  (if q < 102542050783 then (if q < 102273128413 then (if q < 102255180031 then (if q < 102234377953 then 61 else 59) else (if q < 102255181823 then 179 else (if q < 102272604163 then 133103 else 17))) else (if q < 102273778687 then (if q < 102273707567 then 251 else 31) else (if q < 102523565071 then 41 else (if q < 102541534351 then 19 else 293)))) else (if q < 102697576063 then (if q < 102680755711 then (if q < 102542148607 then 168409 else 149867) else (if q < 102684949501 then 3259 else (if q < 102693208063 then 81049 else 43))) else (if q < 103060045877 then (if q < 102710116351 then 181 else 43) else (if q < 103060078591 then 197 else (if q < 103060337647 then 179 else 37)))))

private def factor167 (q : ℕ) : ℕ :=
  (if q < 108086379007 then (if q < 103078903783 then (if q < 103078400927 then (if q < 103062437887 then 29 else 797) else (if q < 103078404031 then 101 else (if q < 103078426943 then 1531 else 17))) else (if q < 103079011327 then (if q < 103078920143 then 1567 else 61) else (if q < 103079215103 then 109 else (if q < 108043613983 then 53 else 2129)))) else (if q < 110796733447 then (if q < 108114038023 then (if q < 108113838463 then 9227 else 4157) else (if q < 108114048001 then 607 else (if q < 110709874591 then 1093 else 105019))) else (if q < 111588257887 then (if q < 110796734437 then 3181 else 193373) else (if q < 111601159441 then 167 else (if q < 111601721533 then 16061 else 17)))))

private def factor168 (q : ℕ) : ℕ :=
  (if q < 116048293741 then (if q < 113725387807 then (if q < 113278729231 then (if q < 112852688383 then 179 else 37) else (if q < 113695564951 then 27241 else (if q < 113696686111 then 111211 else 166643))) else (if q < 116042285311 then (if q < 113823972343 then 31 else 109) else (if q < 116042333443 then 17 else (if q < 116047815907 then 149 else 21481)))) else (if q < 116655569791 then (if q < 116619961321 then (if q < 116502305791 then 149 else 521) else (if q < 116654342143 then 227 else (if q < 116655396863 then 113 else 68683))) else (if q < 116962361311 then (if q < 116961468991 then 1601 else 19) else (if q < 117123042247 then 23 else (if q < 117542937607 then 41 else 103)))))

private def factor169 (q : ℕ) : ℕ :=
  (if q < 124949916577 then (if q < 124898376137 then (if q < 124875508151 then (if q < 117574579711 then 29 else 149) else (if q < 124898375053 then 107641 else (if q < 124898375423 then 19 else 223))) else (if q < 124898377711 then (if q < 124898376143 then 41 else 61) else (if q < 124898377727 then 127 else (if q < 124898953471 then 23 else 17)))) else (if q < 127295226367 then (if q < 126331231021 then (if q < 126294712351 then 29 else 5347) else (if q < 126377525101 then 19 else (if q < 127295226301 then 41 else 601))) else (if q < 127329381943 then (if q < 127296040447 then 163 else 107) else (if q < 127352458021 then 277 else (if q < 127371763711 then 157 else 137)))))

private def factor170 (q : ℕ) : ℕ :=
  (if q < 133143437311 then (if q < 133009768447 then (if q < 127372620541 then (if q < 127372380823 then 101 else 19) else (if q < 132069466093 then 29 else (if q < 132992991223 then 59 else 19))) else (if q < 133093134463 then (if q < 133091176597 then 43 else 17) else (if q < 133109129281 then 1439 else (if q < 133110431743 then 23 else 19)))) else (if q < 136348370167 then (if q < 133143986113 then (if q < 133143461887 then 59 else 23) else (if q < 136340238367 then 83 else (if q < 136340240383 then 210437 else 34883))) else (if q < 136364168977 then (if q < 136348435423 then 67 else 29) else (if q < 136364171263 then 569 else (if q < 136364951551 then 17 else 23)))))

private def factor171 (q : ℕ) : ℕ :=
  (if q < 150670395703 then (if q < 137437904893 then (if q < 137421651967 then (if q < 137421127807 then 19 else 619) else (if q < 137421914143 then 28627 else (if q < 137437642753 then 7817 else 89))) else (if q < 148938983131 then (if q < 137438953471 then 31 else 223) else (if q < 148961272567 then 19 else (if q < 148969278463 then 42403 else 151)))) else (if q < 152583891871 then (if q < 151826874631 then (if q < 151807557631 then 339127 else 37) else (if q < 151866343423 then 313 else (if q < 152578555903 then 17 else 257))) else (if q < 152583904127 then (if q < 152583904063 then 109 else 37) else (if q < 152611257983 then 977 else (if q < 152611557107 then 89983 else 17167)))))

private def factor172 (q : ℕ) : ℕ :=
  (if q < 153813516287 then (if q < 153785352191 then (if q < 153779961823 then (if q < 153760079041 then 17 else 19) else (if q < 153782027263 then 757 else (if q < 153784961023 then 4861 else 19))) else (if q < 153812306111 then (if q < 153794520167 then 29 else 157) else (if q < 153813174013 then 229 else (if q < 153813222911 then 73 else 139)))) else (if q < 155541565471 then (if q < 155533179391 then (if q < 155533082623 then 138079 else 19) else (if q < 155540382847 then 37 else (if q < 155541124273 then 37 else 193))) else (if q < 156730170391 then (if q < 155541569023 then 89 else 823) else (if q < 156737596831 then 16139 else (if q < 156749230111 then 331691 else 47387)))))

private def factor173 (q : ℕ) : ℕ :=
  (if q < 165270044287 then (if q < 156766306303 then (if q < 156765857791 then (if q < 156765068077 then 2273 else 3571) else (if q < 156765997951 then 127 else (if q < 156766007263 then 359 else 17))) else (if q < 162160179583 then (if q < 160607853073 then 23 else 17) else (if q < 165230015233 then 139 else (if q < 165230144503 then 47 else 131)))) else (if q < 165877249051 then (if q < 165325340671 then (if q < 165312725887 then 17 else 31) else (if q < 165329076013 then 479 else (if q < 165329076223 then 84731 else 83))) else (if q < 166531035133 then (if q < 166095224831 then 19 else 17) else (if q < 166531038847 then 20809 else (if q < 166531039231 then 4723 else 13417)))))

private def factor174 (q : ℕ) : ℕ :=
  (if q < 167372408831 then (if q < 166625843743 then (if q < 166585805311 then (if q < 166531168183 then 29 else 168937) else (if q < 166594062343 then 149 else (if q < 166614499327 then 103 else 29))) else (if q < 166862931901 then (if q < 166631309311 then 328127 else 71413) else (if q < 166862931967 then 149 else (if q < 167372408767 then 991 else 113)))) else (if q < 167402741951 then (if q < 167402582287 then (if q < 167401744151 then 19 else 541) else (if q < 167402731973 then 43 else (if q < 167402741927 then 23 else 9851))) else (if q < 167403057631 then (if q < 167403012031 then 19 else 127) else (if q < 167403060991 then 37 else (if q < 174071725007 then 109 else 569)))))

private def factor175 (q : ℕ) : ℕ :=
  (if q < 197998356097 then (if q < 190942839551 then (if q < 184963956607 then (if q < 175443523327 then 19 else 89) else (if q < 188464372933 then 103 else (if q < 189203691967 then 23 else 67))) else (if q < 197073958657 then (if q < 190942937083 then 79 else 251) else (if q < 197845668847 then 353 else (if q < 197888319487 then 29 else 31)))) else (if q < 198918201343 then (if q < 198672662527 then (if q < 198625722103 then 45191 else 23) else (if q < 198674972863 then 23 else (if q < 198674984323 then 1381 else 151))) else (if q < 199430242303 then (if q < 199335540223 then 109 else 6221) else (if q < 199445974591 then 29 else (if q < 199446114817 then 167 else 17)))))

private def factor176 (q : ℕ) : ℕ :=
  (if q < 199714783231 then (if q < 199678558363 then (if q < 199447543807 then (if q < 199446973183 then 419 else 52057) else (if q < 199557398527 then 227 else (if q < 199581761527 then 101 else 113))) else (if q < 199679344651 then (if q < 199678902271 then 1409 else 19) else (if q < 199712832511 then 17 else (if q < 199713501187 then 43 else 17)))) else (if q < 203445205471 then (if q < 199715168251 then (if q < 199715164927 then 157 else 53) else (if q < 199715978491 then 274403 else (if q < 203444681287 then 19 else 2027))) else (if q < 203481938431 then (if q < 203480911807 then 47 else 1051) else (if q < 203481939943 then 35771 else (if q < 203481939967 then 17 else 37)))))

private def factor177 (q : ℕ) : ℕ :=
  (if q < 204547817471 then (if q < 204510357551 then (if q < 204277774783 then (if q < 203482462207 then 863 else 223) else (if q < 204278980207 then 457 else (if q < 204510347263 then 47 else 1609))) else (if q < 204514525183 then (if q < 204510363647 then 19 else 17) else (if q < 204547427327 then 743 else (if q < 204547817423 then 29 else 179)))) else (if q < 205084688383 then (if q < 205059458047 then (if q < 205059360223 then 7559 else 277) else (if q < 205084101631 then 3191 else (if q < 205084284991 then 56957 else 73))) else (if q < 205369080703 then (if q < 205349070847 then 17 else 29) else (if q < 205369376767 then 17 else (if q < 205386678271 then 73351 else 23)))))

private def factor178 (q : ℕ) : ℕ :=
  (if q < 206156808127 then (if q < 206124873727 then (if q < 206120681471 then (if q < 206090540191 then 37 else 28933) else (if q < 206124482623 then 31 else (if q < 206124744703 then 131 else 31))) else (if q < 206132969407 then (if q < 206132969401 then 167 else 401161) else (if q < 206156801023 then 19 else (if q < 206156801791 then 8329 else 19)))) else (if q < 206158036991 then (if q < 206156854271 then (if q < 206156808191 then 31 else 1151) else (if q < 206158022647 then 103 else (if q < 206158024703 then 23 else 53))) else (if q < 206158430207 then (if q < 206158168063 then 113 else 29) else (if q < 216228072721 then 23 else (if q < 221419716421 then 53 else 113)))))

private def factor179 (q : ℕ) : ℕ :=
  (if q < 223337660311 then (if q < 223203655903 then (if q < 221460295711 then (if q < 221460168703 then 31 else 109) else (if q < 221591762047 then 61 else (if q < 223203642631 then 29 else 47))) else (if q < 223309332583 then (if q < 223204081663 then 19 else 331) else (if q < 223336535341 then 607 else (if q < 223336578943 then 167 else 23)))) else (if q < 232096586023 then (if q < 227799692143 then (if q < 223338299287 then 23 else 37) else (if q < 232096143121 then 23 else (if q < 232096288183 then 37 else 97))) else (if q < 232701484177 then (if q < 232414457887 then 197 else 31) else (if q < 233239922647 then 127 else (if q < 233299768991 then 211 else 17)))))

private def factor180 (q : ℕ) : ℕ :=
  (if q < 247905051727 then (if q < 234247647103 then (if q < 233924722687 then (if q < 233923672063 then 557 else 10889) else (if q < 234215406583 then 9349 else (if q < 234244089601 then 10937 else 83))) else (if q < 235148935807 then (if q < 235147886591 then 17 else 17) else (if q < 247845218303 then 61 else (if q < 247854834463 then 53881 else 97)))) else (if q < 254590582783 then (if q < 249796682111 then (if q < 249751016303 then 66413 else 67) else (if q < 249796728847 then 193 else (if q < 252664151917 then 163 else 71))) else (if q < 254658763903 then (if q < 254591105023 then 19 else 71129) else (if q < 254745241087 then 19 else (if q < 254745245407 then 5861 else 353)))))

private def factor181 (q : ℕ) : ℕ :=
  (if q < 266238132421 then (if q < 266019405823 then (if q < 264138932191 then (if q < 264138915967 then 277 else 219647) else (if q < 264206034943 then 4919 else (if q < 264206520607 then 619 else 151))) else (if q < 266187014143 then (if q < 266171985943 then 10859 else 23) else (if q < 266218765303 then 23 else (if q < 266220355711 then 47 else 19)))) else (if q < 266286889951 then (if q < 266283270151 then (if q < 266281746463 then 17 else 41) else (if q < 266285907967 then 107 else (if q < 266286415873 then 449 else 31))) else (if q < 272680484863 then (if q < 266286923767 then 17 else 73) else (if q < 272728269343 then 31 else (if q < 274825478527 then 23 else 23)))))

private def factor182 (q : ℕ) : ℕ :=
  (if q < 298012416511 then (if q < 284922518393 then (if q < 274844352511 then (if q < 274841993473 then 677 else 4507) else (if q < 274875736063 then 23 else (if q < 274877120383 then 79 else 1511))) else (if q < 298008992263 then (if q < 297913793503 then 59 else 3631) else (if q < 298008993727 then 29 else (if q < 298008993791 then 1759 else 26177)))) else (if q < 305222508511 then (if q < 303582622141 then (if q < 301340664577 then 47 else 109) else (if q < 303731490823 then 31 else (if q < 305023406143 then 751 else 439))) else (if q < 305223696383 then (if q < 305222515967 then 39089 else 349) else (if q < 307559923711 then 3623 else (if q < 307570700287 then 97 else 2207)))))

private def factor183 (q : ℕ) : ℕ :=
  (if q < 311049846781 then (if q < 307626427483 then (if q < 307624685567 then (if q < 307570704383 then 31 else 23) else (if q < 307626152447 then 23 else (if q < 307626348031 then 89 else 43))) else (if q < 307626445823 then (if q < 307626427487 then 661 else 107) else (if q < 311028258823 then 3967 else (if q < 311049845767 then 233 else 17)))) else (if q < 313475193631 then (if q < 311066361343 then (if q < 311063988607 then 43 else 227) else (if q < 311083139071 then 31 else (if q < 313458995383 then 47 else 2687))) else (if q < 313494040567 then (if q < 313475193727 then 32423 else 23) else (if q < 313494339583 then 1373 else (if q < 313498441537 then 113 else 79)))))

private def factor184 (q : ℕ) : ℕ :=
  (if q < 330658152031 then (if q < 322731504961 then (if q < 313531715437 then (if q < 313531715071 then 12457 else 17) else (if q < 313532014591 then 7949 else (if q < 322648679413 then 29 else 163))) else (if q < 324316166143 then (if q < 322734047263 then 41 else 487) else (if q < 324338322431 then 30671 else (if q < 324342114071 then 41 else 31)))) else (if q < 332190449663 then (if q < 331754438647 then (if q < 331754438143 then 31 else 307) else (if q < 331953963007 then 479 else (if q < 332188746751 then 1283 else 12197))) else (if q < 333062077687 then (if q < 333061947391 then 19 else 3469) else (if q < 333062077951 then 1613 else (if q < 333062078431 then 218711 else 601)))))

private def factor185 (q : ℕ) : ℕ :=
  (if q < 334806024031 then (if q < 334805164601 then (if q < 333226259713 then (if q < 333221937151 then 31 else 449) else (if q < 334744719377 then 17 else (if q < 334744817663 then 659 else 29))) else (if q < 334805377471 then (if q < 334805164607 then 23 else 19) else (if q < 334805463947 then 63533 else (if q < 334805696767 then 313 else 17)))) else (if q < 350887046647 then (if q < 350820369763 then (if q < 334806115327 then 829 else 103) else (if q < 350884737011 then 17 else (if q < 350884737023 then 223 else 3371))) else (if q < 381885679103 then (if q < 380127674263 then 74317 else 10151) else (if q < 381886652383 then 89 else (if q < 394243930021 then 149 else 17)))))

private def factor186 (q : ℕ) : ℕ :=
  (if q < 399114796543 then (if q < 397251411967 then (if q < 396143911291 then (if q < 396045053983 then 23 else 41) else (if q < 396307023883 then 23 else (if q < 396309780403 then 51827 else 43))) else (if q < 397672080913 then (if q < 397350006847 then 229 else 12823) else (if q < 398756667391 then 6863 else (if q < 398861533183 then 5653 else 71)))) else (if q < 399425667061 then (if q < 399309799423 then (if q < 399163523071 then 23 else 15161) else (if q < 399358803967 then 127 else (if q < 399425664991 then 17 else 37))) else (if q < 399429599167 then (if q < 399429558271 then 32363 else 1667) else (if q < 399430336511 then 239 else (if q < 406889362591 then 79 else 83)))))

private def factor187 (q : ℕ) : ℕ :=
  (if q < 409029046303 then (if q < 408557984767 then (if q < 406963355647 then (if q < 406963354591 then 281 else 853) else (if q < 406964924383 then 47 else (if q < 406964928511 then 17 else 65581))) else (if q < 408757993471 then (if q < 408558763903 then 15797 else 19) else (if q < 409012404223 then 139 else (if q < 409020720127 then 127703 else 29)))) else (if q < 410094260287 then (if q < 409095114751 then (if q < 409095110653 then 293 else 89) else (if q < 409095634847 then 19 else (if q < 409095634943 then 373 else 103))) else (if q < 410119307263 then (if q < 410118720511 then 71 else 67) else (if q < 410166247423 then 31 else (if q < 410698129453 then 17 else 23)))))

private def factor188 (q : ℕ) : ℕ :=
  (if q < 412313616383 then (if q < 412229304961 then (if q < 410738753527 then (if q < 410737970113 then 236507 else 53) else (if q < 410770112413 then 19 else (if q < 412157492191 then 17 else 19))) else (if q < 412232974333 then (if q < 412232188063 then 109 else 17) else (if q < 412246344193 then 751 else (if q < 412313603711 then 191 else 5011)))) else (if q < 412316073853 then (if q < 412315940863 then (if q < 412315680703 then 97 else 109) else (if q < 412316049407 then 557 else (if q < 412316073823 then 37 else 239))) else (if q < 442920599551 then (if q < 412316860223 then 4903 else 1627) else (if q < 443027554303 then 109 else (if q < 443183523841 then 839 else 1307)))))

private def factor189 (q : ℕ) : ℕ :=
  (if q < 464191263631 then (if q < 446673190903 then (if q < 446407311871 then (if q < 446326410247 then 829 else 31) else (if q < 446673158143 then 37 else (if q < 446673190783 then 31 else 311197))) else (if q < 446676598783 then (if q < 446675746303 then 461 else 239) else (if q < 453114916927 then 367 else (if q < 464169336067 then 134503 else 37)))) else (if q < 467848106083 then (if q < 466009223167 then (if q < 464194371583 then 2377 else 149) else (if q < 466479845287 then 347 else (if q < 466621584383 then 1987 else 19))) else (if q < 470171750431 then (if q < 467849445247 then 1103 else 19) else (if q < 470295175171 then 449 else (if q < 470295771103 then 43 else 17551)))))

private def factor190 (q : ℕ) : ℕ :=
  (if q < 528110400721 then (if q < 509177280823 then (if q < 499593364223 then (if q < 495690436607 then 29 else 1087) else (if q < 505324924063 then 29 else (if q < 505510100737 then 47 else 53))) else (if q < 509184309223 then (if q < 509180905213 then 31883 else 133649) else (if q < 509410801663 then 491 else (if q < 509490481663 then 12437 else 523)))) else (if q < 532366229503 then (if q < 528413049343 then (if q < 528277864447 then 41 else 97) else (if q < 531874542097 then 1051 else (if q < 531967906303 then 211 else 29))) else (if q < 532437499903 then (if q < 532436517127 then 17 else 461) else (if q < 532437530623 then 3697 else (if q < 532437537823 then 55381 else 9439)))))

private def factor191 (q : ℕ) : ℕ :=
  (if q < 545456538751 then (if q < 532573749247 then (if q < 532566032407 then (if q < 532563365953 then 17 else 11003) else (if q < 532568735767 then 17 else (if q < 532572798973 then 67 else 199931))) else (if q < 545360953471 then (if q < 532573847551 then 29 else 7019) else (if q < 545390100733 then 109537 else (if q < 545393481727 then 542071 else 37)))) else (if q < 549684363793 then (if q < 549650826007 then (if q < 545459806207 then 4093 else 19) else (if q < 549650956927 then 43 else (if q < 549655150591 then 17 else 18719))) else (if q < 549684511231 then (if q < 549684510853 then 1109 else 1451) else (if q < 549751488511 then 19 else (if q < 549751611391 then 19 else 18583)))))

private def factor192 (q : ℕ) : ℕ :=
  (if q < 610442589881 then (if q < 607307498527 then (if q < 595996060801 then (if q < 591009087727 then 17 else 43) else (if q < 596023793983 then 43 else (if q < 596024955263 then 101 else 411031))) else (if q < 610335608383 then (if q < 610332491491 then 23 else 37) else (if q < 610335616003 then 19 else (if q < 610335616511 then 17 else 37)))) else (if q < 615141408767 then (if q < 610491782143 then (if q < 610447392767 then 1277 else 313) else (if q < 615141390427 then 103 else (if q < 615141390431 then 41 else 139))) else (if q < 615249206111 then (if q < 615249206107 then 17 else 17) else (if q < 615252891647 then 53 else (if q < 622132329463 then 37 else 29)))))

private def factor193 (q : ℕ) : ℕ :=
  (if q < 664380703747 then (if q < 627060272767 then (if q < 622162116607 then (if q < 622132723711 then 157 else 23) else (if q < 626920681567 then 23 else (if q < 627059834887 then 17 else 66499))) else (if q < 660920582143 then (if q < 627063431167 then 107 else 18041) else (if q < 664259247551 then 19 else (if q < 664379632121 then 19 else 19)))) else (if q < 666124673023 then (if q < 666123410683 then (if q < 664380899327 then 38371 else 43) else (if q < 666124155391 then 23 else (if q < 666124668991 then 67 else 167))) else (if q < 666426145687 then (if q < 666124681213 then 19 else 14699) else (if q < 666426463501 then 37 else (if q < 666457997053 then 53 else 19)))))

private def factor194 (q : ℕ) : ℕ :=
  (if q < 760154851327 then (if q < 669612048383 then (if q < 669489635327 then (if q < 669489615371 then 19 else 179) else (if q < 669606956651 then 541 else (if q < 669606976607 then 165211 else 19))) else (if q < 669612244991 then (if q < 669612230527 then 23 else 2411) else (if q < 696286900031 then 37 else (if q < 701769474023 then 17 else 400651)))) else (if q < 797783898367 then (if q < 795598496023 then (if q < 788491347067 then 467 else 2203) else (if q < 797511778303 then 6997 else (if q < 797644095487 then 9109 else 17))) else (if q < 798320741263 then (if q < 798229594111 then 4093 else 61) else (if q < 798320955391 then 22303 else (if q < 798327037951 then 19 else 61)))))

private def factor195 (q : ℕ) : ℕ :=
  (if q < 813926703103 then (if q < 798860659711 then (if q < 798851330047 then (if q < 798710891371 then 121259 else 331) else (if q < 798859132927 then 63599 else (if q < 798859198303 then 811 else 29))) else (if q < 798860701663 then (if q < 798860669951 then 43 else 47591) else (if q < 813778725247 then 29 else (if q < 813923647231 then 193 else 751)))) else (if q < 818041454591 then (if q < 818023768063 then (if q < 813927759871 then 17 else 561083) else (if q < 818040406207 then 319279 else (if q < 818041430207 then 127 else 227))) else (if q < 818184832511 then (if q < 818184808127 then 77153 else 61) else (if q < 818189660543 then 491 else (if q < 818190221311 then 28027 else 149)))))

private def factor196 (q : ℕ) : ℕ :=
  (if q < 821540249311 then (if q < 820337188861 then (if q < 820237440991 then (if q < 820188545023 then 853 else 1483) else (if q < 820332274051 then 75289 else (if q < 820337139967 then 31 else 173))) else (if q < 821396283391 then (if q < 821376180607 then 19 else 1511) else (if q < 821476458493 then 211 else (if q < 821479596031 then 97 else 67)))) else (if q < 824463327553 then (if q < 821932556287 then (if q < 821546713087 then 7879 else 29) else (if q < 824364257407 then 967 else (if q < 824458609927 then 757 else 1777))) else (if q < 824481153311 then (if q < 824476239011 then 71 else 173) else (if q < 824482701311 then 281 else (if q < 824499494911 then 97 else 292661)))))

private def factor197 (q : ℕ) : ℕ :=
  (if q < 892652847103 then (if q < 824632147711 then (if q < 824627208191 then (if q < 824627207423 then 269 else 1907) else (if q < 824627232511 then 37 else (if q < 824631885823 then 53 else 89))) else (if q < 864902193151 then (if q < 824633720447 then 233 else 179) else (if q < 864912290887 then 101 else (if q < 886373875501 then 821 else 23)))) else (if q < 928338673663 then (if q < 893244145663 then (if q < 892813772287 then 379 else 29) else (if q < 893350641247 then 3463 else (if q < 893353197151 then 173 else 47))) else (if q < 935692632031 then (if q < 933243174911 then 350869 else 191) else (if q < 940589752331 then 47 else (if q < 940591542271 then 107 else 71)))))

private def factor198 (q : ℕ) : ℕ :=
  (if q < 1065145597951 then (if q < 1018978073983 then (if q < 1010357698813 then (if q < 999562052623 then 4723 else 29) else (if q < 1010656606207 then 1291 else (if q < 1010862059551 then 37 else 262819))) else (if q < 1064724335743 then (if q < 1056555663871 then 23 else 23) else (if q < 1064875065343 then 17 else (if q < 1065003567127 then 163 else 157)))) else (if q < 1090919547391 then (if q < 1065147559933 then (if q < 1065147559807 then 19 else 33629) else (if q < 1065147695071 then 5563 else (if q < 1090913369983 then 269 else 19))) else (if q < 1099301913847 then (if q < 1099301619253 then 353 else 577007) else (if q < 1099301914111 then 211 else (if q < 1099369021951 then 19427 else 29)))))

private def factor199 (q : ℕ) : ℕ :=
  (if q < 1230239694847 then (if q < 1192108085647 then (if q < 1182737020601 then (if q < 1099375247623 then 1423 else 61) else (if q < 1191253626943 then 43 else (if q < 1191325405183 then 31 else 43))) else (if q < 1220885179763 then (if q < 1214931697663 then 31 else 359) else (if q < 1220892456863 then 139 else (if q < 1230237275023 then 79 else 92791)))) else (if q < 1244265439231 then (if q < 1244199387007 then (if q < 1230508130303 then 29 else 47) else (if q < 1244264658943 then 31 else (if q < 1244265434623 then 2081 else 1789))) else (if q < 1253843154943 then (if q < 1244265446911 then 109 else 47) else (if q < 1253900774527 then 19 else (if q < 1253900774911 then 443 else 53)))))

private def factor200 (q : ℕ) : ℕ :=
  (if q < 1322636004343 then (if q < 1254130449841 then (if q < 1254120545791 then (if q < 1254120545527 then 983 else 491) else (if q < 1254126861751 then 383 else (if q < 1254130417663 then 491 else 59))) else (if q < 1297271552503 then (if q < 1290872082463 then 67 else 727) else (if q < 1297368456287 then 83 else (if q < 1322501808127 then 2749 else 3187)))) else (if q < 1332005420287 then (if q < 1328518495103 then (if q < 1327815852031 then 149 else 73) else (if q < 1328759264243 then 61 else (if q < 1328761408003 then 103 else 269))) else (if q < 1332912665857 then (if q < 1332849016831 then 167 else 17) else (if q < 1333016920063 then 19 else (if q < 1339213953211 then 47 else 67567)))))

private def factor201 (q : ℕ) : ℕ :=
  (if q < 1589005647871 then (if q < 1403538948047 then (if q < 1339224096127 then (if q < 1339224095743 then 17 else 283) else (if q < 1339224096767 then 379 else (if q < 1339224489983 then 10867 else 29))) else (if q < 1515608788943 then (if q < 1515608788937 then 17 else 37) else (if q < 1576975720087 then 41 else (if q < 1585239148027 then 75013 else 353)))) else (if q < 1596654092287 then (if q < 1595026669303 then (if q < 1589399880703 then 17 else 197) else (if q < 1595288190967 then 223 else (if q < 1596459171841 then 23 else 19))) else (if q < 1597428794531 then (if q < 1597425682141 then 406267 else 6983) else (if q < 1597702659967 then 24151 else (if q < 1597718233087 then 14369 else 37447)))))

private def factor202 (q : ℕ) : ℕ :=
  (if q < 1627853418493 then (if q < 1597721403391 then (if q < 1597721339891 then (if q < 1597718396671 then 83 else 83) else (if q < 1597721346041 then 31 else (if q < 1597721346047 then 56453 else 17))) else (if q < 1627557450487 then (if q < 1627557450367 then 73 else 17) else (if q < 1627561644031 then 77237 else (if q < 1627846906351 then 15823 else 521)))) else (if q < 1636382539391 then (if q < 1635040362463 then (if q < 1627856512123 then 67 else 17) else (if q < 1636369665023 then 157877 else (if q < 1636379418623 then 17 else 1783))) else (if q < 1640664962191 then (if q < 1640664549631 then 1571 else 2143) else (if q < 1640672812543 then 47 else (if q < 1642942398463 then 101749 else 704303)))))

private def factor203 (q : ℕ) : ℕ :=
  (if q < 1649262723007 then (if q < 1648952870783 then (if q < 1648929800173 then (if q < 1648917219847 then 199 else 41) else (if q < 1648929800191 then 131 else (if q < 1648952478023 then 137 else 23))) else (if q < 1648962306623 then (if q < 1648962208337 then 43 else 17) else (if q < 1648965402367 then 587677 else (if q < 1649254406143 then 23 else 41)))) else (if q < 1771681878013 then (if q < 1649267441663 then (if q < 1649264197631 then 1657 else 32839) else (if q < 1729824608383 then 577 else (if q < 1771679018737 then 29 else 47))) else (if q < 1771682398207 then (if q < 1771682397943 then 31 else 19) else (if q < 1772110200823 then 1399 else (if q < 1772747751007 then 17 else 17)))))

private def factor204 (q : ℕ) : ℕ :=
  (if q < 1871042603251 then (if q < 1785632620543 then (if q < 1785618551071 then (if q < 1785412126207 then 19 else 73) else (if q < 1785629247487 then 23 else (if q < 1785632129023 then 233 else 499507))) else (if q < 1856765054527 then (if q < 1805643014143 then 151 else 184351) else (if q < 1856770304887 then 181 else (if q < 1866486349823 then 41 else 167)))) else (if q < 1880838637823 then (if q < 1871397780991 then (if q < 1871385264127 then 17 else 11083) else (if q < 1880687001727 then 201673 else (if q < 1880838637813 then 97 else 31))) else (if q < 1881180700687 then (if q < 1881179504663 then 109 else 41) else (if q < 1998008130427 then 97 else (if q < 1998370232051 then 997 else 193)))))

private def factor205 (q : ℕ) : ℕ :=
  (if q < 2130295119871 then (if q < 2129766907903 then (if q < 2037270111103 then (if q < 2036723620831 then 467 else 2693) else (if q < 2129460729457 then 49531 else (if q < 2129490151423 then 139 else 79))) else (if q < 2130278875201 then (if q < 2129901127933 then 523 else 151) else (if q < 2130295119487 then 389 else (if q < 2130295119583 then 113 else 150979)))) else (if q < 2198603304031 then (if q < 2130295390207 then (if q < 2130295128061 then 271 else 23) else (if q < 2181443846143 then 79 else (if q < 2181826155007 then 2393 else 179))) else (if q < 2198603827687 then (if q < 2198603795461 then 443867 else 107) else (if q < 2198603827711 then 23 else (if q < 2198616277783 then 4591 else 41)))))

private def factor206 (q : ℕ) : ℕ :=
  (if q < 2441770359527 then (if q < 2383310347903 then (if q < 2199006478303 then (if q < 2199005886463 then 31 else 17) else (if q < 2199023255551 then 26627 else (if q < 2279380147151 then 13367 else 29))) else (if q < 2441329965967 then (if q < 2384071949821 then 911 else 479) else (if q < 2441342466041 then 23 else (if q < 2441342466047 then 19 else 1163)))) else (if q < 2460565602301 then (if q < 2441789571071 then (if q < 2441784913727 then 47 else 54401) else (if q < 2460479258623 then 163 else (if q < 2460565561711 then 47981 else 109))) else (if q < 2460996824431 then (if q < 2460565635071 then 1571 else 12347) else (if q < 2460996897781 then 41 else (if q < 2460996897791 then 47 else 131)))))

private def factor207 (q : ℕ) : ℕ :=
  (if q < 2508260899687 then (if q < 2488648466431 then (if q < 2488095010591 then (if q < 2461016259461 then 19 else 24247) else (if q < 2488192781287 then 155741 else (if q < 2488398766141 then 199 else 191497))) else (if q < 2507801606143 then (if q < 2507801549311 then 37 else 79) else (if q < 2507954651143 then 23 else (if q < 2508224987263 then 29 else 173)))) else (if q < 2645003614207 then (if q < 2594246180863 then (if q < 2508260900863 then 233 else 41) else (if q < 2643198255883 then 19 else (if q < 2643682295047 then 43 else 3821))) else (if q < 2657036990207 then (if q < 2645272008703 then 61 else 4271) else (if q < 2657518528487 then 401 else (if q < 2664497942527 then 5303 else 1499)))))

private def factor208 (q : ℕ) : ℕ :=
  (if q < 2785147600127 then (if q < 2678443871227 then (if q < 2665830416383 then (if q < 2665504997503 then 1213 else 474049) else (if q < 2677958541311 then 71 else (if q < 2678427906431 then 23 else 1213027))) else (if q < 2678448922111 then (if q < 2678443871231 then 263 else 31) else (if q < 2678448979951 then 29 else (if q < 2678448979967 then 89 else 17)))) else (if q < 3040619405311 then (if q < 2807077896187 then (if q < 2806563904877 then 79 else 55813) else (if q < 2807077896191 then 31 else (if q < 3031217577887 then 81703 else 137))) else (if q < 3190053338623 then (if q < 3055085432831 then 94253 else 19) else (if q < 3190053339007 then 71 else (if q < 3191160700927 then 37 else 179)))))

private def factor209 (q : ℕ) : ℕ :=
  (if q < 3272738938927 then (if q < 3255711035383 then (if q < 3195442692083 then (if q < 3195442679783 then 991 else 97) else (if q < 3255123255301 then 151 else (if q < 3255685424161 then 151 else 223))) else (if q < 3271500094273 then (if q < 3255711039487 then 1215649 else 53) else (if q < 3272149044223 then 575849 else (if q < 3272165818367 then 107 else 307)))) else (if q < 3280729149163 then (if q < 3272751521803 then (if q < 3272739330031 then 17 else 1847) else (if q < 3272758833151 then 139 else (if q < 3272758837247 then 89 else 23))) else (if q < 3280949764093 then (if q < 3280754082301 then 479 else 17) else (if q < 3281345624581 then 5557 else (if q < 3281355014143 then 62141 else 3209)))))

private def factor210 (q : ℕ) : ℕ :=
  (if q < 3298530689023 then (if q < 3298508930047 then (if q < 3297859600351 then (if q < 3297259937533 then 17 else 193) else (if q < 3297924613231 then 83 else (if q < 3297930903551 then 373 else 17))) else (if q < 3298525445983 then (if q < 3298525445503 then 29 else 17) else (if q < 3298528591867 then 71 else (if q < 3298528591871 then 19 else 59)))) else (if q < 3544220401663 then (if q < 3298534883327 then (if q < 3298534883323 then 113 else 74887) else (if q < 3432620707261 then 144899 else (if q < 3543358037983 then 17 else 31))) else (if q < 3571237098817 then (if q < 3544220432383 then 17 else 79) else (if q < 3571255089151 then 67 else (if q < 3571257446401 then 47 else 23)))))

private def factor211 (q : ℕ) : ℕ :=
  (if q < 3742778753023 then (if q < 3732972675071 then (if q < 3732255427063 then (if q < 3642356721187 then 17 else 2131) else (if q < 3732289171931 then 37 else (if q < 3732972669823 then 31 else 163))) else (if q < 3732972699647 then (if q < 3732972683137 then 6197 else 59) else (if q < 3742770528127 then 17 else (if q < 3742770528247 then 19 else 241)))) else (if q < 3996748013563 then (if q < 3762359009327 then (if q < 3761677275647 then 23 else 367) else (if q < 3965523492863 then 29 else (if q < 3996740464103 then 31 else 267581))) else (if q < 4073446047751 then (if q < 4041623437183 then 547 else 311) else (if q < 4073447243773 then 29 else (if q < 4073449324543 then 8951 else 113)))))

private def factor212 (q : ℕ) : ℕ :=
  (if q < 4260590239231 then (if q < 4260507943423 then (if q < 4259491883137 then (if q < 4227304377733 then 1718203 else 89) else (if q < 4259802255871 then 19 else (if q < 4260014268511 then 173 else 395851))) else (if q < 4260570202183 then (if q < 4260557488261 then 17 else 31) else (if q < 4260574265383 then 17 else (if q < 4260590190463 then 733 else 181)))) else (if q < 4397241073663 then (if q < 4363652309503 then (if q < 4362879436273 then 67 else 947) else (if q < 4363678189567 then 2293 else (if q < 4397207656447 then 42643 else 419))) else (if q < 4397509640191 then (if q < 4397490767377 then 401 else 37) else (if q < 4398011777023 then 503 else (if q < 4398011908063 then 17 else 31)))))

private def factor213 (q : ℕ) : ℕ :=
  (if q < 4921131123451 then (if q < 4768199642111 then (if q < 4398012956671 then (if q < 4398012891133 then 2297 else 4421) else (if q < 4558760294303 then 311 else (if q < 4730948082407 then 181 else 17))) else (if q < 4882684932077 then (if q < 4882653641647 then 31 else 19) else (if q < 4883569536371 then 34283 else (if q < 4920958779391 then 23 else 179)))) else (if q < 4977061789663 then (if q < 4921993795583 then (if q < 4921131204607 then 148549 else 3797) else (if q < 4922022839743 then 17 else (if q < 4922023133171 then 17 else 73))) else (if q < 5015603098111 then (if q < 5015569700863 then 1151 else 19) else (if q < 5015603118103 then 67 else (if q < 5016448778503 then 11321 else 1482541)))))

private def factor214 (q : ℕ) : ℕ :=
  (if q < 5614155792383 then (if q < 5328955522171 then (if q < 5289361479421 then (if q < 5287363104703 then 19 else 653) else (if q < 5290007232511 then 463 else (if q < 5315047194623 then 23 else 37))) else (if q < 5355917082623 then (if q < 5328997382143 then 41 else 1721749) else (if q < 5356855812863 then 47 else (if q < 5356887742463 then 397 else 269)))) else (if q < 6357476696827 then (if q < 6307930776541 then (if q < 6110170865663 then 1831 else 136739) else (if q < 6340956592111 then 233 else (if q < 6356022591487 then 139 else 14009))) else (if q < 6389715178127 then (if q < 6389702728567 then 433 else 31) else (if q < 6390872932351 then 29873 else (if q < 6390885384167 then 17 else 509)))))

private def factor215 (q : ℕ) : ℕ :=
  (if q < 6545517284351 then (if q < 6511438856191 then (if q < 6511389177343 then (if q < 6510246576103 then 1009 else 19) else (if q < 6511409659423 then 313 else (if q < 6511422078463 then 23 else 37))) else (if q < 6545478464983 then (if q < 6544331441663 then 563 else 17) else (if q < 6545478465023 then 17 else (if q < 6545496604663 then 37 else 17)))) else (if q < 6595845029887 then (if q < 6562710025231 then (if q < 6545530150903 then 79 else 46757) else (if q < 6570629300863 then 59 else (if q < 6571836768127 then 37 else 5281))) else (if q < 6595849226431 then (if q < 6595848833351 then 17 else 29) else (if q < 6595861807103 then 4111 else (if q < 6597017862143 then 31 else 79)))))

private def factor216 (q : ℕ) : ℕ :=
  (if q < 7484170413007 then (if q < 7142474204287 then (if q < 7086673835767 then (if q < 7085431973887 then 37 else 17) else (if q < 7141222563967 then 23 else (if q < 7141222645783 then 1169081 else 23))) else (if q < 7146771054487 then (if q < 7142510174977 then 163 else 571) else (if q < 7222567512463 then 19 else (if q < 7427060266753 then 51283 else 449)))) else (if q < 7524732370943 then (if q < 7524732338047 then (if q < 7524732337663 then 23 else 485371) else (if q < 7524732338173 then 1427 else (if q < 7524732370937 then 4219 else 397))) else (if q < 7929594767651 then (if q < 7682655228403 then 2777 else 29) else (if q < 7931046985727 then 283 else (if q < 7993480928207 then 17 else 631)))))

private def factor217 (q : ℕ) : ℕ :=
  (if q < 8518999998463 then (if q < 8146899401701 then (if q < 7993496174591 then (if q < 7993496174567 then 19 else 29) else (if q < 8145402746617 then 44501 else (if q < 8146894487551 then 487 else 17))) else (if q < 8146948947583 then (if q < 8146915426303 then 2719 else 19) else (if q < 8454608789503 then 67 else (if q < 8516299751521 then 263 else 17)))) else (if q < 8725775255551 then (if q < 8521164259393 then (if q < 8519620204741 then 23 else 71) else (if q < 8521180381183 then 683 else (if q < 8521180477951 then 19 else 23))) else (if q < 8727373543423 then (if q < 8727373541407 then 103 else 24023) else (if q < 8794415181847 then 17 else (if q < 8794415310781 then 752299 else 17)))))

private def factor218 (q : ℕ) : ℕ :=
  (if q < 9765369864191 then (if q < 9455575665727 then (if q < 8796075720703 then (if q < 8796023816191 then 661 else 20333) else (if q < 8796093022207 then 47 else (if q < 9117520588607 then 431 else 509))) else (if q < 9719406510343 then (if q < 9536380703743 then 109 else 109) else (if q < 9765369573107 then 12973 else (if q < 9765369864167 then 1639879 else 727)))) else (if q < 9842262540287 then (if q < 9767139654911 then (if q < 9767081147027 then 17 else 184117) else (if q < 9767158284287 then 36497 else (if q < 9842262246911 then 32027 else 19))) else (if q < 9844046266367 then (if q < 9844046266343 then 83 else 17) else (if q < 9844065037847 then 323899 else (if q < 9844065042431 then 109 else 97)))))

private def factor219 (q : ℕ) : ℕ :=
  (if q < 10630094389247 then (if q < 10378947650303 then (if q < 10032897258001 then (if q < 10031790149041 then 997 else 101) else (if q < 10033043598751 then 61 else (if q < 10324890631291 then 1663 else 17))) else (if q < 10628147960831 then (if q < 10574729207863 then 31 else 8273) else (if q < 10630074113951 then 101 else (if q < 10630091259967 then 68207 else 61)))) else (if q < 10713774846331 then (if q < 10657994703871 then (if q < 10657986486271 then 97 else 97) else (if q < 10663301326861 then 908893 else (if q < 10711834165247 then 5227 else 895861))) else (if q < 10713795688447 then (if q < 10713775484927 then 19 else 29) else (if q < 10713795689983 then 17 else (if q < 11140590311887 then 233 else 104849)))))

private def factor220 (q : ℕ) : ℕ :=
  (if q < 12771673505791 then (if q < 12220341731321 then (if q < 12124870311503 then (if q < 11228311584767 then 29 else 17) else (if q < 12124870311551 then 41 else (if q < 12156694118143 then 19 else 43))) else (if q < 12715050401791 then (if q < 12220423208887 then 449 else 139) else (if q < 12760213356031 then 44887 else (if q < 12764642803711 then 5531 else 59)))) else (if q < 13022844059647 then (if q < 13022774862703 then (if q < 13020492764143 then 2387729 else 285457) else (if q < 13022778355711 then 17 else (if q < 13022827347967 then 12757 else 186481))) else (if q < 13022877709327 then (if q < 13022844157951 then 23 else 61) else (if q < 13088662883327 then 139 else (if q < 13088663273471 then 53 else 233)))))

private def factor221 (q : ℕ) : ℕ :=
  (if q < 13191664898623 then (if q < 13091060318207 then (if q < 13091035348991 then (if q < 13090956930047 then 17 else 59) else (if q < 13091060312101 then 241 else (if q < 13091060312111 then 283 else 145601))) else (if q < 13123016720383 then (if q < 13123016329207 then 1087 else 1777) else (if q < 13125394239487 then 13463 else (if q < 13125395021821 then 31 else 457)))) else (if q < 13194114367487 then (if q < 13191723614191 then (if q < 13191723218941 then 1007519 else 118411) else (if q < 13191723614207 then 23 else (if q < 13194114367471 then 19 else 89))) else (if q < 13194139527167 then (if q < 13194139527103 then 19 else 13649) else (if q < 14170859787001 then 29 else (if q < 14170863525373 then 359 else 14479)))))

private def factor222 (q : ℕ) : ℕ :=
  (if q < 16290847361023 then (if q < 14854162481023 then (if q < 14285033128447 then (if q < 14284952027263 then 739 else 1967107) else (if q < 14291906330623 then 23 else (if q < 14569426884751 then 199 else 1831))) else (if q < 15049464741887 then (if q < 15046709102591 then 19 else 53) else (if q < 15986992006147 then 31 else (if q < 15986992349183 then 37 else 19)))) else (if q < 17032599503047 then (if q < 16293784191007 then (if q < 16293702170197 then 370511 else 3325937) else (if q < 16303649183743 then 23 else (if q < 16904890621951 then 17 else 17))) else (if q < 17039240475007 then (if q < 17037870007303 then 547 else 31) else (if q < 17042329567231 then 147773 else (if q < 17042360956927 then 17 else 61)))))

private def factor223 (q : ℕ) : ℕ :=
  (if q < 19534279309823 then (if q < 17588830621567 then (if q < 17454712758271 then (if q < 17454580629757 then 23 else 157) else (if q < 17454747090943 then 521 else (if q < 17588825908063 then 17 else 59))) else (if q < 17590038560767 then (if q < 17588830625791 then 3602747 else 181) else (if q < 17592152489983 then 587 else (if q < 17592186036223 then 67 else 17)))) else (if q < 20062412398591 then (if q < 19908234543103 then (if q < 19684524493693 then 17 else 99607) else (if q < 19908246953983 then 53 else (if q < 20061490479103 then 23 else 79))) else (if q < 20065913520391 then (if q < 20062412864503 then 449 else 491) else (if q < 20065952989183 then 43 else (if q < 20066029764607 then 61 else 725723)))))

private def factor224 (q : ℕ) : ℕ :=
  (if q < 22281180801023 then (if q < 21427422612863 then (if q < 21312086331463 then (if q < 20066087197567 then 19 else 199) else (if q < 21315989798911 then 181 else (if q < 21423667691903 then 37 else 47))) else (if q < 21427585531903 then (if q < 21427549692671 then 139 else 1933) else (if q < 21427591839613 then 17 else (if q < 21427591839743 then 247601 else 1181)))) else (if q < 25529083986943 then (if q < 24249740623007 then (if q < 24123439890691 then 107 else 17) else (if q < 24249740623103 then 19 else (if q < 25524610294783 then 37 else 17))) else (if q < 25563541536671 then (if q < 25546465476607 then 457 else 8123) else (if q < 26040986304511 then 29 else (if q < 26045654695903 then 59 else 353)))))

private def factor225 (q : ℕ) : ℕ :=
  (if q < 26383447228351 then (if q < 26247598112767 then (if q < 26182120624223 then (if q < 26182069137407 then 29 else 20789) else (if q < 26245833199423 then 71 else (if q < 26246032658431 then 1367 else 563))) else (if q < 26250765000703 then (if q < 26250764996671 then 1207903 else 17) else (if q < 26382876802783 then 5749 else (if q < 26383446441983 then 23 else 239)))) else (if q < 27677193734143 then (if q < 26388071448383 then (if q < 26388070662133 then 67 else 97) else (if q < 26388227162111 then 47 else (if q < 27460914756991 then 29 else 283))) else (if q < 28346918371327 then (if q < 28346862614263 then 53 else 157) else (if q < 28564890255871 then 455263 else (if q < 28569896817151 then 53 else 263)))))

private def factor226 (q : ℕ) : ℕ :=
  (if q < 31973923712831 then (if q < 30093418205023 then (if q < 29135380147711 then (if q < 28570122439687 then 5483 else 109) else (if q < 29706837508351 then 16267 else (if q < 29942164226047 then 17 else 643))) else (if q < 30098870280587 then (if q < 30093418205183 then 53 else 827) else (if q < 30098929483751 then 17 else (if q < 31724187942911 then 41 else 23)))) else (if q < 33812242817593 then (if q < 32581610986471 then (if q < 31973984698367 then 19 else 14957) else (if q < 32581626658381 then 31 else (if q < 32607142927231 then 439 else 103))) else (if q < 34078417031173 then (if q < 34065199006087 then 5741 else 67) else (if q < 34078418046943 then 22861 else (if q < 34078480425823 then 6067 else 383)))))

private def factor227 (q : ℕ) : ℕ :=
  (if q < 34909427597311 then (if q < 34084860329983 then (if q < 34084462003231 then (if q < 34084389946933 then 257 else 163) else (if q < 34084721523583 then 37 else (if q < 34084722048991 then 457 else 97))) else (if q < 34909218480127 then (if q < 34903035490207 then 293 else 586273) else (if q < 34909219520257 then 116741 else (if q < 34909227843583 then 1217977 else 17)))) else (if q < 35177861492737 then (if q < 35177652864511 then (if q < 34909494165631 then 181 else 89) else (if q < 35177661243007 then 401 else (if q < 35177860444543 then 29 else 23))) else (if q < 35179758387583 then (if q < 35177929637887 then 17 else 559201) else (if q < 35180077105153 then 107 else (if q < 35184027107857 then 13691 else 61)))))

private def factor228 (q : ℕ) : ℕ :=
  (if q < 39818375462911 then (if q < 39369048987391 then (if q < 36185159836037 then (if q < 35184103653343 then 31013 else 17) else (if q < 39068558619647 then 618593 else (if q < 39068633137151 then 2741 else 61))) else (if q < 39375949191167 then (if q < 39375949190911 then 17 else 19) else (if q < 39376185065471 then 617 else (if q < 39376260151391 then 31 else 97)))) else (if q < 40132174413823 then (if q < 40131829432831 then (if q < 40127160596167 then 9067 else 536999) else (if q < 40131857427967 then 29 else (if q < 40132097859583 then 193 else 17))) else (if q < 42520365039871 then (if q < 42324352139263 then 59 else 173) else (if q < 42624172178683 then 103 else (if q < 42631967080447 then 73 else 127)))))

private def factor229 (q : ℕ) : ℕ :=
  (if q < 52091309391871 then (if q < 44913246140431 then (if q < 42855099385327 then (if q < 42847227674623 then 94513 else 433) else (if q < 42855171080191 then 31 else (if q < 42855183659531 then 1806341 else 17))) else (if q < 50860201607167 then (if q < 48881692835551 then 269 else 29) else (if q < 51049222111231 then 421 else (if q < 52091113422847 then 19 else 29)))) else (if q < 52364241272831 then (if q < 52091510325247 then (if q < 52091411492863 then 23 else 31) else (if q < 52354653093887 then 89 else (if q < 52364241248447 then 17 else 82207))) else (if q < 52501179532027 then (if q < 52491966760861 then 23 else 59) else (if q < 52501279670263 then 31 else (if q < 52501580087167 then 17 else 59)))))

private def factor230 (q : ℕ) : ℕ :=
  (if q < 52776558133183 then (if q < 52776142896767 then (if q < 52766894456831 then (if q < 52766894456767 then 182561 else 113) else (if q < 52776141324271 then 281 else (if q < 52776142896703 then 257 else 127))) else (if q < 52776407135743 then (if q < 52776407128063 then 251 else 257) else (if q < 52776457453567 then 509 else (if q < 52776558108671 then 1238921 else 2715617)))) else (if q < 59727562930207 then (if q < 56693728607743 then (if q < 55354386616831 then 17 else 36871) else (if q < 57140134871041 then 1831 else (if q < 59416649775103 then 3449 else 208991))) else (if q < 59884328451967 then (if q < 59884328450047 then 47 else 73) else (if q < 59884460048383 then 1217 else (if q < 65175155900383 then 19 else 47)))))

private def factor231 (q : ℕ) : ℕ :=
  (if q < 69806066819641 then (if q < 68169318268663 then (if q < 68160228296191 then (if q < 68156961900031 then 37 else 17) else (if q < 68168127094783 then 3923 else (if q < 68169123234943 then 257 else 89))) else (if q < 68169443827711 then (if q < 68169318268927 then 61 else 177761) else (if q < 68169444098023 then 17 else (if q < 68169444098047 then 4861 else 1076443)))) else (if q < 70355725082623 then (if q < 69818322519031 then (if q < 69806204125183 then 41 else 4007) else (if q < 69818436960247 then 197 else (if q < 70355655888901 then 653 else 23))) else (if q < 70355859243013 then (if q < 70355857178623 then 524047 else 269) else (if q < 70368188432383 then 53 else (if q < 70368190529023 then 73523 else 29)))))

private def factor232 (q : ℕ) : ℕ :=
  (if q < 80264348790271 then (if q < 79632988504063 then (if q < 70368542851063 then (if q < 70368207306751 then 17 else 37) else (if q < 75644605325791 then 19 else (if q < 77143242510337 then 17 else 593))) else (if q < 80263654081543 then (if q < 80249115213823 then 173 else 37) else (if q < 80263714930687 then 19 else (if q < 80264119152127 then 569 else 409)))) else (if q < 104182226837503 then (if q < 85263959195383 then (if q < 85263791485423 then 463 else 19) else (if q < 85263959195647 then 19 else (if q < 104163945217663 then 4316483 else 462131))) else (if q < 104183020642303 then (if q < 104182821937153 then 17 else 23) else (if q < 104728482496387 then 17 else (if q < 104984130633727 then 11689 else 2011)))))

private def factor233 (q : ℕ) : ℕ :=
  (if q < 114280271839231 then (if q < 105552914898943 then (if q < 105002559340543 then (if q < 105002534305027 then 41 else 127) else (if q < 105003153915871 then 17 else (if q < 105149388290047 then 43 else 197))) else (if q < 113387673485311 then (if q < 113386775113981 then 137 else 19) else (if q < 114279587268607 then 521 else (if q < 114280265027581 then 67 else 15991)))) else (if q < 115561080199423 then (if q < 114348336871807 then (if q < 114280489758751 then 29 else 137) else (if q < 114349209235453 then 11497 else (if q < 114349209288703 then 8652781 else 3326593))) else (if q < 119746989752503 then (if q < 118832964271873 then 79 else 107) else (if q < 130350311800831 then 307589 else (if q < 130428571708927 then 829949 else 439)))))

private def factor234 (q : ℕ) : ℕ :=
  (if q < 157503796763647 then (if q < 139636878081031 then (if q < 136338888195967 then (if q < 136338888195583 then 89 else 757) else (if q < 139612141960831 then 41 else (if q < 139612404088831 then 450707 else 59))) else (if q < 140737211531263 then (if q < 140736108431431 then 137 else 137) else (if q < 140737488355327 then 17 else (if q < 155510504165503 then 2351 else 181)))) else (if q < 160527429861367 then (if q < 160526356128031 then (if q < 159273501851647 then 17 else 298247) else (if q < 160527317731327 then 53 else (if q < 160527429711871 then 191 else 927779))) else (if q < 160528238379007 then (if q < 160527623913343 then 149 else 113) else (if q < 169195669028863 then 7673 else (if q < 170496693796861 then 37 else 172973)))))

private def factor235 (q : ℕ) : ℕ :=
  (if q < 208364453691391 then (if q < 203443184729347 then (if q < 171420734716927 then (if q < 170527918390783 then 47 else 1128557) else (if q < 179652984561727 then 1307 else (if q < 195526771342207 then 103 else 281))) else (if q < 208327353662431 then (if q < 204234284859391 then 9784097 else 163) else (if q < 208327884226303 then 2273 else (if q < 208327890435583 then 337 else 36013)))) else (if q < 210006320349151 then (if q < 209967854528371 then (if q < 209455310879743 then 47 else 53) else (if q < 210004718128111 then 271 else (if q < 210005062352863 then 2437 else 89))) else (if q < 226733823164413 then (if q < 226733816405983 then 29 else 17) else (if q < 226773555986143 then 467 else (if q < 226775280386047 then 31 else 12907)))))

private def factor236 (q : ℕ) : ℕ :=
  (if q < 281421290012671 then (if q < 237667515840253 then (if q < 228560912515063 then (if q < 228560530055167 then 23 else 557) else (if q < 228670501289983 then 3448043 else (if q < 228698418470911 then 197 else 479))) else (if q < 239537313807871 then (if q < 238866507002377 then 31 else 173) else (if q < 279273290076127 then 716161 else (if q < 279273747840991 then 19 else 5149013)))) else (if q < 281472753467383 then (if q < 281422891941901 then (if q < 281422623555607 then 31 else 89) else (if q < 281440616972287 then 29 else (if q < 281472292360183 then 19 else 12899))) else (if q < 305179669919941 then (if q < 281474976579583 then 17 else 19) else (if q < 311021624759431 then 23 else (if q < 311022514601983 then 31 else 536147)))))

private def factor237 (q : ℕ) : ℕ :=
  (if q < 403705263236101 then (if q < 321054616326271 then (if q < 315010081357441 then (if q < 315007602914701 then 13183 else 2719) else (if q < 318531752689663 then 5125639 else (if q < 318547003703041 then 23 else 107))) else (if q < 338391338056711 then (if q < 321056476758007 then 53 else 19) else (if q < 340163020453903 then 129263 else (if q < 342841469433823 then 1109 else 293)))) else (if q < 420013441614847 then (if q < 419936522534911 then (if q < 416731267103743 then 17 else 17) else (if q < 420010124705791 then 30871 else (if q < 420010137220111 then 23 else 4297))) else (if q < 453549695693053 then (if q < 453547100455927 then 5557 else 5857) else (if q < 453549801828223 then 503 else (if q < 457118337467383 then 449 else 5939)))))

private def factor238 (q : ℕ) : ℕ :=
  (if q < 562846874206207 then (if q < 558449616355327 then (if q < 477820503441661 then (if q < 457121060110327 then 2371 else 23) else (if q < 517327799959297 then 79 else (if q < 545355552783871 then 54767 else 29))) else (if q < 558547645497343 then (if q < 558547495682047 then 19 else 13799) else (if q < 562845767112703 then 37 else (if q < 562845783883807 then 12022303 else 499)))) else (if q < 625093193405971 then (if q < 562944584720383 then (if q < 562944433725727 then 5416303 else 193) else (if q < 562948342546423 then 43 else (if q < 562949953421311 then 316321 else 127))) else (if q < 681986754858943 then (if q < 642109719445471 then 19 else 167) else (if q < 685682938867711 then 17 else (if q < 718480359644947 then 47 else 29)))))

private def factor239 (q : ℕ) : ℕ :=
  (if q < 955466028009511 then (if q < 840026883620863 then (if q < 833464173204463 then (if q < 833460950269951 then 8707 else 167) else (if q < 840025231327231 then 43 else (if q < 840025281396733 then 1181 else 97))) else (if q < 844423319257087 then (if q < 844418286347263 then 811691 else 241781) else (if q < 885670199489281 then 1217 else (if q < 914236674934783 then 784471 else 2268691)))) else (if q < 1090711105564543 then (if q < 1042802494406653 then (if q < 955641006883327 then 997 else 37) else (if q < 1082189925052447 then 4842251 else (if q < 1090709092302847 then 59 else 1427))) else (if q < 1117101616529407 then (if q < 1116899266002943 then 997 else 113) else (if q < 1125691567767607 then 43 else (if q < 1125693714857983 then 1901 else 14879)))))

private def factor240 (q : ℕ) : ℕ :=
  (if q < 1666925167771393 then (if q < 1284218465304703 then (if q < 1125891316908031 then (if q < 1125891014918143 then 23933983 else 17) else (if q < 1125896685092863 then 367 else (if q < 1220718679679767 then 1381 else 19))) else (if q < 1364223347130367 then (if q < 1360641335910211 then 1801 else 2579) else (if q < 1371365848317943 then 43 else (if q < 1666915629530881 then 173 else 31)))) else (if q < 1828482605612023 then (if q < 1675655719942207 then (if q < 1675642487035903 then 37 else 17) else (if q < 1680053766459391 then 251 else (if q < 1688833753636867 then 23 else 619))) else (if q < 1901327428349983 then (if q < 1828484349427711 then 17 else 149) else (if q < 1911282013766647 then 11161 else (if q < 1926331478441983 then 75209 else 67)))))

private def factor241 (q : ℕ) : ℕ :=
  (if q < 2706635014015237 then (if q < 2251387496824831 then (if q < 2234190049296511 then (if q < 2181422211135487 then 41 else 3511) else (if q < 2234207626600447 then 163 else (if q < 2251383135535231 then 83 else 17682347))) else (if q < 2251795517669377 then (if q < 2251795384500223 then 8338021 else 43) else (if q < 2500372773623887 then 269 else (if q < 2568441982613503 then 2028203 else 29)))) else (if q < 3351284974075903 then (if q < 2728441490161663 then (if q < 2721282671817097 then 107 else 37) else (if q < 2728446692990203 then 10061 else (if q < 3333843801079807 then 409 else 379))) else (if q < 3832597020925951 then (if q < 3359492180279293 then 17 else 47) else (if q < 3832597020931087 then 23 else (if q < 4327967080647967 then 3371 else 613)))))

private def factor242 (q : ℕ) : ℕ :=
  (if q < 7313893803110431 then (if q < 5442565343640847 then (if q < 4882874718719071 then (if q < 4502739566624773 then 17 else 17) else (if q < 5096742034178551 then 6780743 else (if q < 5136877755563647 then 131 else 181))) else (if q < 6702622879768831 then (if q < 6224227388476423 then 773 else 3511) else (if q < 7085361595914253 then 1089383 else (if q < 7313893399478143 then 21017 else 39119)))) else (if q < 13510692581556223 then (if q < 8725688844541951 then (if q < 7313951344560127 then 33311 else 2087) else (if q < 9007199254740991 then 101 else (if q < 13332984987860983 then 6361 else 271))) else (if q < 17451377689094143 then (if q < 13510798882095103 then 23 else 17) else (if q < 18014256775430143 then 12612881 else (if q < 20547495444875263 then 6481 else 191)))))

private def factor243 (q : ℕ) : ℕ :=
  (if q < 113365785535013911 then (if q < 54043195503017983 then (if q < 36028797018963967 then (if q < 26665969975721983 then 26459 else 307) else (if q < 41094990889754623 then 23 else 317)) else (if q < 86612320448487607 then (if q < 72057594004373503 then 19 else 31) else (if q < 87767416134295801 then 87386921 else 7907))) else (if q < 216171081304899583 then (if q < 117023221567453183 then (if q < 117022300849766911 then 1759 else 47) else (if q < 213327759805775743 then 223 else 1483)) else (if q < 279222043025506303 then (if q < 216172782113521663 then 268199 else 1427) else (if q < 346449281793950431 then 19 else (if q < 576460752303423487 then 191 else 179951)))))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 10462691311 then (if q < 401047741 then (if q < 37289101 then (if q < 5067703 then (if q < 761843 then (if q < 95167 then (if q < 13207 then factor0 q else (if q < 47603 then factor1 q else factor2 q)) else (if q < 318343 then (if q < 190447 then factor3 q else factor4 q) else (if q < 470641 then factor5 q else factor6 q))) else (if q < 2299201 then (if q < 1445837 then (if q < 971671 then factor7 q else factor8 q) else (if q < 1690111 then factor9 q else factor10 q)) else (if q < 3137503 then (if q < 2677043 then factor11 q else factor12 q) else (if q < 4030471 then factor13 q else factor14 q)))) else (if q < 13194241 then (if q < 7565891 then (if q < 6071287 then factor15 q else (if q < 6291407 then factor16 q else factor17 q)) else (if q < 10189603 then (if q < 9266911 then factor18 q else factor19 q) else (if q < 12186527 then factor20 q else factor21 q))) else (if q < 24839071 then (if q < 18629321 then (if q < 14768857 then factor22 q else factor23 q) else (if q < 23125231 then factor24 q else factor25 q)) else (if q < 28699511 then (if q < 26365201 then factor26 q else factor27 q) else (if q < 32505607 then factor28 q else factor29 q))))) else (if q < 145512967 then (if q < 75948031 then (if q < 49938367 then (if q < 40681471 then factor30 q else (if q < 48377093 then factor31 q else factor32 q)) else (if q < 60181783 then (if q < 54099967 then factor33 q else factor34 q) else (if q < 65011711 then factor35 q else factor36 q))) else (if q < 100302847 then (if q < 96251527 then (if q < 81521023 then factor37 q else factor38 q) else (if q < 97499461 then factor39 q else factor40 q)) else (if q < 121064527 then (if q < 111202943 then factor41 q else factor42 q) else (if q < 129966853 then factor43 q else factor44 q)))) else (if q < 244024531 then (if q < 195033611 then (if q < 163452943 then (if q < 153091657 then factor45 q else factor46 q) else (if q < 193178143 then factor47 q else factor48 q)) else (if q < 216399871 then (if q < 200536201 then factor49 q else factor50 q) else (if q < 227831761 then factor51 q else factor52 q))) else (if q < 325255927 then (if q < 296561623 then (if q < 260044831 then factor53 q else factor54 q) else (if q < 306183607 then factor55 q else factor56 q)) else (if q < 387937807 then (if q < 369054991 then factor57 q else factor58 q) else (if q < 390067927 then factor59 q else factor60 q)))))) else (if q < 2080366591 then (if q < 918551401 then (if q < 607551481 then (if q < 459274973 then (if q < 421843231 then factor61 q else (if q < 444919231 then factor62 q else factor63 q)) else (if q < 519998431 then (if q < 493358881 then factor64 q else factor65 q) else (if q < 592998271 then factor66 q else factor67 q))) else (if q < 779901943 then (if q < 653918203 then (if q < 648801343 then factor68 q else factor69 q) else (if q < 745872383 then factor70 q else factor71 q)) else (if q < 844831927 then (if q < 798998527 then factor72 q else factor73 q) else (if q < 889249663 then factor74 q else factor75 q)))) else (if q < 1484490583 then (if q < 1186164703 then (if q < 994494463 then factor76 q else (if q < 1040179207 then factor77 q else factor78 q)) else (if q < 1296695167 then (if q < 1215003793 then factor79 q else factor80 q) else (if q < 1307826437 then factor81 q else factor82 q))) else (if q < 1676073367 then (if q < 1560271711 then (if q < 1552154623 then factor83 q else factor84 q) else (if q < 1602211903 then factor85 q else factor86 q)) else (if q < 1837101647 then (if q < 1813234783 then factor87 q else factor88 q) else (if q < 1989001207 then factor89 q else factor90 q))))) else (if q < 4805886991 then (if q < 3120562111 then (if q < 2591832031 then (if q < 2384553971 then factor91 q else (if q < 2449211383 then factor92 q else factor93 q)) else (if q < 3096133967 then (if q < 2740707181 then factor94 q else factor95 q) else (if q < 3119775583 then factor96 q else factor97 q))) else (if q < 3674199791 then (if q < 3380555743 then (if q < 3208896511 then factor98 q else factor99 q) else (if q < 3559129087 then factor100 q else factor101 q)) else (if q < 4160724991 then (if q < 3977975821 then factor102 q else factor103 q) else (if q < 4656445153 then factor104 q else factor105 q)))) else (if q < 7118256127 then (if q < 6232195063 then (if q < 5207218483 then (if q < 5067786287 then factor106 q else factor107 q) else (if q < 5938565887 then factor108 q else factor109 q)) else (if q < 6417784831 then (if q < 6383718511 then factor110 q else factor111 q) else (if q < 6749491711 then factor112 q else factor113 q))) else (if q < 9309830527 then (if q < 7897631143 then (if q < 7319455687 then factor114 q else factor115 q) else (if q < 8319378181 then factor116 q else factor117 q)) else (if q < 9797816761 then (if q < 9538240511 then factor118 q else factor119 q) else (if q < 10367327743 then factor120 q else factor121 q))))))) else (if q < 307570704127 then (if q < 49928781823 then (if q < 23681447683 then (if q < 14640478207 then (if q < 12782157823 then (if q < 11934003791 then factor122 q else (if q < 12479962763 then factor123 q else factor124 q)) else (if q < 13514305663 then (if q < 12882280447 then factor125 q else factor126 q) else (if q < 14105837167 then factor127 q else factor128 q))) else (if q < 19076406781 then (if q < 16626189343 then (if q < 15791509471 then factor129 q else factor130 q) else (if q < 17179733503 then factor131 q else factor132 q)) else (if q < 20272366867 then (if q < 19440615421 then factor133 q else factor134 q) else (if q < 20826811903 then factor135 q else factor136 q)))) else (if q < 29393616991 then (if q < 25568282111 then (if q < 24840554527 then factor137 q else (if q < 25435113211 then factor138 q else factor139 q)) else (if q < 27034222591 then (if q < 25764511753 then factor140 q else factor141 q) else (if q < 28474830847 then factor142 q else factor143 q))) else (if q < 38453262943 then (if q < 33285742033 then (if q < 31823806591 then factor144 q else factor145 q) else (if q < 37952910367 then factor146 q else factor147 q)) else (if q < 41843102143 then (if q < 40340129023 then factor148 q else factor149 q) else (if q < 49461417211 then factor150 q else factor151 q))))) else (if q < 103060337663 then (if q < 68182083583 then (if q < 54043615231 then (if q < 51103399933 then factor152 q else (if q < 51348715783 then factor153 q else factor154 q)) else (if q < 61664668543 then (if q < 58021167103 then factor155 q else factor156 q) else (if q < 66025889791 then factor157 q else factor158 q))) else (if q < 83303307937 then (if q < 77757097471 then (if q < 75932483071 then factor159 q else factor160 q) else (if q < 82615060543 then factor161 q else factor162 q)) else (if q < 99802421503 then (if q < 84959039287 then factor163 q else factor164 q) else (if q < 102190022653 then factor165 q else factor166 q)))) else (if q < 175442368511 then (if q < 137413787647 then (if q < 117573942781 then (if q < 111602038783 then factor167 q else factor168 q) else (if q < 127372380781 then factor169 q else factor170 q)) else (if q < 156764061703 then (if q < 152611814911 then factor171 q else factor172 q) else (if q < 166531167247 then factor173 q else factor174 q))) else (if q < 221419745857 then (if q < 203482076143 then (if q < 199446462463 then factor175 q else factor176 q) else (if q < 205393981567 then factor177 q else factor178 q)) else (if q < 264107428063 then (if q < 233310792191 then factor179 q else factor180 q) else (if q < 274827567103 then factor181 q else factor182 q)))))) else (if q < 4398012882943 then (if q < 999187021823 then (if q < 470295773183 then (if q < 395688439807 then (if q < 313530220543 then factor183 q else (if q < 333062334463 then factor184 q else factor185 q)) else (if q < 410723022847 then (if q < 406963103713 then factor186 q else factor187 q) else (if q < 443186937343 then factor188 q else factor189 q))) else (if q < 667451727871 then (if q < 549754732543 then (if q < 532441432063 then factor190 q else factor191 q) else (if q < 622132723327 then factor192 q else factor193 q)) else (if q < 818191269887 then (if q < 798532591873 then factor194 q else factor195 q) else (if q < 824531877823 then factor196 q else factor197 q)))) else (if q < 1998374043647 then (if q < 1339221855791 then (if q < 1099371118591 then factor198 q else (if q < 1253996232703 then factor199 q else factor200 q)) else (if q < 1642952916991 then (if q < 1597718388703 then factor201 q else factor202 q) else (if q < 1785305640991 then factor203 q else factor204 q))) else (if q < 3192918376447 then (if q < 2461011419903 then (if q < 2198734899223 then factor205 q else factor206 q) else (if q < 2664498675967 then factor207 q else factor208 q)) else (if q < 3573412788607 then (if q < 3285916319743 then factor209 q else factor210 q) else (if q < 4227296559103 then factor211 q else factor212 q))))) else (if q < 35184095264767 then (if q < 11228311535107 then (if q < 6865228689247 then (if q < 5016507441151 then factor213 q else (if q < 6390885613183 then factor214 q else factor215 q)) else (if q < 8794415310847 then (if q < 7993496174563 then factor216 q else factor217 q) else (if q < 9952771125151 then factor218 q else factor219 q))) else (if q < 20066029788031 then (if q < 14173347249133 then (if q < 13090956929983 then factor220 q else factor221 q) else (if q < 17042361024511 then factor222 q else factor223 q)) else (if q < 28570121928703 then (if q < 26045704193983 then factor224 q else factor225 q) else (if q < 34084323590143 then factor226 q else factor227 q)))) else (if q < 228519128858623 then (if q < 70368206258143 then (if q < 52501580087287 then (if q < 42631978815487 then factor228 q else factor229 q) else (if q < 65175322886143 then factor230 q else factor231 q)) else (if q < 136338887671543 then (if q < 105002531176447 then factor232 q else factor233 q) else (if q < 170527593135103 then factor234 q else factor235 q))) else (if q < 1125693747888223 then (if q < 457118362694401 then (if q < 312491826337423 then factor236 q else factor237 q) else (if q < 816937139437567 then factor238 q else factor239 q)) else (if q < 4362836369211391 then (if q < 2181418183589893 then factor240 q else factor241 q) else (if q < 21653080112121901 then factor242 q else factor243 q))))))))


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
    (done : smartWalk witness pick (fun t => front.contains t) 29 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 29 s done C ha Q fit

private def state0 : State := ⟨33554167,[13,73,1487,8191,388111,33554167],0,641302915990491314794394304997427848566778860619652136960,320798084143127451048674493425533085675576150264141951795⟩
private def state1 : State := ⟨388111,[13,73,1487,8191,131071,388111],0,4556801901219849279006399397857991600373760,2279443419597277928833948710188874937085435⟩
private def pick1 (s : State) : Option Offer :=
  if s.den=365913195006922753466575194859964086586393175467922091355 then some ⟨109051903,997571247,997571247,682221681798209373336869256080,[(13,1123336559322597874940204231653),(1487,1917728761059851314772318677655),(8191,1574491020049221075812675969899),(388111,3424865590419485882852904942593),(4194271,780098818311967635980561523897),(38273023,682221681798209373336869256080)]⟩ else none
private def state2 : State := ⟨872413567,[73,127,191,131071,1048447,97452031,872413567],0,548697778044165951893530872398294302833869347649063912214122987520,274474334510386945938114824066768418242252763644431744790859282005⟩
private def state3 : State := ⟨1224734431,[13,127,191,131071,1048447,97452031,1224734431],0,770287265331232970927456801636067002055239661122724338300595732480,385319738958945396390591459321125762278173579389373021149693166965⟩
private def state4 : State := ⟨97452031,[13,73,127,191,131071,524287,1048447,97452031],0,628942279407747532754477830860941290213713580906921328640,314614931372779701324973576513360684866851415716729385515⟩
private def pick4 (s : State) : Option Offer :=
  if s.den=314614931372779701324973576513360684866851415716729385515 then some ⟨3489654271,44384229213,44384229213,15333480966310026047826890644,[(13,31421813533262694965360195372),(73,110865718855663117963571204554),(127,159704012702132058033561455671),(191,75331543619269550065204546884),(131071,39926307779718119728967442202),(524287,69460439375452159700177133347),(1048447,79237910696394224121581550991),(97452031,15333480966310026047826890644)]⟩ else 
  if s.den=675630420225071669528924988269545347764283787630475139717821173205 then some ⟨4261412863,32914896753,32914896753,20676496084705094469805193342,[(13,32674038836160643383585335524),(73,69460439375452159700177133347),(127,39926307779718119728967442202),(191,32674038836160643383585335524),(131071,39926307779718119728967442202),(524287,69460439375452159700177133347),(1048447,79237910696394224121581550991),(97452031,20676496084705094469805193342),(2147483647,20676496084705094469805193342)]⟩ else none
private def state5 : State := ⟨99356671,[13,73,1487,131071,524287,1048447,99356671],0,641234569249904669721980865130878147138283890890181181440,320763886676644544637798915913115291262122950698188227115⟩
private def pick5 (s : State) : Option Offer :=
  if s.den=688835201186255336441434709997743160811051027127746450257384488405 then some ⟨3489654271,26084290139,26084290139,26090981591418838148154721186,[(13,26090981591418838148154721186),(73,69163249675818737460736467725),(1487,27874015721092888132561944969),(131071,26090981591418838148154721186),(524287,69757629075085581939617798968),(1048447,79237910696394224121581550991),(99356671,53513386977063776252445593161),(2147483647,26090981591418838148154721186)]⟩ else 
  if s.den=843640188177618954497314104372735981340064078221266113068247594954923772555 then some ⟨3489634303,100420296113,100420296113,6777163184980628687092678688,[(13,15277758589310112183163559565),(1487,27279636321826043653680613726),(131071,9903595873011468038156846017),(1048447,82245823811492611101623199262),(99356671,53592784653795461689043780547),(1224734431,6777163184980628687092678688),(2147483647,6777163184980628687092678688)]⟩ else 
  if s.den=5161479041410037788509539847543932601249033433076801285234169134663005053750671787605 then some ⟨12717653887,265864078697,265864078697,2559822060871574197772073590,[(73,13610526095204982719730714794),(1487,27279636321826043653680613726),(131071,9903595873011468038156846017),(99356671,5864480763889609429817825084),(872413567,24377942685160323033219671553),(2147483647,2559822060871574197772073590),(8588877823,2559822060871574197772073590)]⟩ else 
  if s.den=7642663610591378771072225715452289982998491547544992506605472853361182648287960748245 then some ⟨24947720191,233301249369,233301249369,2917107112296104349143397471,[(73,14332630936301448447249012805),(1487,9583762551090481760166665290),(131071,9903595873011468038156846017),(1048447,9701237802654475790385464261),(872413567,24377942685160323033219671553),(2147483647,2917107112296104349143397471),(12717653887,26756693488531888126222796581)]⟩ else 
  if s.den=190667033270971501617607332200698515506038514303231046037985055974901158570332409941207254314795 then some ⟨24947720191,268126425537,268126425537,2538223274631924206834167561,[(73,7476533578674980965071130031),(131071,9903595873011468038156846017),(1048447,9890679721486565861540079216),(872413567,24377942685160323033219671553),(2147483647,2538223274631924206834167561),(12717653887,26756693488531888126222796581),(24947720191,2538223274631924206834167561)]⟩ else none
private def state6 : State := ⟨1048447,[13,73,127,191,1487,131071,524287,1048447],0,6453865214506225306358699948513554752903598571520,3228408152650812391226341670738095595635676548565⟩
private def pick6 (s : State) : Option Offer :=
  if s.den=756051795885441873176726132214182351094272652697727508423290654165 then some ⟨2147483647,18119716367,18119716367,37559348063600786435353655272,[(73,109049176893392020646799614756),(127,159704012702132058033561455671),(191,77148085581540647381976136681),(1487,37559348063600786435353655272),(131071,39926307779718119728967442202),(524287,69460439375452159700177133347),(1048447,79237910696394224121581550991),(109051903,37559348063600786435353655272),(2147483647,37559348063600786435353655272)]⟩ else none
private def state7 : State := ⟨97452031,[13,73,127,191,8191,131071,1048573,97452031],0,629017864202802105026185215687550219414367240326553272320,314652741086912099283446390752555115721528116855060944385⟩
private def state8 : State := ⟨99356671,[13,73,1487,8191,131071,1048573,99356671],0,641311631303268773605420930435982921668388792392451358720,320802435358381682721673792433726302144598676692719158785⟩
private def state9 : State := ⟨109051903,[73,127,191,1487,8191,131071,1048573,109051903],0,703890871575966847857143375187682289916279144521442263040,352106362972507497771747469378526728517519139350218069505⟩
private def state10 : State := ⟨111156223,[13,127,191,8191,131071,1048573,111156223],0,717473501356321151045492511643611969019512633497474826240,358900783256308569796240647042401345775266451428921096705⟩
private def state11 : State := ⟨194880271,[13,73,127,191,131071,1048573,194880271],0,1257882159591101572819698022875176720513447769901073694720,629228665884965131835343056563180657509824089216097964785⟩
private def pick11 (s : State) : Option Offer :=
  if s.den=245248505228032253550279632646658893751764749827698608663600548685 then some ⟨2147477503,8033064483,2147483646,84720437048915063081879311097,[(13,97512328648854066503663857965),(73,93098631237466334014387875719),(127,159704012702132058033561455671),(191,110380027172369952988685915587),(131071,97512328648854066503663857965),(1048573,102001832983818682056177350965),(389760541,84720437048915063081879311097)]⟩ else none
private def state12 : State := ⟨524287,[13,73,127,191,1487,8191,131071,524287],0,6155636917144412795254223336315730253578240,3079228757057640864274819490864197804596395⟩
private def pick12 (s : State) : Option Offer :=
  if s.den=3079228757057640864274819490864197804596395 then some ⟨4194271,82828201,82828201,8216582343034070327408767635356,[(13,32928987590739285667602331171477),(73,37792698209696097186208240249076),(127,20046351308215968035316343973381),(191,34723599413005218500716851988492),(1487,111737427056089467951688907747575),(8191,8216582343034070327408767635356),(131071,25108324745965611587079916438183),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=12915119878092908405442811420766469790082326253045 then some ⟨6947263,54987777,54987777,12376654794425985377200267886144,[(13,23100971337964388951948006165541),(73,17781839485836183171706410193153),(127,23100971337964388951948006165541),(191,32078650927433317545581252532377),(1487,42802967470971721120328990811774),(8191,12376654794425985377200267886144),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state13 : State := ⟨131071,[13,73,127,191,1487,8191,131071],0,11740945658005548086651274368888340480,5873173962081151858189921723911136085⟩
private def state14 : State := ⟨524287,[13,127,191,1487,8191,149503,524287],0,7021273358617845844586848492985129820487680,3512248604698129121862794503304851297240235⟩
private def pick14 (s : State) : Option Offer :=
  if s.den=3682406512849939383429681308606461428037632665045 then some ⟨2542591,37788119,37788119,18010018806225229864623566334793,[(13,25684618110118132550960776245927),(127,21809147951887517152441621125348),(191,35541244626371375689046094276798),(1487,111737427056089467951688907747575),(149503,21885488964455845263142721455372),(524287,40564901414425672137713545389419),(1048447,18010018806225229864623566334793)]⟩ else none
private def state15 : State := ⟨262111,[13,73,127,191,1487,262111],0,23479024874200059662539206141495214080,11744958841963918751684343393855786485⟩
private def state16 : State := ⟨8191,[13,73,127,191,1487,8191],0,89576306594890961354456133795840,44809103173708538564517869886635⟩
private def pick16 (s : State) : Option Offer :=
  if s.den=23492830275634128558375380449254204245 then some ⟨568033,4188365,4188365,162489356548886481222803937780862,[(13,179849171990773181932638215638740),(73,372652940288176909031393846034101),(127,179849171990773181932638215638740),(191,390012755730063609741228123891979),(1487,162489356548886481222803937780862),(8191,649117583396643152748686355676436),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=9117825851106637268919627281540498463731195 then some ⟨776221,10633561,10633561,64001582709863321132661882022734,[(13,106899149900356681015621881647466),(73,64001582709863321132661882022734),(1487,111737427056089467951688907747575),(8191,692015150587136512631646355301168),(388111,219191536772002877698810589137101),(524287,649039583206376793321535588270083)]⟩ else none
private def state17 : State := ⟨77323,[127,191,9343,77323],0,7900423096460382106114898820983685120,3952067652540387761460681615316968665⟩
private def state18 : State := ⟨24952831,[13,73,191,63487,131071,1048447,16777183,24952831],0,175684110168464120976584569646930600338821322173304376952034154250240,87882224748743924167160696790002780769574089925635932194675288643135⟩
private def state19 : State := ⟨524287,[13,73,191,1523,8191,63487,131071,524287],0,400264134900398297598610618220594044008671477760,200223797618871548468714292683337176549486519585⟩
private def pick19 (s : State) : Option Offer :=
  if s.den=209924039942113018377378094020966812741779492999334495 then some ⟨24952831,546025781,546025781,1246396704191293353832956130809,[(13,6240741530962723849848572240983),(73,17781839485836183171706410193153),(191,5456521156455496168320168710346),(1523,1335371408463614682427277724071),(63487,2249979600473382638026389613639),(131071,10141282475904666512092000695347),(524287,1246396704191293353832956130809),(1048447,1246396704191293353832956130809)]⟩ else 
  if s.den=209949268140612996192485152021844913226024728300802205 then some ⟨24952831,545598985,545598985,1247371700740749961121627113848,[(13,6240741530962723849848572240983),(73,17781839485836183171706410193153),(191,5456764905592860320142336456106),(1523,1335371408463614682427277724071),(8191,1247371700740749961121627113848),(63487,2250467098748110941670725105158),(131071,10141282475904666512092000695347),(1048573,1247371700740749961121627113848)]⟩ else 
  if s.den=2135249787691895311559372915705913610659029496975194235813185 then some ⟨4194271,76827145,76827145,8858388969704352894107274386723,[(73,17781839485836183171706410193153),(1523,27274050031274085020687000827704),(8191,8858388969704352894107274386723),(63487,8858388969704352894107274386723),(524287,40564901414425672137713545389419),(2542591,8858388969704352894107274386723),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=3521934034208139515999635343580966054295566299697053700827585 then some ⟨57110527,920508605,920508605,739335547919051693087376640943,[(13,6240741530962723849848572240983),(73,2592484882881824796993500951834),(191,1335371408463614682427277724071),(1523,1335371408463614682427277724071),(63487,1996449022337261807653599868706),(131071,10141282475904666512092000695347),(1048447,739335547919051693087376640943),(16777183,739335547919051693087376640943)]⟩ else 
  if s.den=5238199091512795930470609803207295334954270328078076766205345 then some ⟨38273023,751613937,751613937,905471147273147127561511961245,[(13,6240741530962723849848572240983),(73,6652810507264738897797904676273),(191,5263814701928342723035866227248),(63487,2294466952609543302323550410270),(131071,10141282475904666512092000695347),(524287,905471147273147127561511961245),(1048447,905471147273147127561511961245),(24952831,905471147273147127561511961245)]⟩ else 
  if s.den=5238828606486400330394725468410404427938659847110834585792355 then some ⟨38273023,750805481,750805481,906446144926154217735058349772,[(13,6344722035518418417957341092101),(73,6600332756160388068656747056451),(191,5316292453032693552177023847071),(8191,1010426649481848785843827200890),(63487,2294466952609543302323550410270),(131071,10141282475904666512092000695347),(1048573,906446144926154217735058349772),(24952831,906446144926154217735058349772)]⟩ else none
private def state20 : State := ⟨63487,[13,73,191,1523,8191,63487],0,5824609760026189871112155643940700160,2913667516507870452917798632391075105⟩
private def pick20 (s : State) : Option Offer :=
  if s.den=1527598001227361876148913891580419593575135 then some ⟨524287,4123859,4123859,165031038607740208122234347698003,[(13,165031038607740208122234347698003),(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(1523,165031038607740208122234347698003),(8191,649117583396643152748686355676436),(63487,165031038607740208122234347698003),(524287,649039583206376793321535588270083)]⟩ else none
private def state21 : State := ⟨507901,[13,191,1523,131071,149503,262111,507901],0,60779397532403087558191742042816229615437593378845024583680,30403665768792280127379970685933672713170910891420410694595⟩
private def state22 : State := ⟨16777183,[13,191,1523,149503,524221,4194271,8126431,16777183],0,18807765139623213578981613768247605731448788371802637679512400280998742238830411120640,9408183232726821195204160399048201354666901899884959668962292843031463749431434543395⟩
private def state23 : State := ⟨8126431,[13,191,1523,149503,524221,524287,4194271,8126431],0,1121032298365638332331672214374450785748596926147000454874453321904244612136960,560772522581819677069992048071967824077909974510319144099596031290322323445565⟩
private def state24 : State := ⟨524287,[13,191,1523,131071,149503,253951,524221,524287],0,32889829985007403401090984175764321702984589300026942765127434240,16452442647570184307719618586195252365743598847661305606732653565⟩
private def pick24 (s : State) : Option Offer :=
  if s.den=16452442647570184307719618586195252365743598847661305606732653565 then some ⟨8126431,477983689,477983689,1423824179577552335529067007271,[(13,32039492364522409468688072635065),(191,1423824179577552335529067007271),(1523,27274050031274085020687000827704),(131071,17886827200278644960477599258184),(149503,19477030288763259505982968838516),(253951,20936764613160060689822747378833),(524221,1423824179577552335529067007271),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=69006003075866844506523472367139747335319770082379231928456173600726115 then some ⟨16777183,303387873,303387873,2243216668854384060785281338070,[(13,6240741530962723849848572240983),(191,2243216668854384060785281338070),(1523,27274050031274085020687000827704),(149503,2243216668854384060785281338070),(253951,20936764613160060689822747378833),(524221,2243216668854384060785281338070),(524287,2243216668854384060785281338070),(4194271,20282570392060316055143472046468)]⟩ else none
private def state25 : State := ⟨253951,[13,191,1523,8191,131071,149503,253951],0,456551278870766808198415236407865081447390904320,228381875115581507450286220785793904428910458145⟩
private def pick25 (s : State) : Option Offer :=
  if s.den=119737648158722881796588211837121528771320177369467615 then some ⟨524287,12851717,12851717,52955160298182486194393263940028,[(13,141814842705462317745232206713558),(191,133832968320074594591882532154917),(1523,52955160298182486194393263940028),(8191,657099457782030875902036030235077),(131071,162260592151167408613834878265715),(149503,52955160298182486194393263940028),(253951,83747073910914993044516376177921),(524287,649039583206376793321535588270083)]⟩ else none
private def state26 : State := ⟨262111,[13,31,191,1523,131071,149503,262111],0,471221210336498352564669758243047238172325969920,235720283316152267560678916863431237064497281345⟩
private def state27 : State := ⟨253951,[13,1523,8191,131071,223087,253951],0,681260111439972346608572735577361176222278615040,340789331143252856147114119023968781611956598705⟩
private def state28 : State := ⟨262111,[13,73,191,1523,131071,253951,262111],0,800430549064736927644096575645724075799567400960,400402678664777191757369227482961720392006508865⟩
private def state29 : State := ⟨131071,[13,31,73,191,1523,8191,131071],0,12025000794892779088747676168135639040,6015362437289572481522024738074418465⟩
private def pick29 (s : State) : Option Offer :=
  if s.den=6015362437289572481522024738074418465 then some ⟨316783,1919121,524286,354623149786739307696986909560959,[(13,412292561048557402220382105153704),(31,412292561048557402220382105153704),(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(1523,354623149786739307696986909560959),(8191,649117583396643152748686355676436),(131071,354623149786739307696986909560959)]⟩ else 
  if s.den=1527607306312124221254999704258736643605215 then some ⟨507901,4858001,524286,140091517857216770216134005502168,[(13,144944117474033405557357943387183),(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(1523,140091517857216770216134005502168),(8191,653970183013459788089910293561451),(131071,162260592151167408613834878265715),(253951,140091517857216770216134005502168)]⟩ else 
  if s.den=1576692663800407132704219426121423898279615 then some ⟨524221,2409075,524286,282500434333458662319250838958329,[(13,412292561048557402220382105153704),(31,412292561048557402220382105153704),(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(1523,282500434333458662319250838958329),(131071,282500434333458662319250838958329),(262111,282500434333458662319250838958329)]⟩ else 
  if s.den=471499022089784571813413657899049536214939800865 then some ⟨524287,3936011,3936011,172907223542280986238795881125215,[(13,412292561048557402220382105153704),(31,412292561048557402220382105153704),(191,172907223542280986238795881125215),(1523,172907223542280986238795881125215),(8191,649117583396643152748686355676436),(131071,172907223542280986238795881125215),(149503,172907223542280986238795881125215),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=406780273556139411164785652329959008076642538317826205 then some ⟨524287,3654729,3654729,186214828470695618451258414745262,[(13,186214828470695618451258414745262),(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(1523,186214828470695618451258414745262),(8191,649117583396643152748686355676436),(131071,186214828470695618451258414745262),(507901,186214828470695618451258414745262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=128861075397934511087014293302041404455543053215935938698515 then some ⟨524287,9244957,9244957,73614699759217584995446621857034,[(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(316783,73614699759217584995446621857034),(507901,73614699759217584995446621857034),(524287,649039583206376793321535588270083)]⟩ else none
private def state30 : State := ⟨149503,[13,31,191,1523,8191,149503],0,13716016531674576148102818129279713280,6861279233866400307504995494169875745⟩
private def pick30 (s : State) : Option Offer :=
  if s.den=1742428722719606224491201110739934115318495 then some ⟨316783,4060525,524286,167605108660056748062565607861924,[(13,167605108660056748062565607861924),(191,167605108660056748062565607861924),(1523,167605108660056748062565607861924),(8191,649117583396643152748686355676436),(149503,167605108660056748062565607861924),(253951,1339958129241734449550598966063274)]⟩ else none
private def state31 : State := ⟨223087,[13,31,1523,8191,223087],0,20466868418358156595997173927284572160,10238337695200455144046386559519709105⟩
private def state32 : State := ⟨1523,[13,31,73,191,1523],0,11199154700052718714575912960,5602969530630220321840332065⟩
private def pick32 (s : State) : Option Offer :=
  if s.den=45893923425392134656194159944415 then some ⟨253951,2425361,524286,280603478757132207092778854308096,[(13,1232282732937518234171739053733674),(31,504546086663186104964101846121959),(73,381332848009120259386310984963040),(191,473586373623748962130030725931295),(1523,1008340125031464336300416061919811),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=3054853313584066588012369078460999919066815 then some ⟨316783,10303141,524286,66054102709249240297376228750392,[(13,133832968320074594591882532154917),(73,347443415203707582239057833260777),(191,415222280814532936533564136665302),(1523,66054102709249240297376228750392),(253951,1339958129241734449550598966063274),(262111,1298242596318104854692207880018955)]⟩ else none
private def state33 : State := ⟨24571,[31,73,127,191,1663,24571],0,1846057875706167040724003197110190080,923451208266697253636906720946183545⟩
private def state34 : State := ⟨1048573,[191,1663,6143,63487,74167,131071,1048573],0,25491297931174955650326469653769541053960249800227700080640,12751492295292686029771868709216587835925301712487209166055⟩
private def state35 : State := ⟨131071,[73,127,191,1663,6143,63487,131071],0,625181874397479424518007057594566353879040,312739358023110499912991811205548773093915⟩
private def pick35 (s : State) : Option Offer :=
  if s.den=24513286275618848520452472937580935235712664602188315 then some ⟨524287,4465923,4465923,152390610819281238598773246843606,[(127,177680806851267198914557582207605),(191,231465344071818004397121599255229),(1663,304188858380604942661782334428776),(6143,432762391750938840960004740452178),(63487,152390610819281238598773246843606),(131071,162260592151167408613834878265715),(149503,152390610819281238598773246843606),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=7384870381187151960691056679908385421520232262653533279337015265 then some ⟨776221,14140173,14140173,48129873223041678975692108919993,[(1663,199823929096082216547649646653154),(6143,432762391750938840960004740452178),(63487,48129873223041678975692108919993),(131071,162260592151167408613834878265715),(149503,48129873223041678975692108919993),(524287,649039583206376793321535588270083),(776221,48129873223041678975692108919993)]⟩ else none
private def state36 : State := ⟨6143,[31,73,127,191,1663,6143],0,75128515208618225652124499312640,37582972132460919524516980218395⟩
private def pick36 (s : State) : Option Offer :=
  if s.den=4926037740373785182997965114205251045 then some ⟨223087,1080969,524286,629587651303485046219409821061970,[(31,2679916258483468899101197932126547),(73,1401515539469095304137525360515694),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(1663,1401515539469095304137525360515694),(6143,629587651303485046219409821061970),(131071,629587651303485046219409821061970)]⟩ else 
  if s.den=736457420299102006213744778469027646980635 then some ⟨149503,1352629,524286,503142202216481331486127544850463,[(31,2679916258483468899101197932126547),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(1663,503142202216481331486127544850463),(6143,503142202216481331486127544850463),(131071,503142202216481331486127544850463),(149503,503142202216481331486127544850463)]⟩ else 
  if s.den=23194939966500036447046863661681935854056393805 then some ⟨524287,15725145,15725145,43278757292341465018398826520426,[(191,189554515324341097764826556775638),(1663,346099687128081849294077376908366),(6143,432762391750938840960004740452178),(63487,43278757292341465018398826520426),(74167,43278757292341465018398826520426),(131071,162260592151167408613834878265715)]⟩ else none
private def state37 : State := ⟨7873,[73,191,1663,7873],1,96282866007919907028780649021440,48167139768657792514491646631845⟩
private def state38 : State := ⟨262111,[127,191,1663,13577,262111],0,356505513689853705915995306052463330590720,178335004846121909680404359932539315263405⟩
private def state39 : State := ⟨524287,[1663,8191,13577,388111,524287],0,276761920272488765809732673828302977840300687360,138444718216765041032146953246303633576850327235⟩
private def pick39 (s : State) : Option Offer :=
  if s.den=145151949480212656975031376690227305712747995038554045 then some ⟨2096893,11021939,11021939,61746370928189398156417778656146,[(1663,199823929096082216547649646653154),(13577,195805960175583384956382786499316),(388111,219191536772002877698810589137101),(524287,61746370928189398156417778656146),(1048447,61746370928189398156417778656146)]⟩ else 
  if s.den=145169393514707969370201427206336339970578678179785655 then some ⟨1048573,11021441,11021441,61749160916605816510449878093395,[(1663,199823929096082216547649646653154),(8191,61749160916605816510449878093395),(13577,195805960175583384956382786499316),(388111,219191536772002877698810589137101),(1048573,61749160916605816510449878093395)]⟩ else 
  if s.den=304368106801411558922344468562100805757921281560378707082185 then some ⟨2096893,81415333,81415333,8359171531508406738651418583077,[(1663,199823929096082216547649646653154),(13577,195805960175583384956382786499316),(388111,219191536772002877698810589137101),(524287,40564901414425672137713545389419),(2096893,8359171531508406738651418583077)]⟩ else none
private def state40 : State := ⟨13577,[127,191,1663,8191,13577],0,1360126639336824357206061935556034560,680379704957525283869827515566074355⟩
private def pick40 (s : State) : Option Offer :=
  if s.den=392162075082424941221144403921047629758325075562304935 then some ⟨1048573,15372477,15372477,44271637800588475554508828659398,[(127,126660162340750966748231048735078),(191,151895535307213506791826123426861),(1663,383758667145209440267077810257143),(13577,195805960175583384956382786499316),(1048447,324558791698321576374343177838218),(1048573,44271637800588475554508828659398)]⟩ else none
private def state41 : State := ⟨48767,[31,73,191,1663,16381,48767],0,80028634977660487231694925088224203243520,40032617110622524374178308088372664369105⟩
private def state42 : State := ⟨223087,[127,1663,16381,63487,223087],1,23242258129838782405958008646321662683418460160,11626446879125315145984400714368747068294728735⟩
private def state43 : State := ⟨3104887,[73,1663,16381,63487,524287,3104887],1,65822600683185765920330409792247176744218434434094816296960,32926349861454976530003958267890270927521016051994743363895⟩
private def state44 : State := ⟨3145721,[73,1663,16381,63487,388111,3145721],0,66688268003970672675611364194936298289077191191724021514240,33359381585392966064446333024817344706068961007629893161785⟩
private def pick44 (s : State) : Option Offer :=
  if s.den=33359381585392966064446333024817344706068961007629893161785 then some ⟨153064063,6009556261,2147483646,113247085855325671095626541946,[(73,1798872885225256487987583965082),(1663,1285972233967921788270688705720),(16381,113247085855325671095626541946),(63487,143404182725064526255442401179),(388111,3424865590419485882852904942593),(3145721,3380409156411872865108343529792)]⟩ else none
private def state45 : State := ⟨524287,[73,1663,16381,63487,388111,524287],1,21199669902162579107629779171502217388910142470225920,10604685407699209835979202550009153610911126895115585⟩
private def pick45 (s : State) : Option Offer :=
  if s.den=177916747742399252373623065375570221805366772655575975697055 then some ⟨16777183,248073637,248073637,18243722955945202710750994993657,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(63487,2743398057415818541519384483663),(388111,18288180229488179416264722851613),(16777183,3380408316876509177339177084637)]⟩ else none
private def state46 : State := ⟨524287,[73,127,191,1663,16381,63487,524287],1,54622557154024042306421288626742325382647644160,27323846548279254738925726274208032266313314735⟩
private def pick46 (s : State) : Option Offer :=
  if s.den=27323846548279254738925726274208032266313314735 then some ⟨1270531,13668599,13668599,108173126317961695085187050160780,[(73,87314573707576507357199517905215),(127,126660162340750966748231048735078),(191,49790379675479317735983710902891),(1663,276134769638584409029760515489680),(16381,49790379675479317735983710902891),(63487,49790379675479317735983710902891),(524287,108173126317961695085187050160780)]⟩ else none
private def state47 : State := ⟨63487,[73,127,191,1663,16381,63487],1,104184259708450398075907304051861429944320,52116200760803252300602010490834280205905⟩
private def state48 : State := ⟨445001,[191,1663,16381,253951,445001],0,13754367766925693892392125361058271541944668735406080,6880334766736564574432224919459224396087905417509855⟩
private def state49 : State := ⟨890003,[191,1663,16381,253951,524287,890003],0,14422499935571876398908965242597038140366172963897165742080,7214548253902695319024345434490934637455176863444561720155⟩
private def state50 : State := ⟨65011447,[191,1663,16381,74167,6291437,65011447],0,56479044141882952220714384008515646374615481801515139647749175719773879287152640,28252434680280197500389319416332167643390333052851723886874841534930868042821945⟩
private def pick50 (s : State) : Option Offer :=
  if s.den=31135691184061040168170623116351255598026999387953036707701074218549526193820610707546131813785773912957545 then some ⟨2403328933,86718712773,86718712773,7847957056550910514133274806,[(191,7847957056550910514133274806),(16381,7847957056550910514133274806),(6291437,105637869074868253387700709320),(246679441,86215729416814825095261341755),(2080366303,7847957056550910514133274806),(2147483647,7847957056550910514133274806)]⟩ else none
private def state51 : State := ⟨81314047,[16381,74167,6291437,8126431,81314047],0,70642015331625734397684481901693278360089891687253736265707842200932484529520640,35337158415451573516213839038494966084457722979235311593177791407856538645952945⟩
private def state52 : State := ⟨6291437,[191,1663,16381,74167,253951,6291437],0,106904895475143673961095705845493540413166392560461008712488714240,53476896438814239931764187895118577209602050675262424514002442385⟩
private def state53 : State := ⟨1048573,[191,1663,16381,74167,253951,1048573],1,16992124133646977679998707107261255759520540862114672148480,8499949445383342459244873292877060870132221092774579879605⟩
private def pick53 (s : State) : Option Offer :=
  if s.den=8499949445383342459244873292877060870132221092774579879605 then some ⟨12189647,118764261,118764261,5730383266072584975094058092641,[(191,6005309422544109076742418092491),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(74167,6005309422544109076742418092491),(253951,20936764613160060689822747378833),(1048573,5730383266072584975094058092641)]⟩ else 
  if s.den=69074252671396001044423774918308226643929455587177221945598339755 then some ⟨16252861,1199558269,1199558269,4120894201409004182800604034940,[(191,6388796892312599838358731009036),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(74167,5621821952775618315126105175945),(1048573,567346123510301046431908856996),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=1122654227347077880930874438842549962800281935464064770647959377868789055 then some ⟨33548287,303698371,303698371,2987015831661379179775218768173,[(191,6604197492770603650728382330800),(1663,12488988692968542870679660711749),(16381,2240923227875584906995596676624),(74167,5406421352317614502756453854181),(1048573,2240923227875584906995596676624),(16252861,2240923227875584906995596676624)]⟩ else none
private def state54 : State := ⟨1270531,[16381,74167,253951,524287,1270531],1,20588949811621079528697180493129581510370419085943651696640,10299186865189494177407627422861722573812181886453284367435⟩
private def pick54 (s : State) : Option Offer :=
  if s.den=10299186865189494177407627422861722573812181886453284367435 then some ⟨8126431,136249693,136249693,20090984032618303160504371620171,[(16381,20286125313283573620623992977273),(74167,4994981778358039507118369909748),(253951,35740393994428333544675517513899),(524287,40564901414425672137713545389419),(1270531,17031554348105542660752968325755)]⟩ else 
  if s.den=73330529754942019417461806887225573438942523209185864747952590485 then some ⟨8126431,170069537,170069537,4001685109790573057929529230527,[(16381,20286125313283573620623992977273),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(1270531,16739181475113551862219736750398),(7120031,4001685109790573057929529230527)]⟩ else 
  if s.den=83695631416068726357604843125593611037227103059712450135339174485 then some ⟨16252861,92306633,92306633,7372869226438764448560800770012,[(16381,20286125313283573620623992977273),(74167,7372869226438764448560800770012),(524287,40564901414425672137713545389419),(1270531,16739181475113551862219736750398),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=1360293463712598175937187808247078502676117931462181152019098790759451585 then some ⟨16252861,224448757,224448757,4305944187249677677272239234403,[(16381,20286125313283573620623992977273),(74167,3032160850157334250359645408344),(524287,40564901414425672137713545389419),(1270531,18012964812205895289132330576457),(16252861,3032160850157334250359645408344)]⟩ else none
private def state55 : State := ⟨253951,[191,1663,16381,74167,253951],1,30908552696225396497975571707673834144441303040,15461391697404195888171543253743754274907034855⟩
private def pick55 (s : State) : Option Offer :=
  if s.den=27608305115546396449815846958644205109130534201106454170855 then some ⟨3405823,37376079,37376079,58896944012140175223624541675694,[(191,32074895825818403395839083791893),(16381,20286125313283573620623992977273),(74167,36687587772399626845573090197141),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(3405823,18208564195347428683644135460639)]⟩ else none
private def state56 : State := ⟨74167,[31,191,1663,16381,74167],1,121710215695191990998202698571674309099520,60883366072211552182001816310011593870105⟩
private def pick56 (s : State) : Option Offer :=
  if s.den=33470824865361201409897473500309354442913085960577355 then some ⟨1048573,8488821,8488821,230938924260778921454777398834645,[(31,135686824975262924934517751072435),(191,232025530059786841212852237884883),(1663,327653126051770689033553573312932),(16381,80171879444963785539446433711294),(74167,175423978730479782059706081473504),(1048573,80171879444963785539446433711294)]⟩ else none
private def state57 : State := ⟨4194271,[31,73,127,191,16381,79823,4194271],0,72012927779434153846742196000082990876033322047242240,36022934574118524817886331554562386329521368243760545⟩
private def pick57 (s : State) : Option Offer :=
  if s.den=36022934574118524817886331554562386329521368243760545 then some ⟨33548287,380108213,380108213,1790449957580571738203271116543,[(31,2617085130276399994971479926596),(73,17781839485836183171706410193153),(127,5712324436362554411359957977910),(191,6559172546254091824671800569228),(16381,4510604553047452382850127742976),(79823,2081524128252304315312270260403),(4194271,20282570392060316055143472046468)]⟩ else none
private def state58 : State := ⟨253951,[73,127,191,16381,79823,253951],0,33265617387869378304044898554543147135501598720,16640482552373631512418152239454038824354554495⟩
private def state59 : State := ⟨524287,[73,127,191,1663,16381,95231,131071,524287],0,10739231716938358909780876714326555108831588023009280,5372074041884294196526160033232928430737845420429905⟩
private def pick59 (s : State) : Option Offer :=
  if s.den=5372074041884294196526160033232928430737845420429905 then some ⟨6758431,73072507,73072507,9313553917643429517571488478746,[(73,17781839485836183171706410193153),(127,9807271124107563643841092329421),(191,9354008520503973349545624181703),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(95231,9354008520503973349545624181703),(131071,10634999682368800638361604546022),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=18296333329552492513295315942865472006760860903344840336815 then some ⟨16777183,315225113,315225113,2158980061470790643912781196667,[(73,17781839485836183171706410193153),(127,8006656383467126090735327079003),(191,11554104762895623939925133867983),(16381,20286125313283573620623992977273),(95231,7153912278112322759166114495422),(131071,12435614423009238191467369796440),(524287,2158980061470790643912781196667),(3405823,2158980061470790643912781196667)]⟩ else 
  if s.den=22531934363728080503957973768747907962119253649391958074255 then some ⟨16777183,258915441,258915441,2628521231539361636321833794624,[(73,17781839485836183171706410193153),(127,5509632279167226805723136408187),(191,11507513838291870461604001759749),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(95231,7200503202716076237487246603656),(524287,2628521231539361636321833794624),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=36306791738966112310922492279562453727080007362641503279055 then some ⟨6758431,90126571,90126571,7551210772701836475358074089644,[(73,17781839485836183171706410193153),(191,9354008520503973349545624181703),(16381,20286125313283573620623992977273),(95231,9354008520503973349545624181703),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(6758431,7551210772701836475358074089644)]⟩ else 
  if s.den=306960932498901475001685448616271568238804200612961698436526892145 then some ⟨33548287,411984337,411984337,1651918951088368504957869830046,[(73,17781839485836183171706410193153),(127,5712324436362554411359957977910),(191,11807635318086835009402589551294),(16381,4510604553047452382850127742976),(95231,6900381722921111689688658812112),(131071,10141282475904666512092000695347),(3405823,1651918951088368504957869830046),(16777183,1651918951088368504957869830046)]⟩ else 
  if s.den=350127326305847363864144606212562265077296934691736293503852450705 then some ⟨16777183,156262741,156262741,4355259158303622275042194574480,[(127,7706226412638350583607869520270),(191,9354008520503973349545624181703),(16381,20286125313283573620623992977273),(95231,9354008520503973349545624181703),(131071,12736044393838013698594827355174),(3884767,4355259158303622275042194574480),(16777183,4355259158303622275042194574480)]⟩ else 
  if s.den=378022386164254568853635150227483332747631786299266719340103723665 then some ⟨33548287,962400433,962400433,707153395308039025920460298529,[(73,17781839485836183171706410193153),(127,6032561061506206817389477537725),(191,12567349831941471868740363320040),(1663,12488988692968542870679660711749),(16381,4190367927903799976820608183161),(95231,6140667209066474830350885043365),(4194271,20282570392060316055143472046468),(16777183,707153395308039025920460298529)]⟩ else 
  if s.den=12682003503463241416963013013119726134734049737090467789970250331282111855 then some ⟨33554167,182175351,182175351,3735767380746679208685862308912,[(73,17781839485836183171706410193153),(127,3735767380746679208685862308912),(191,10577537280270826430176456987097),(1663,12488988692968542870679660711749),(95231,8130479760737120268914791376308),(4194271,3735767380746679208685862308912),(16777183,3735767380746679208685862308912),(33548287,3735767380746679208685862308912)]⟩ else 
  if s.den=425534063449790680866093571465392481719130805464639650332782704647645305295349785 then some ⟨33554167,421571561,421571561,1614351623310465496335387801132,[(73,17781839485836183171706410193153),(127,3424856800463808453558020890111),(191,12394912245492154584092142004055),(1663,12488988692968542870679660711749),(95231,6313104795515792114999106359351),(16777183,1614351623310465496335387801132),(33548287,1614351623310465496335387801132),(33554167,1614351623310465496335387801132)]⟩ else none
private def state60 : State := ⟨95231,[73,127,191,1663,16381,95231],0,156276389562675597113860956077792144916480,78174711589019082959324429584838460445265⟩
private def state61 : State := ⟨12484543,[31,16381,149503,1270531,4194271,12484543],0,417333283853817730569277523082082240188763591618858437145596643025879040,208762061455949200156285475656278165112516611613924965773845774534710035⟩
private def state62 : State := ⟨195071,[31,191,1663,16381,131071,149503,195071],0,6272896751999466069340883821731444834550003311575040,3137886087050971973037353267878101475921511655793745⟩
private def state63 : State := ⟨67108351,[127,191,149503,507901,3405823,33548287,67108351],1,31803425606000085678873880896750640240701642471863723814761417699185889346846720,15908984164650025225320731375855390470429744771795142807887054095834188310372595⟩
private def state64 : State := ⟨3405823,[127,191,16381,131071,149503,507901,3405823],1,14126252496998371509906985886960750925873940359133066672440606720,7066356313700245813473925655364830601519010367866726540328776435⟩
private def pick64 (s : State) : Option Offer :=
  if s.den=7066356313700245813473925655364830601519010367866726540328776435 then some ⟨75090503,602296613,602296613,2715903177813467542274366814337,[(127,4302614147897564433092762025905),(191,2547099453030052474023279754317),(16381,1129949462030059476570141719963),(131071,1129949462030059476570141719963),(149503,3211416090867904587116200334650),(507901,2389951243843134390797790471238),(3405823,1129949462030059476570141719963)]⟩ else none
private def state65 : State := ⟨12189623,[127,191,1663,16381,149503,4194271,12189623],0,212056536571688287257195752060191632491035212086594141148147600945315840,106076753630186400738794962979152181402683795311995742811926335312684885⟩
private def state66 : State := ⟨24379247,[127,191,1663,16381,149503,4194271,24379247],0,424113073143376574514391504120383264982070424173188282296295201890631680,212153515962590550967168130205881419056588928862573213048543558270240765⟩
private def state67 : State := ⟨4194271,[127,191,1663,16381,149503,507901,4194271],1,17396478888248586441812787011329605613022617603840294101618524160,8702217749489578204247577056251221338238581727424690887644870995⟩
private def pick67 (s : State) : Option Offer :=
  if s.den=8702217749489578204247577056251221338238581727424690887644870995 then some ⟨33554167,1973574265,1973574265,5121927179447968120776765245123,[(127,8506149110533053047224495805005),(191,4720118537447772938734213405071),(1663,12488988692968542870679660711749),(16381,3218884126394714873540871493814),(149503,2685976068689825803512318724313),(507901,1993001514435558850852416506205),(4194271,344838674637803369880661275680)]⟩ else 
  if s.den=291944498596370473105042334137731117555752014264599300784994886218235565 then some ⟨49938431,2614407661,2147483646,3293144423544005080657581406396,[(127,4553603438501236742844151126471),(191,4325533467591598535725165712853),(1663,12488988692968542870679660711749),(149503,2634174845137367048732985742591),(507901,1924471283843495852319984487892),(4194271,260313165385066138286055617118),(33548287,260313165385066138286055617118)]⟩ else 
  if s.den=291995667636737471824883309890821874737220857125156557967414238059686165 then some ⟨54493183,871419637,871419637,3388078947828659806516226825817,[(127,6827944744507094602348456121558),(191,4694017883900804288047878951296),(1663,3875745173338292476517292448103),(16381,3394984244902912191861629599328),(149503,2739419433863072431945217232983),(507901,2096758624511319869834432544370),(33554167,1274849955556229969803886012872)]⟩ else 
  if s.den=9795954460633880448435599021727230919562334897220747126622949506312674593349355 then some ⟨81314047,1290396641,1290396641,3242539828708444179550507889368,[(127,4484617035839560771257328148129),(191,2365096565088056135858713632093),(1663,1918942960325291340881148155445),(149503,2684779439972927949840059259618),(507901,1976335587559938213423316432989),(33548287,527407397243741683706652809602),(33554167,1122799358317526258252793556154)]⟩ else 
  if s.den=15911773351735912575110710159526266440458453078738010216968412111392043111913195 then some ⟨66572383,544563671,544563671,3613698011933893829661605624170,[(127,4283270748183949056518417008992),(191,3383130768442833624411917402671),(16381,2066431095577716517106070563620),(149503,3130309172446644073543254156259),(507901,2308844325421873877224844292848),(33554167,1574170853563592797583562645740),(54493183,1249743179878550743291777932178)]⟩ else 
  if s.den=533812739082988343276723161205602970582968595461536364567788559447256231834836984946965 then some ⟨99356671,1832948573,1832948573,3018284500725084714851500701023,[(127,3187845479809188608216757878236),(191,371295050972429506851608331984),(149503,2909034767956287414539066447964),(507901,2087569920931517218220656584552),(33548287,371295050972429506851608331984),(33554167,1092028128997639067616262219193),(54493183,1013457886465217609108802714404)]⟩ else 
  if s.den=796548701421843004576473375325882076173144919262348001229333467434935618579315339889685 then some ⟨129006853,724368753,724368753,2255652255735797569690535608314,[(127,1969095746645201080950661975357),(149503,2511397539764396022872916410890),(507901,1233815204564925444449375737309),(33548287,939528011145280485237536488358),(33554167,1419063269196957668556441923830),(81314047,4184791972114368327747147244792)]⟩ else none
private def state68 : State := ⟨16777183,[127,191,1663,16381,131071,149503,3047411,16777183],0,218899615516725995392600968953944409187343509206776647933509692356034560,109499857097426326731350246170004029775768166361631854269804719912432195⟩
private def state69 : State := ⟨33548287,[127,191,1663,131071,149503,3145721,32505727,33548287],0,14687414688888785021035300751091971550813692003599189073095976019903291913666560,7347065551969249090982368248641833239452269081738865760807017432818667447850935⟩
private def state70 : State := ⟨32505727,[127,191,1663,16381,131071,149503,3145721,32505727],0,437799231033451990785201937907888818374687018413553295867019384712069120,218999722756910035107973418989823034465284891647041941688617884806418505⟩
private def pick70 (s : State) : Option Offer :=
  if s.den=218999722756910035107973418989823034465284891647041941688617884806418505 then some ⟨67108351,548647565,548647565,1240440634857965562877781504168,[(127,3883391376806411380745902785111),(191,4964995911084361174835082091309),(1663,3404588033144375480659212398276),(16381,1240440634857965562877781504168),(131071,1240440634857965562877781504168),(149503,2157509787543171417253545294169),(3145721,3380409156411872865108343529792),(32505727,1240440634857965562877781504168)]⟩ else none
private def state71 : State := ⟨3145721,[127,191,1663,16381,131071,149503,253951,3145721],0,13468371821527947037063804198075145967341110416402712034845655040,6737265798021069798191974570814030231204639466978909337687413815⟩
private def pick71 (s : State) : Option Offer :=
  if s.den=6737265798021069798191974570814030231204639466978909337687413815 then some ⟨66572383,385838365,385838365,1763859676944973906176357591770,[(127,3663050283593720776425736690788),(191,4896193792308829440004120993624),(1663,3473390151919907215490173495960),(16381,1763859676944973906176357591770),(131071,10141282475904666512092000695347),(149503,2240246643204798551911789193124),(253951,1763859676944973906176357591770),(3145721,3380409156411872865108343529792)]⟩ else 
  if s.den=226023726587294881636776443998370909823129600569735473407717274953384905 then some ⟨67108351,541546233,541546233,1256706615927798221664943637165,[(127,3879324881538953216049112251862),(191,4967029158718090257183477357933),(1663,3402554785510646398310817131651),(131071,1256706615927798221664943637165),(149503,2165642778078087746647126360668),(253951,1256706615927798221664943637165),(3145721,3380409156411872865108343529792),(33548287,1256706615927798221664943637165)]⟩ else none
private def state72 : State := ⟨266286891007,[127,191,16381,131071,524287,3405823,2147483647,14696742847,266286891007],0,228696088234840185348969304575022160286314164738002285175676757311584911378612833382882109253196490813797826560,114400329459986653040611177585603020567623924826294079121764509631532911432547477719499463275590962151691996495⟩
private def state73 : State := ⟨14696742847,[127,191,16381,131071,524287,3405823,8126431,2147483647,14696742847],0,858833446021830334039217356376391887181945541737338924587835027578891336254257077539908085948088320,429613072680244561989532806748929638148734168664926655894262639614028438806059283811522844693508785⟩
private def state74 : State := ⟨229636607,[127,191,16381,131071,524287,3405823,8126431,229636607],0,27211844977738792011532629785113323030712846959063810976384930618165109540782080,13612143768475199730284962846399515765115359495640037076684963470547993316234865⟩
private def state75 : State := ⟨1307836031,[127,191,16381,131071,149503,524287,260045791,1307836031],0,40301387085326147308684654504785628761235454867195595391770445586934600004680247872061440,20159907399998347085182767148924464914230170986481607558110777464426076180074870799066095⟩
private def pick75 (s : State) : Option Offer :=
  if s.den=86569628078038749538976464790479175203882616618505291767088642196498830083549840479630024417735595 then some ⟨29240394751,727358290905,727358290905,935666427882603509878182647,[(127,935666427882603509878182647),(191,935666427882603509878182647),(149503,935666427882603509878182647),(524287,935666427882603509878182647),(260045791,5111515132367140404474441975),(1307836031,935666427882603509878182647),(4294148101,4952704804921724337324741175)]⟩ else none
private def state76 : State := ⟨8321465311,[127,191,16381,131071,149503,524287,2147483647,2615672063,8321465311],0,1440388556218521409574115632824930578583533479096549048434622479668673148432065375949344758209218316473466880,720523585106222907447994964101006854904435104763699839363354121371412976738596389964251436486332804693922895⟩
private def state77 : State := ⟨8321465311,[127,191,16381,131071,149503,3405823,2147483647,3221219327,8321465311],0,1773849069606118542887012890069470734688972426705891435830089622386247644629805506065004823203640220854517760,887330078848456385200002660180889220736250642702261292830894019953715897438542210023701876536534389645381455⟩
private def state78 : State := ⟨3221219327,[127,191,16381,131071,149503,3405823,260045791,2147483647,3221219327],0,213165470635097510442763339379220948279183600916498230766174180068041320056133583275460131270164480,106631470021933542757035072879953416263931673643945001218415103713903578566337691246995558921525905⟩
private def pick78 (s : State) : Option Offer :=
  if s.den=454400717952066491235989743312775942907911837019425310256704795439907781644322536281669384892064899154716015 then some ⟨68718952447,2429302492637,2429302492637,280148205464164369714924951,[(191,596080885331475396566610140),(16381,280148205464164369714924951),(131071,618974742046327996080654355),(149503,858594956977041684195213584),(3405823,280148205464164369714924951),(260045791,5111515132367140404474441975),(2147483647,280148205464164369714924951),(3221219327,3301179735651849592286261849),(4261412863,280148205464164369714924951)]⟩ else 
  if s.den=457891324501524350978324462597848563418224711171898177130499903842777099197743299393010301298304072978056405 then some ⟨133143444991,2104527420185,2104527420185,323381262374833487979645816,[(127,384134839492481002197641401),(191,617697413786809955698970573),(149503,836978428521707125062853152),(3405823,384134839492481002197641401),(260045791,1277878783077388461653858406),(2147483647,323381262374833487979645816),(3221219327,3301179735651849592286261849),(4294148101,4952704804921724337324741175)]⟩ else none
private def state79 : State := ⟨2147483647,[127,191,16381,131071,149503,524287,3405823,260045791,2147483647],1,66175397863221038776395712530389035427761968562389748198535017627971130830161709272924160,33102828214197394438095358192898802343467894399587091890814022709327789453666621207068015⟩
private def pick79 (s : State) : Option Offer :=
  if s.den=275464036680435695523194860112327030234613590688375157892778289528037436066998430133193434840127665 then some ⟨8522760703,208171308261,208171308261,13888892772532243346957964003,[(127,23854669254714570654868952867),(191,15867517918813660681936020688),(16381,19966657584936501376999259593),(131071,13791607542789537316026539291),(149503,11295307229393147213655282342),(524287,3269253287242648343048399338),(3405823,3953452306885092533459444410),(2147483647,3269253287242648343048399338),(8321465311,40892121068150972495416748596)]⟩ else 
  if s.den=605753220133620206720794488484712318465638596614687049575797084448535428821202486410337556702514648942431445 then some ⟨29240394751,773349128885,773349128885,15436268499953059607146368057,[(191,3111597376458475725106080104),(149503,880022629395215274506630978),(524287,880022629395215274506630978),(3405823,3247931509890893081624404662),(260045791,5111515132367140404474441975),(2147483647,1582419653115592157058978801),(4261412863,880022629395215274506630978),(4294148101,4952704804921724337324741175)]⟩ else 
  if s.den=1173865989203912493346894091738156031504372263194058922413941377801916929201447239970397306494872380193154895 then some ⟨16642930621,423850983673,423850983673,14997948415503374899156630790,[(191,12387105180881145396820414744),(16381,1628527122934466902784128846),(131071,9903595873011468038156846017),(149503,10887708297547593220901195012),(524287,1628527122934466902784128846),(3405823,3398924485399526757360111016),(2147483647,1650586719831800835318141080),(4261412863,1605669822785951014750399157),(8321465311,10223030266116358197767501504)]⟩ else 
  if s.den=1182883370005087285783541410004309763572935534923277467040849053590850142344010217526433765284401451257314165 then some ⟨16642930621,192742718179,192742718179,13714428874683871665005298409,[(127,3530949134015205865977397729),(191,11892274300111405563089994617),(149503,11382539178317333054631615139),(524287,3530949134015205865977397729),(3405823,4040684255809278374435777207),(2147483647,3530949134015205865977397729),(4294148101,4952704804921724337324741175),(8321465311,10223030266116358197767501504)]⟩ else 
  if s.den=2347714066909767914723558178776922979168257581108610514609991093481113876824689095501872062353031150765148495 then some ⟨8522760703,127971788717,127971788717,13204693752889799156546918931,[(191,11637406739214369308860804878),(16381,5318084092322056426466704967),(149503,11637406739214369308860804878),(524287,5318084092322056426466704967),(3405823,5318084092322056426466704967),(2147483647,5318084092322056426466704967),(8321465311,40892121068150972495416748596),(8522760703,5318084092322056426466704967)]⟩ else 
  if s.den=17712463278396455811226254083638112020607699194315101573923813844750059082541023301140983125142374209436880125555345195 then some ⟨29240394751,3015396821809,3015396821809,13204693752889799156546918931,[(524287,225696574633116388116188857),(3405823,716558370381396600199479352),(260045791,5111515132367140404474441975),(2147483647,1105357429511424698451019649),(4261412863,225696574633116388116188857),(4294148101,4952704804921724337324741175),(29240394751,225696574633116388116188857)]⟩ else none
private def state80 : State := ⟨2615672063,[127,191,16381,131071,149503,524287,260045791,2615672063],0,80602774170652294617369309009571257522470909734391190783540891173869200009360495744122880,40319814815411399777293676106462831787034279529689063562036095695324411652435653684365935⟩
private def pick80 (s : State) : Option Offer :=
  if s.den=335519940332389831440702451179599997626633896674184937047557466858518516457227480794060471132580785 then some ⟨10462688251,73460675103,73460675103,9264340858393280738466414838,[(127,23968702424654978019937460379),(191,15639451578932845951799005664),(16381,19966657584936501376999259593),(131071,13905640712729944681095046803),(149503,11637406739214369308860804878),(524287,9264340858393280738466414838),(2615672063,9264340858393280738466414838),(8321465311,40892121068150972495416748596)]⟩ else none
private def state81 : State := ⟨3221219327,[127,191,16381,131071,149503,3405823,260045791,3221219327],0,99262907465499597807770287328968266155190580019959356061264025079105664070757843216629760,49654147621052195494103836069841521016216461854130710974589835241666722021999030033589615⟩
private def pick81 (s : State) : Option Offer :=
  if s.den=213222263713714952902886744356125270842737509875854331537314800256906030445662015042580811465571115 then some ⟨4294148101,428848331869,428848331869,1586959032522874684253746377,[(127,1586959032522874684253746377),(191,11637406739214369308860804878),(149503,11637406739214369308860804878),(3405823,1586959032522874684253746377),(260045791,81784242136301944990833497192),(3221219327,52818875778115766167059628722),(4294148101,4952704804921724337324741175)]⟩ else 
  if s.den=413195266975859018124575576887216790403922755786303453434816316416734929129144707300163146032345265 then some ⟨8522760703,129790382653,129790382653,5243568282415771289657276475,[(127,23968702424654978019937460379),(191,15639451578932845951799005664),(16381,19966657584936501376999259593),(131071,13905640712729944681095046803),(149503,11637406739214369308860804878),(3405823,5243568282415771289657276475),(3221219327,52818875778115766167059628722),(8321465311,40892121068150972495416748596)]⟩ else none
private def state82 : State := ⟨8126431,[127,191,16381,131071,149503,524287,3405823,8126431],1,118499594706340515234977821067246050902793543088146516152968653056245760,59276889457242327789161955551797173893600333049860979162982335262199695⟩
private def pick82 (s : State) : Option Offer :=
  if s.den=59276889457242327789161955551797173893600333049860979162982335262199695 then some ⟨1307836031,8993416651,2147483646,145075712641330462201076342251,[(127,206871602045260174620072558257),(191,75673657771232390212402404892),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(149503,75673657771232390212402404892),(524287,105637751572628700745406681269),(3405823,115111618839934151668072065874),(8126431,122841247114360506798913507478)]⟩ else 
  if s.den=15414705606928141808613901958573937556725848445814540766472259292285912086233745 then some ⟨4294148101,42025190787,42025190787,16194209261089223830981610313,[(127,51374777057017665866084583691),(191,26142693912866071066379604705),(16381,29528902700312408741107576442),(131071,38040083617794480955958617562),(149503,16194209261089223830981610313),(524287,16194209261089223830981610313),(3405823,16194209261089223830981610313),(260045791,81784242136301944990833497192)]⟩ else 
  if s.den=77524451837785550180978576765060830822023075876208308090288519472426593438210545 then some ⟨1307836031,9690284447,2147483646,70231657033821323792844201415,[(127,209592602413965707829851659996),(191,70231657033821323792844201415),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(149503,70231657033821323792844201415),(524287,70231657033821323792844201415),(8126431,120120246745654973589134405740),(1307836031,70231657033821323792844201415)]⟩ else none
private def state83 : State := ⟨67108351,[127,191,16381,149503,3405823,16777183,32505727,67108351],1,533669641051957404353861259655692214422583317481605916886348469217030145025875084574720,266956836100120706728943950007190303565271171355920776216049960740113558750905720730895⟩
private def state84 : State := ⟨32505727,[127,191,16381,131071,149503,3405823,16777183,32505727],1,7952358017254803163008104559857053477078133545607049281829308954227189858959360,3977997255514752653197274211181113712140999729764195460801144715061074273020145⟩
private def state85 : State := ⟨33548287,[127,191,131071,149503,253951,3405823,16777183,33548287],1,8207414922132280990473643233223315868526883098587621976563725126765122221506560,4105584028722731066543247067029222628816812600470423923853604407291125721925745⟩
private def state86 : State := ⟨3405823,[127,191,16381,131071,149503,253951,524287,3405823],1,14581995481699781064429976288147867465425606599322619835244871680,7294332463690681406039373933255222851655337139989372845592651345⟩
private def pick86 (s : State) : Option Offer :=
  if s.den=7294332463690681406039373933255222851655337139989372845592651345 then some ⟨33548287,687781013,687781013,6336927816315840953005010468876,[(127,8228923147673287853099040348641),(191,3700052584623664884686681959711),(16381,3796944259333381389464071768677),(131071,10141282475904666512092000695347),(149503,3465948534235776027311527309915),(253951,2753529199787451654078246832716),(524287,989507882564761826198812520671),(3405823,989507882564761826198812520671)]⟩ else 
  if s.den=122378350606179417343819881683652659488003444124298326285738655070261135 then some ⟨67108351,1287623713,1287623713,5520993138143619836268919036734,[(127,4076124779578874317618252290011),(191,2893656188830554543471398847256),(16381,648610548980269591439275706470),(131071,860660331629366607947501906289),(149503,3456645778203261210564125518902),(253951,1577995480793929701741411304145),(3405823,528543181498457637465666349424),(16777183,2409343162386682536658789444307)]⟩ else 
  if s.den=237107579711966702228692040325310495340069887165455336620047877826752815 then some ⟨66572383,905499817,905499817,3444730330777823693868488899680,[(127,3998314725160842140987765900736),(191,3859169140685462033763346935113),(16381,1759360404491158243547757755667),(131071,10141282475904666512092000695347),(149503,3490359202822235703157149304935),(524287,751590139572470975912686700039),(3405823,751590139572470975912686700039),(32505727,751590139572470975912686700039)]⟩ else 
  if s.den=244712358965312059035372450013165060476291675454122657173948952412996015 then some ⟨49938431,896678905,896678905,4327986672981800146342576572819,[(127,3995542114567907893763666240000),(191,2854171486359709013352375540221),(131071,10141282475904666512092000695347),(149503,3491283406353213785565182525180),(253951,2650934578473937437694144411013),(524287,758983767820295635176952462001),(3405823,758983767820295635176952462001),(33548287,758983767820295635176952462001)]⟩ else 
  if s.den=124132367722818473614512198427339066118934863295550233676256438651338695555267072869595857842398853908335 then some ⟨6241099231,89808897015,89808897015,7577921079781306196534510628,[(131071,9903595873011468038156846017),(149503,7577921079781306196534510628),(524287,7577921079781306196534510628),(3405823,7577921079781306196534510628),(33548287,7577921079781306196534510628),(99356671,53513386977063776252445593161),(195034351,27261412957790307765223890227),(2147483647,7577921079781306196534510628)]⟩ else none
private def state87 : State := ⟨6758431,[191,16381,149503,253951,524287,4194271,6758431],1,121366072341148872247389740301053150171610779843818259131011666574049280,60710785465043964506106380343166778471553893422314758314029903592900015⟩
private def pick87 (s : State) : Option Offer :=
  if s.den=2036742854776723388868670100283717573029111352499227716254711332316940865524305 then some ⟨805304831,7447509641,2147483646,232926878685109115180782351492,[(191,109616561981464434579280605783),(149503,91381517668031566221472879979),(253951,109616561981464434579280605783),(524287,105637751572628700745406681269),(4194271,189626646487844048983909711500),(6758431,120425515960699497894411718681),(33548287,91381517668031566221472879979)]⟩ else 
  if s.den=2187302014995219923214274690634136766115652604553494546181534069337111071868449172254215 then some ⟨1201448063,8999246751,2147483646,146124565446241488295752649087,[(191,109616561981464434579280605783),(16381,75624633113460556441936505233),(149503,75624633113460556441936505233),(253951,109616561981464434579280605783),(524287,105637751572628700745406681269),(6758431,116111446987073343992282473051),(1073733343,75624633113460556441936505233)]⟩ else none
private def state88 : State := ⟨167403061247,[127,191,16381,149503,8126431,16777183,2147483647,137437872127,167403061247],0,120967862279763183666186839916180491101912105925793607207401513187290002892983360280011757251264231730566922240,60511587258561141294027797914289407260882297333245840442079568442092626060565821228938234675565177171665139535⟩
private def pick88 (s : State) : Option Offer :=
  if s.den=28310123176106228620181773435907644680170405342063041990481358528207361054906183745350886142603708632593355609397322385585 then some ⟨1065147564031,81801175048233,81801175048233,8319742759692519996179761,[(127,8319742759692519996179761),(16381,8319742759692519996179761),(8126431,159734847269892065436564904),(16777183,8319742759692519996179761),(2147483647,8319742759692519996179761),(137437872127,8319742759692519996179761),(167403061247,63522279025658372728993231),(467846316031,45458620072050065919471437)]⟩ else none
private def state89 : State := ⟨206158430111,[127,191,1663,16381,149503,8126431,16777183,137437872127,206158430111],0,148973049809736053386393324878142360509358185229054040372643259690033051575808348598029818316832757307209154560,74520583672858711745355266095770576198513399452954295791999926414405361297052339255430074770299402524701193455⟩
private def pick89 (s : State) : Option Offer :=
  if s.den=24820000021482111312718747086610658731957917095653311137478906317153614675685741522198168337416936891050624625408609127185 then some ⟨1254122061823,194180698008541,194180698008541,3504801150791735336628758,[(127,4022353159216121366301958),(16381,3504801150791735336628758),(149503,67832918062815712429990439),(8126431,159734847269892065436564904),(16777183,67832918062815712429990439),(137437872127,3504801150791735336628758),(206158430111,3504801150791735336628758),(333062340607,63854856402566399607437662)]⟩ else none
private def state90 : State := ⟨333062340607,[127,16381,149503,16777183,2147483647,137437872127,266286891007,333062340607],1,64088768625491168530802868240450672638903744888249923590656599881902604469053189235902579670292258955248425892848148152320,32059036523297114649370384573736706197833269827488899219271493801627770223316709440003996806147285019296307583461720967345⟩
private def pick90 (s : State) : Option Offer :=
  if s.den=32059036523297114649370384573736706197833269827488899219271493801627770223316709440003996806147285019296307583461720967345 then some ⟨1636382539013,37747950643809,37747950643809,205630668221593561106850453,[(127,20852832102798955252142309),(16381,20852832102798955252142309),(149503,110759051022365253884242036),(16777183,71766787011733887187578749),(2147483647,77112074463583385879550256),(137437872127,18029183630754153345931329),(266286891007,79867423635227217080661790),(333062340607,134928565925704166314881611)]⟩ else 
  if s.den=26432121822038896466914854901643934075418421800506437872537987331880488431437851325209640570907155471113739070966509462876788113160015 then some ⟨1254122061823,71532632360833,71532632360833,9514045707263997670847050,[(127,9514045707263997670847050),(149503,67832918062815712429990439),(16777183,67832918062815712429990439),(2147483647,9514045707263997670847050),(137437872127,9514045707263997670847050),(266286891007,79867423635227217080661790),(333062340607,63854856402566399607437662),(824482725887,9514045707263997670847050)]⟩ else 
  if s.den=26436754573190329961126055021986862589330127111902406812633865296007072036624413104802781839033117799255464610055138010272439395189545 then some ⟨3298508931043,71519040304345,71519040304345,9515853833409598227237182,[(127,9515853833409598227237182),(16381,9515853833409598227237182),(149503,67832918062815712429990439),(16777183,67832918062815712429990439),(2147483647,9515853833409598227237182),(266286891007,79867423635227217080661790),(333062340607,63854856402566399607437662),(824627232761,9515853833409598227237182)]⟩ else 
  if s.den=26436962574463425669436698162497903913241508088005376448536222874807861563711565899245798245764675859270979755849481040760395997263695 then some ⟨1254122061823,78670273309141,78670273309141,8650849999815616594259813,[(127,8650849999815616594259813),(16381,8650849999815616594259813),(149503,67832918062815712429990439),(16777183,67832918062815712429990439),(2147483647,8650849999815616594259813),(137437872127,8650849999815616594259813),(266286891007,79867423635227217080661790),(333062340607,63854856402566399607437662),(824633720831,8650849999815616594259813)]⟩ else 
  if s.den=40205944984656238998095204410409110952363443291236273811517420782506583746040036792425620191886139929413525607141804155362621454169935 then some ⟨1998374043641,57370781780145,57370781780145,152120484442172535609413983,[(127,11862566845435740456353270),(16381,12554177423030388139607684),(16777183,54203261268017145977571270),(2147483647,95851939379912826796812563),(137437872127,11862566845435740456353270),(266286891007,79867423635227217080661790),(333062340607,63854856402566399607437662),(1254122061823,11862566845435740456353270)]⟩ else 
  if s.den=52460847584303432596113667150619519004966019559550209406503960447280942390360755007462125686511237026312670502000897364438549561530485 then some ⟨1636382539013,20928427675945,20928427675945,32518674808242458148875730,[(16381,32518674808242458148875730),(149503,67832918062815712429990439),(16777183,67832918062815712429990439),(137437872127,32518674808242458148875730),(266286891007,79867423635227217080661790),(333062340607,63854856402566399607437662),(1636382539013,103973966602664633510339600)]⟩ else none
private def state91 : State := ⟨406890411007,[1663,149503,16777183,2147483647,137437872127,266286891007,406890411007],1,78294968321604225953126988740549396268997484965066658634735859432848974934441801569847214660851706800546597239284637368320,39165384245121796338999438048771055854092517663604753297089350530384013334702434338897773385201808348734806975985945351345⟩
private def pick91 (s : State) : Option Offer :=
  if s.den=31872038585450214910054136705273978617385344814440998350839443674924199904068100315060388245784921287927497389462729359152430195157485 then some ⟨2678443711583,48567354360581,48567354360581,134873988434525023091628364,[(1663,14637840824059629732400013),(149503,111308703503972188412114798),(16777183,71449757275664658495356889),(2147483647,75378710028231059439361013),(137437872127,14012802278442565937680080),(266286891007,79867423635227217080661790),(813780822013,14012802278442565937680080)]⟩ else 
  if s.den=32296842430076053828434527261692129145792482217813900795424882043633296566868992120255573329503442526150250732048768694708199239413545 then some ⟨2036723621887,43285880415745,43285880415745,15722557270530305829294154,[(1663,15722557270530305829294154),(149503,67832918062815712429990439),(16777183,67832918062815712429990439),(2147483647,15722557270530305829294154),(266286891007,79867423635227217080661790),(406890411007,52268737127344196869362849),(824627232761,206324963209023755852904865)]⟩ else none
private def state92 : State := ⟨266286891007,[127,191,1663,16381,149503,16777183,2147483647,137437872127,266286891007],1,192422741365769969010650459856779944096896511557976937781097141487072787769739845915634752802092032535339991040,96255363079686851596612410921609968777664922366924736499924244650937580394702079317703210336843956434197952335⟩
private def pick92 (s : State) : Option Offer :=
  if s.den=96255363079686851596612410921609968777664922366924736499924244650937580394702079317703210336843956434197952335 then some ⟨824633720831,8999392589145,8999392589145,198328596904906454505555055,[(127,124699849032811020485944372),(191,127285933591982067505024529),(1663,159663260406510558123386143),(16381,92943587033485708041072818),(149503,542662277109730657343528395),(16777183,108734116247734116482482820),(2147483647,127507779357697354366648151),(137437872127,75623407591171099294958140),(266286891007,79867423635227217080661790)]⟩ else 
  if s.den=79374793694807495162550967060155842248077434594735039733491622552635813305024141812770329298357562476599498420503628446935 then some ⟨824627232761,21353915083701,21353915083701,31870723994839609403459697,[(127,49101351260410356066400500),(191,94336203971458433389302663),(1663,140477002369914393641005254),(16381,31870723994839609403459697),(149503,542662277109730657343528395),(16777183,113067770773863789752892602),(2147483647,31870723994839609403459697),(266286891007,79867423635227217080661790),(824627232761,206324963209023755852904865)]⟩ else none
private def state93 : State := ⟨137437872127,[127,191,1663,16381,149503,8126431,16777183,2147483647,137437872127],1,722614397717344087467346288394801882266664401815572748440600327935587280360170443661657341039738880,361472405628696700496651688415759854129486995242354335547174060108378981276789274800484584925513905⟩
private def pick93 (s : State) : Option Offer :=
  if s.den=361472405628696700496651688415759854129486995242354335547174060108378981276789274800484584925513905 then some ⟨499502032607,10562169819973,10562169819973,825293359525588449767141225,[(127,120800908180693196367733889),(191,122921698876401056536658292),(1663,153218960850531453451054644),(16381,85188004771383076791029647),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,111194876067329363063848244),(2147483647,126619491072903997652714439),(137437872127,64434178340413830776860241)]⟩ else 
  if s.den=91308459154902416789841128100637119391705220515747537050421026801524780806541461624898287222415956749054863815 then some ⟨824633720831,7796911830765,7796911830765,143952246482955192575442597,[(191,132585842572293408244150755),(16381,87286447328608921145176448),(8126431,638939389080468051705871595),(16777183,107670894470918976110516964),(2147483647,103161669988549302284131480),(137437872127,87286447328608921145176448),(252601464823,87286447328608921145176448)]⟩ else 
  if s.den=120392845483536644434312870710171444762791833091586008218596054524132011596649665186963518793114529951624640335 then some ⟨824633720831,14457988262345,14457988262345,251343211787469792072640271,[(127,95525867608779702172052275),(16381,69102953574953688787879698),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,77249668828983441661421565),(2147483647,113088927895886107258302976),(137437872127,47071883134278693969341049),(333062340607,137670006834328943551803019)]⟩ else 
  if s.den=147079655693949420698827386526809027742957329692223009165118043554867246656232745652898640683110149286143552335 then some ⟨824633720831,6031929438215,6031929438215,112827038315500121354190929,[(1663,167073413036687818485741027),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,112827038315500121354190929),(2147483647,112827038315500121354190929),(137437872127,112827038315500121354190929),(406890411007,112827038315500121354190929)]⟩ else 
  if s.den=149013877162658872605506757040455006707322585724101907886112188211133157535917488974756329686555484331898222415 then some ⟨467846316031,6603356345941,6603356345941,103063457155422408715017898,[(127,103063457155422408715017898),(191,103701987372661111571097632),(1663,167073413036687818485741027),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,103701987372661111571097632),(2147483647,103063457155422408715017898),(137437872127,103063457155422408715017898),(412241362943,103063457155422408715017898)]⟩ else 
  if s.den=169113533320249059783203460475889326436066433172059099904886212634430062985538586943298815591005836993714911055 then some ⟨467846316031,12658979023269,12658979023269,825293359525588449767141225,[(127,128525017601170818214251777),(1663,53761423618042368247748997),(16381,84821425346555607040133818),(8126431,638939389080468051705871595),(16777183,78461749669841373775301385),(2147483647,146865262243164513458249439),(137437872127,53761423618042368247748997),(467846316031,53761423618042368247748997)]⟩ else 
  if s.den=75295442000577976604397754362454903685020247610938176701190011461309594771865371186752149170309435342863374049931161443215 then some ⟨824627232761,18378753283081,18378753283081,37029972782124837402737178,[(191,103701987372661111571097632),(16381,37029972782124837402737178),(8126431,638939389080468051705871595),(16777183,103701987372661111571097632),(2147483647,37029972782124837402737178),(252601464823,37029972782124837402737178),(824627232761,206324963209023755852904865)]⟩ else 
  if s.den=99279219015311480083407014810214647350622395379005157429927067622707655418401574701902884194625253294549478355632954014935 then some ⟨824627232761,49241562432373,49241562432373,13820941095777488994401701,[(127,13820941095777488994401701),(16381,13820941095777488994401701),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,67832918062815712429990439),(2147483647,13820941095777488994401701),(333062340607,63854856402566399607437662),(824627232761,206324963209023755852904865)]⟩ else 
  if s.den=119690603112011175526736907512983131658533137828520692691702194330258204650999109387263808191271701131501045169896185550355 then some ⟨824633720831,14807835378409,14807835378409,129815123620154875761288943,[(1663,139664172301336405845239961),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(16777183,77712687717449611983904384),(2147483647,86387986011577628360887963),(137437872127,45959771732348831916371305),(813780822013,45959771732348831916371305)]⟩ else none
private def state94 : State := ⟨2147483647,[127,191,1663,16381,149503,4194271,8126431,16777183,2147483647],1,5257753096208821475005209187131004955561999442945659255722148718972833371078735649832960,2630078595037303247294997233435738916876915504039425657974149960250126226670791614216015⟩
private def pick94 (s : State) : Option Offer :=
  if s.den=2630078595037303247294997233435738916876915504039425657974149960250126226670791614216015 then some ⟨334803488303,5866157609713,5866157609713,1255446988442057038161166577,[(127,319567627411395887122033762),(191,774328005432741177482569267),(1663,167073413036687818485741027),(16381,578703955234731005349191008),(149503,785700454745517757665251721),(4194271,403683584541245344048341023),(8126431,638939389080468051705871595),(16777183,193924739088249745418465823),(2147483647,131214080341606244379803523)]⟩ else 
  if s.den=440283208129453385756636408945538558140647728083155849324549899738514496162851533500577554933270705 then some ⟨406890411007,8468500574205,8468500574205,80364254318512165786794717,[(127,80364254318512165786794717),(191,669246414480044839861020819),(16381,80364254318512165786794717),(149503,785429427828472240900802906),(4194271,403141530707154310519443393),(8126431,638939389080468051705871595),(16777183,103701987372661111571097632),(2147483647,80364254318512165786794717),(167403061247,80364254318512165786794717)]⟩ else 
  if s.den=542212874221434952945379036949200133904612423328764272698043984424859075780038537204397202434427665 then some ⟨406890411007,3821296059599,3821296059599,178097881772943334183245538,[(127,178097881772943334183245538),(191,663411981216507603414945090),(1663,178097881772943334183245538),(16381,178097881772943334183245538),(149503,791263861092009477346878635),(4194271,414810397234228783411594850),(8126431,638939389080468051705871595),(16777183,178097881772943334183245538),(206158430111,178097881772943334183245538)]⟩ else 
  if s.den=664361705706040618594370913565600123442496292714358294747880870627449108327691692339950099745740345 then some ⟨307624612223,3224181062019,3224181062019,1132550470066959219024576441,[(191,414810397234228783411594850),(16381,518338535793494646364607078),(4194271,414810397234228783411594850),(8126431,638939389080468051705871595),(16777183,211081425252123877107171862),(2147483647,211081425252123877107171862),(252601464823,211081425252123877107171862)]⟩ else 
  if s.den=700355452176542060911650095876269145096911431658495008415841730888598744979477263045149578058877105 then some ⟨412241362943,3806590871961,3806590871961,825293359525588449767141225,[(127,178785889194148621025044326),(191,663411981216507603414945090),(1663,178785889194148621025044326),(16381,178785889194148621025044326),(149503,791263861092009477346878635),(4194271,414810397234228783411594850),(16777183,178785889194148621025044326),(2147483647,178785889194148621025044326),(266286891007,178785889194148621025044326)]⟩ else 
  if s.den=875980132843494314021313519969696763979584492301938272852841419662123052222170884272333731204221105 then some ⟨333062340607,3292768555495,3292768555495,1173238378862776550023647427,[(127,245174179104592133146010736),(16381,516140150812378288044529708),(149503,542662277109730657343528395),(4194271,206684655289891160467017121),(8126431,638939389080468051705871595),(16777183,245174179104592133146010736),(2147483647,206684655289891160467017121),(333062340607,206684655289891160467017121)]⟩ else 
  if s.den=880559488129542431604394522635019774958762269247383197530386394892971051085447906841922066567772545 then some ⟨334803488303,2989932224373,2989932224373,227618782892175391634552247,[(127,443467398975187518020640832),(191,785664790128493033912512373),(16381,443467398975187518020640832),(149503,884859668263036173235399936),(8126431,638939389080468051705871595),(16777183,227618782892175391634552247),(2147483647,227618782892175391634552247),(334803488303,227618782892175391634552247)]⟩ else 
  if s.den=233262026158792951386817745167146160132672219274753667398006410067822907973307387409155742786708060245464102735 then some ⟨333062340607,9159732704777,9159732704777,1288268959882738387607986377,[(127,197041924992031217307647562),(16381,456201067420727467794624817),(149503,542662277109730657343528395),(4194271,79497838196457891945592909),(16777183,178275852197191211400034962),(2147483647,111744042676043157428041659),(266286891007,79867423635227217080661790),(333062340607,144015868639068603291343765)]⟩ else none
private def state95 : State := ⟨16777183,[127,191,1663,16381,149503,4194271,8126431,16777183],1,2448332075126851664392840670017062200029380360127268012483673505006746096107520,1224725784855908263544973683068860601608537186704558713677669257823282612717745⟩
private def pick95 (s : State) : Option Offer :=
  if s.den=1224725784855908263544973683068860601608537186704558713677669257823282612717745 then some ⟨10460775551,91281318081,91281318081,19380623720265465965098584370,[(127,26142587552312168185550925032),(191,18437704220582326835566802817),(1663,14255982260568521434114779421),(16381,19966657584936501376999259593),(149503,11637406739214369308860804878),(4194271,11658369316122041753354550802),(8126431,9428930209654752870014677601),(16777183,7455684779200563907408781482)]⟩ else none
private def state96 : State := ⟨167403061247,[127,191,149503,524287,8126431,33548287,33554167,2147483647,167403061247],0,59055636273787088215632808958492456920673404045947909961065104475250361961517511661875812875776989153198080,29541319654245114130461530665827006717881442997355586262933184672388823394528861975280519273817017443773415⟩
private def pick96 (s : State) : Option Offer :=
  if s.den=7866466166972915631320485195017464277401552609384710388420275390979805617583878828927270364117274912911909110909178905 then some ⟨3713530133503,249473581960069,249473581960069,2728003215790635592575430,[(127,38990545390149192145612323),(191,58309813936945662939109593),(149503,2841163754496724153646524),(524287,51794410326395755060551744),(33548287,2728003215790635592575430),(33554167,45392788461993011463099078),(2147483647,2728003215790635592575430),(167403061247,63522279025658372728993231),(266286891007,79867423635227217080661790)]⟩ else none
private def state97 : State := ⟨204546202031,[191,1663,149503,524287,8126431,33548287,2147483647,204546202031],0,72158812499199019497657083382319400459642176958044796541976365482884504972142244857784824901453088523550720,36095903463461065543175186944051648426136094956992993647273331804704358791155576302399963143971269211254295⟩
private def state98 : State := ⟨206158430111,[127,191,1663,149503,524287,8126431,33548287,33554167,206158430111],0,72727566465662124541356554676543155499272000361834686778909656023991613189177532963348511104367616086507520,36380410477323593611164878185753457331246678932210399020997436026327863746144509424505329173629493889589895⟩
private def state99 : State := ⟨2147483647,[127,191,1663,149503,524287,8126431,33548287,33554167,2147483647],1,352775127488850736118844483978814610169687283817740128266027063061144684339754276928166517800960,176468216496097790326100288305243328295450588614859861344248650987089218163805410277537176785945⟩
private def pick99 (s : State) : Option Offer :=
  if s.den=176468216496097790326100288305243328295450588614859861344248650987089218163805410277537176785945 then some ⟨467846316031,4449725236069,4449725236069,825293359525588449767141225,[(127,152945338809976737752187093),(191,220690993940970533204444778),(1663,167073413036687818485741027),(149503,542662277109730657343528395),(524287,152945338809976737752187093),(8126431,638939389080468051705871595),(33548287,207441556657230872548398449),(33554167,166194776093716398408233422),(2147483647,152945338809976737752187093)]⟩ else 
  if s.den=44576129981616594299826451675107080878878702410931167560423883105680421369167064996038389828969618118312735 then some ⟨824633720831,5857906797261,5857906797261,164984381106921101516645395,[(191,245202002558494220322873504),(524287,116178825883691207074544005),(8126431,638939389080468051705871595),(33548287,196396447335264325880772114),(33554167,142894162462988008181392724),(2147483647,116178825883691207074544005),(252601464823,116178825883691207074544005)]⟩ else 
  if s.den=46991172732296071733379806459289606908424569984439182998355073031705809601370095958931459815189426784496615 then some ⟨467846316031,40956594196885,40956594196885,825293359525588449767141225,[(127,77895443094726695185077085),(191,239718472528476345636033955),(1663,144185435112776617648484543),(149503,542662277109730657343528395),(524287,50165792672300121263998877),(33548287,186978259053398214120834530),(33554167,66081051727759452312934408),(2147483647,102533019711304199268969466),(266286891007,79867423635227217080661790)]⟩ else 
  if s.den=58774917228933138327971683825561852192753684673781091480610937075562175939570688677126465575785587120368615 then some ⟨396309787007,11304163985581,11304163985581,825293359525588449767141225,[(127,81270235726098059952056988),(149503,542662277109730657343528395),(524287,60204782477498529344567233),(8126431,638939389080468051705871595),(33548287,60204782477498529344567233),(33554167,74124308329109821413192176),(2147483647,109107658050135287554070898),(333062340607,136106714761344993669431483)]⟩ else 
  if s.den=72381720321949838454381504387705523054385259023968680527610019401142265342242779851730705414639022806072295 then some ⟨410168594431,10539981147141,10539981147141,825293359525588449767141225,[(127,108627970095956338324364500),(1663,154136468905406771160397071),(149503,542662277109730657343528395),(8126431,638939389080468051705871595),(33548287,64569824588963525368979995),(33554167,77398089912708568431501747),(2147483647,134282871364261067914172029),(410168594431,64569824588963525368979995)]⟩ else 
  if s.den=15650989978086365072831049990239653735388844385924791857674940854812360467672217794137904152734354135923100372168545305 then some ⟨824633720831,21839513565549,21839513565549,243385766054096523962154838,[(127,68989895348520852554284329),(149503,542662277109730657343528395),(524287,31162082974020165333019044),(33548287,31162082974020165333019044),(33554167,56256514909565561810827673),(2147483647,103520205008168235349479055),(266286891007,79867423635227217080661790),(333062340607,127172818051572863868249232)]⟩ else 
  if s.den=19274303270270213582223145000485632888395013203103011232237292490473125822490876671310509973063206208209560516427351065 then some ⟨824633720831,9578100285399,9578100285399,166500599368509818261344686,[(127,113491289282500128848892255),(1663,157378681696435964843415574),(149503,542662277109730657343528395),(33548287,71054250171021912735017002),(33554167,82261409099252358956029502),(2147483647,135903977759775664755681281),(266286891007,79867423635227217080661790),(410168594431,71054250171021912735017002)]⟩ else none
private def state100 : State := ⟨33554167,[127,191,1663,149503,524287,8126431,33548287,33554167],1,164273719996610067840127499764233180400769824077254220967193629155468514347334521323520,82174416900739170250873760579208419134215921046713265772425530832034884484410423208935⟩
private def state101 : State := ⟨260045791,[191,524287,4194271,33548287,54493183,151895047,260045791],1,10537977025778500849320145320306662009054590421379021717090448763532571384213121488077545410931101532160,5271397751936132052666807016614009040200806108865478804543526205812099076352152571068996202162207063255⟩
private def state102 : State := ⟨54493183,[127,191,149503,524287,4194271,8126431,33548287,54493183],1,266786470465897166726486868281529594728271723652615808502298146602732344862073170165760,133454230530898664232940717769598940692568221023400686426351183312112001546420086632815⟩
private def state103 : State := ⟨81314047,[127,149503,524287,4194271,33548287,65011447,81314047],1,25880760762447398443323353676982769735581087943698975901556224555677678943128740478245729730560,12946297369779261443952963757581243938389265631976601735066208190563973977572249471277455358745⟩
private def pick103 (s : State) : Option Offer :=
  if s.den=12946297369779261443952963757581243938389265631976601735066208190563973977572249471277455358745 then some ⟨2147483647,30779869885,30779869885,155081338006883599819668077519,[(127,159704012702132058033561455671),(149503,22110708602232836466935221253),(524287,90278880984555036301977314471),(4194271,56195424448414071097767250704),(33548287,52828449778380165353793954850),(65011447,22110708602232836466935221253),(81314047,261549495241646224041263153058)]⟩ else none
private def state104 : State := ⟨99356671,[1663,149503,524287,4194271,33548287,65011447,99356671],1,31623394990555089378733045503084178053337805593262969953074112024736646790401443566924427427840,15818927428828175553847658812713176233342395752703174376365776142065221116619707409811223413785⟩
private def pick104 (s : State) : Option Offer :=
  if s.den=15818927428828175553847658812713176233342395752703174376365776142065221116619707409811223413785 then some ⟨1988987911,8277546165,2147483646,117348169835475856493358097375,[(1663,82218174356974658676125814741),(149503,82218174356974658676125814741),(524287,105637751572628700745406681269),(4194271,93928592619821814424077230847),(33548287,82218174356974658676125814741),(65011447,327136972555075027804766477545),(99356671,82218174356974658676125814741)]⟩ else 
  if s.den=3632604821135336220185922164645102254417788029901968041917977824185407349925300918921807855260544427495 then some ⟨6975114247,150740005837,150740005837,4514824913684781118141713071,[(1663,4514824913684781118141713071),(524287,4514824913684781118141713071),(4194271,4951799117043592163441359179),(33548287,4514824913684781118141713071),(65011447,20446060766264490279258477749),(99356671,53513386977063776252445593161),(229636607,46307181187912371459802652852)]⟩ else 
  if s.den=31463655420925554072788722914139120638530540275904359405916492860699943374498519222471646162138515753135 then some ⟨1988987911,16629781993,2147483646,145516095675488257942674025584,[(524287,90595621113130460036615618522),(4194271,65760666779809412974761302639),(33548287,52828449778380165353793954850),(65011447,327136972555075027804766477545),(99356671,71693651254128188802518784876),(1988987911,40924453136448096486285021071)]⟩ else none
private def state105 : State := ⟨65011447,[127,191,1663,149503,524287,4194271,33548287,65011447],1,318281544198210356509656900576180511091774547292233881918610478667568965981483795742720,159213541170558900406875133857022808597747762228297427319860345784584722213767683599335⟩
private def pick105 (s : State) : Option Offer :=
  if s.den=24183748319138479193570617580343770792026900437812062452729271256385748256142186347402118993745 then some ⟨653918207,4811389773,2147483646,555970906940331054933662663782,[(191,141448680308752222749247884488),(1663,141448680308752222749247884488),(524287,289131107214826721689568585017),(4194271,211276762586476582082346031496),(33548287,141448680308752222749247884488),(65011447,327136972555075027804766477545),(151895047,338460397756532196660243816245)]⟩ else 
  if s.den=25690308999881551517613080044467990830748026201861522511502286896137913743445518473743764020605 then some ⟨780137363,4138081807,2147483646,445957479290306711942550076095,[(149503,164463818161020934820477128104),(524287,399144534864851064680681172703),(4194271,211276762586476582082346031496),(33548287,164463818161020934820477128104),(65011447,327136972555075027804766477545),(161357563,527217877367415899852786118375)]⟩ else none
private def state106 : State := ⟨162628093,[524287,4194271,8126431,33548287,151895047,162628093],1,9833913561713619921756608531328456619618138717212979067418746058032917078098890438121691601502354800640,4919205072235853707576765725756355293342264178126825658182871583705881643769652441459136017626198381285⟩
private def state107 : State := ⟨81314047,[127,149503,524287,4194271,8126431,33548287,81314047],1,398095436398330928474679623763844942133592962637887651749523015633764670848874808606720,199138735825696379961408392549411243505920820866771381585556897242480604647551522292335⟩
private def state108 : State := ⟨99356671,[16381,149503,524287,8126431,33554167,54493183,99356671],1,26511661718117326107922202519348077978203373018713711580665117906696856500458616213380970577920,13261892077647754924014769439359965821879592034029334357010875427941789846647978066035015101465⟩
private def state109 : State := ⟨260045791,[191,16381,524287,33554167,54493183,151895047,260045791],1,10539824014361392995261959175442381696825639751576667231749691340642007535462901302604888683023444213760,5272321668521839825360825069614977178250787043508136684970348473491226035727722198725928006092127949455⟩
private def state110 : State := ⟨54493183,[127,191,16381,149503,524287,8126431,33554167,54493183],1,266833230063476020089744979776980432458560739823428381142487521187272219629685424783360,133477621021015840234972943481167619050758977563060001849406522768277832563935018173415⟩
private def pick110 (s : State) : Option Offer :=
  if s.den=133477621021015840234972943481167619050758977563060001849406522768277832563935018173415 then some ⟨326959097,3687158009,2147483646,615706922698832997619549828994,[(127,305830171773584560813151071780),(191,258600267696412520987176786324),(16381,258600267696412520987176786324),(149503,184577046109953387388652378978),(524287,420430575448742690596526728846),(8126431,184577046109953387388652378978),(33554167,633830307042730286126058675436),(54493183,184577046109953387388652378978)]⟩ else none
private def state111 : State := ⟨75090503,[127,1663,149503,524287,33554167,65011447,75090503],0,23904110500983978983414062048592102513582342770216454377911805085208478360554345759153774919680,11957520315284646465346277452856785226130270139677980221553523936332385973216409650527168791705⟩
private def state112 : State := ⟨805304831,[127,16381,149503,33554167,65011447,81314047,805304831],0,20845554652703508247700462169071414786002218189319667775938533512304522036287986501652362711679495045120,10427543128089092835206971112149351781759908410306976795953304853707985818089068460214651907753951044895⟩
private def state113 : State := ⟨2080366303,[127,16381,149503,524287,81314047,1073733343,2080366303],1,57821506281248180723534929850813225427275453773564320629743513504270594504591110818658884910297133828555312988160,28923972540972637002973267641196704887486287532329128002697472605653135191669789957506520870466283304054955414305⟩
private def state114 : State := ⟨81314047,[127,16381,149503,524287,33554167,65011447,81314047],1,25885296876876939250378746229938695793150559649590762390878754235892281391759967114729000796160,12948566464130764459808600244382927067973727839597396871885032630218985757070502983502717752545⟩
private def pick114 (s : State) : Option Offer :=
  if s.den=250255623941896050451703214735499480092446036113817072976266034932528935072332868289775102695033359997104840580996402482932371712545 then some ⟨4261412863,156073294149,156073294149,4360545713811586597056270319,[(127,19966657584936501376999259593),(16381,19966657584936501376999259593),(149503,4360545713811586597056270319),(65011447,20446060766264490279258477749),(1073733343,4360545713811586597056270319),(2147483647,4360545713811586597056270319),(2602049503,32693686895782335002636279826),(3221219327,52818875778115766167059628722)]⟩ else none
private def state115 : State := ⟨99356671,[1663,16381,149503,524287,33554167,65011447,99356671],1,31628937615041455536241498700682759982971700064923890065102602890759540461849821513607534346240,15821700008342638085787266466415994307965760375970702004984579563048097038128478450179683657185⟩
private def pick115 (s : State) : Option Offer :=
  if s.den=15821700008342638085787266466415994307965760375970702004984579563048097038128478450179683657185 then some ⟨1988987911,8268608285,2147483646,105637751572628700745406681269,[(1663,82307047375370609532599138583),(16381,82307047375370609532599138583),(149503,82307047375370609532599138583),(524287,105637751572628700745406681269),(33554167,82307047375370609532599138583),(65011447,327136972555075027804766477545),(99356671,82307047375370609532599138583)]⟩ else 
  if s.den=3633241506887675103449162795152648383412570284912956339832755938179907581642573421371881095369314571295 then some ⟨6975114247,149109353341,149109353341,4564198815117151846080375893,[(1663,4564198815117151846080375893),(16381,4564198815117151846080375893),(524287,4564198815117151846080375893),(33554167,4564198815117151846080375893),(65011447,20446060766264490279258477749),(99356671,53513386977063776252445593161),(229636607,46307181187912371459802652852)]⟩ else 
  if s.den=11928144288870954773766651251007628652944714369115522927008308133170574435507547323360085302022139065303327447046721510655 then some ⟨2617144916,209371593441,209371593441,3250511316539495576808414815,[(16381,3250511316539495576808414815),(149503,3250511316539495576808414815),(524287,3250511316539495576808414815),(65011447,20446060766264490279258477749),(99356671,53513386977063776252445593161),(326959103,32523406963517646581139485626),(1073733343,3250511316539495576808414815),(2147483647,3250511316539495576808414815)]⟩ else none
private def state116 : State := ⟨151895047,[191,1663,16381,524287,33554167,65011447,151895047],1,48353863917923170883453787428912126408440548048984746568257469322411072252003577652045844316160,24187986998750243998660612048060480779999076727307091958325847561905834816739039356788938787545⟩
private def pick116 (s : State) : Option Offer :=
  if s.den=24187986998750243998660612048060480779999076727307091958325847561905834816739039356788938787545 then some ⟨911370281,4808368647,2147483646,188817909367625782818830170084,[(191,188817909367625782818830170084),(1663,141537553337656335260342033186),(16381,188817909367625782818830170084),(524287,141537553337656335260342033186),(33554167,633830307042730286126058675436),(65011447,327136972555075027804766477545),(151895047,141537553337656335260342033186)]⟩ else 
  if s.den=15816965089162070796416657831990307419214957715176081511772556959436785006200166203093856129384180331815 then some ⟨653918207,10604474973,2147483646,64177126691765443136450996353,[(191,64177126691765443136450996353),(16381,64177126691765443136450996353),(524287,64177126691765443136450996353),(33554167,633830307042730286126058675436),(65011447,327136972555075027804766477545),(151895047,64177126691765443136450996353),(653918207,260187255484328270850319723765)]⟩ else none
private def state117 : State := ⟨65011447,[127,191,1663,16381,149503,524287,33554167,65011447],1,318337329324410700232003530680685037266261294107394117076532141603530565736439134289920,159241446488707719341636018243968684377174436288940296771663973756207039566859868424735⟩
private def pick117 (s : State) : Option Offer :=
  if s.den=159241446488707719341636018243968684377174436288940296771663973756207039566859868424735 then some ⟨326959103,2952559861,2147483646,671907468962563481890687765819,[(127,329851811338740691319028388668),(191,230499994564547278851607817911),(1663,368841654723646635996541765804),(16381,230499994564547278851607817911),(149503,230499893611429450685318117201),(524287,422551007077578888311615624399),(33554167,633830307042730286126058675436),(65011447,338799654647413367272614998185)]⟩ else 
  if s.den=18283832653098728997806924858449524325329780709677742543638835952924227999720705131331355924705 then some ⟨1073733343,6458999005,2147483646,105366904889603234569123333511,[(127,159704012702132058033561455671),(191,105366904889603234569123333511),(1663,105366904889603234569123333511),(16381,105366904889603234569123333511),(524287,105366904889603234569123333511),(33554167,105366904889603234569123333511),(65011447,327136972555075027804766477545),(114818303,370457451469427216378561421312)]⟩ else 
  if s.den=25694811734012784612254352336870326359417039865482170139572466260197524027953083931515888520805 then some ⟨805304831,4135598701,2147483646,164562565917557320300248642250,[(16381,164562565917557320300248642250),(149503,164562565917557320300248642250),(524287,164562565917557320300248642250),(33554167,633830307042730286126058675436),(65011447,327136972555075027804766477545),(161357563,527217877367415899852786118375)]⟩ else 
  if s.den=19631960757464257595866269096812809550596165018859194954074650712361921955834315786981670837756355938815 then some ⟨1073733343,15204557893,2147483646,44760573680027943639646689125,[(127,159704012702132058033561455671),(191,44760573680027943639646689125),(1663,51181559870196745112387226416),(16381,44760573680027943639646689125),(524287,48785203355784355343930320397),(65011447,327136972555075027804766477545),(114818303,370457451469427216378561421312),(1073733343,44760573680027943639646689125)]⟩ else 
  if s.den=20692156021035982464010891737657813237785184547392381757761651353921569113949197531398218179061710508955 then some ⟨805304831,8575478141,2147483646,79361724518665171760100136307,[(16381,79361724518665171760100136307),(149503,79361724518665171760100136307),(33554167,633830307042730286126058675436),(65011447,327136972555075027804766477545),(161357563,527217877367415899852786118375),(805304831,79361724518665171760100136307)]⟩ else none
private def state118 : State := ⟨66572383,[191,1663,149503,524287,8126431,33554167,66572383],1,325980663118273103370253007344650217357777619653301344731774857855382833157991940751360,163064860948568879986133839677995025958480404696059635479531437105224925471065876569415⟩
private def state119 : State := ⟨260045791,[16381,524287,33554167,151895047,162628093,260045791],1,2557716052306603095865945775147884165277115404982370745104658908383051988818438186652932060828391577747120455680,1279442782425213102234876472207874431373992583021219235056916199844931266464478816386220667471658775579380650835⟩
private def pick119 (s : State) : Option Offer :=
  if s.den=2950170891923523745073918188887471646313296666608389896706569131098515444037217683265610304919540154266743695440444450532732154035 then some ⟨412241362943,3548873962939,3548873962939,825293359525588449767141225,[(16381,191769203682361048771732117),(524287,191769203682361048771732117),(151895047,191769203682361048771732117),(162628093,340559240428911343331493658),(260045791,1277878783077388461653858406),(1073733343,191769203682361048771732117),(2147483647,191769203682361048771732117)]⟩ else none
private def state120 : State := ⟨151895047,[16381,524287,8126431,33554167,81314047,151895047],1,60479323758601297075083817188264399749379560492199035987002214392164613912781745906816028508160,30253489230162286370407306041423077277259212288581348742055072393076352566995695896336310398545⟩
private def state121 : State := ⟨162628093,[127,16381,149503,524287,8126431,33554167,162628093],1,64752849278340167147836551456054568015250079814346752707853773484288307377088274627740282388480,32391229057635636486153704635174931436653743957656173089622634793766208988803728161255316289355⟩
private def state122 : State := ⟨81314047,[127,16381,149503,524287,8126431,33554167,81314047],1,398165210485343123727666337010962989059258603955272037486055598021632765228671219793920,199173638822879368610401799615118966171814755016872595865848557873492429065153756437735⟩
private def pick122 (s : State) : Option Offer :=
  if s.den=199173638822879368610401799615118966171814755016872595865848557873492429065153756437735 then some ⟨229636607,2223923399,2147483646,484142940120181940012341503029,[(127,367611796023448880252012781504),(16381,306019862980845828551286902874),(149503,306019862980845828551286902874),(524287,422551007077578888311615624399),(8126431,2617095757796643917699068363551),(33554167,633830307042730286126058675436),(81314047,306019862980845828551286902874)]⟩ else 
  if s.den=5946929779383156617405520772135140212332074833392247052383534904370123062127089781515368437708936915655 then some ⟨1073733343,6628196349,2147483646,102677213831264087515755821323,[(127,159704012702132058033561455671),(16381,102677213831264087515755821323),(524287,102677213831264087515755821323),(33554167,102677213831264087515755821323),(81314047,261549495241646224041263153058),(114818303,370457451469427216378561421312),(260045791,102677213831264087515755821323)]⟩ else none
private def state123 : State := ⟨33554167,[127,191,1663,16381,149503,524287,8126431,33554167],1,4896634963805308570146038443578199292934704270967693521862982372020548838359040,2449437042813517430886225594147576570279606855834793167604221665089334799252505⟩
private def pick123 (s : State) : Option Offer :=
  if s.den=2449437042813517430886225594147576570279606855834793167604221665089334799252505 then some ⟨201325001,1452901453,1452901453,1807986397348989285135623689797,[(127,468417684101439828986632044386),(191,548399528455698246755946242865),(1663,1120730870270467544938297576198),(16381,468417684101439828986632044386),(149503,1155673211179961569183958157985),(524287,468417684101439828986632044386),(8126431,2617095757796643917699068363551),(33554167,633830307042730286126058675436)]⟩ else none
private def state124 : State := ⟨65011447,[127,191,16381,149503,524287,4194271,54493183,65011447],1,516991351445331858006773140255845860394965945568143527873169380159127955975540005928960,258613879006260449964274513551772099245813719041663721470200530873086123491163870807015⟩
private def state125 : State := ⟨65011447,[127,191,1663,16381,149503,524287,4194271,65011447],1,9487266360602673868474507568796968450127009380992373796201179585306080774717440,4745802406261723598789861725489078133788105551508410170685029187468937600711705⟩
private def state126 : State := ⟨8126431,[127,191,1663,16381,149503,524287,4194271,8126431],1,145932241973793198214482279625535620282246434212515521823189964716769280,72999488940181928250110503239361494811646102131958548325882197137820015⟩
private def pick126 (s : State) : Option Offer :=
  if s.den=72999488940181928250110503239361494811646102131958548325882197137820015 then some ⟨81314047,1464548329,1464548329,3006775752696887518695597242408,[(127,3977407345731615464847734328163),(191,2872306255196001442268307452058),(1663,2227211080170892886610362019535),(16381,464692574745259176030065454306),(149503,2920543515984484610694969906579),(524287,464692574745259176030065454306),(4194271,464692574745259176030065454306),(8126431,2617095757796643917699068363551)]⟩ else 
  if s.den=2449007805818549161148114944388529124690114376754257251340065477770164417564305 then some ⟨161357563,2906304193,2147483646,2571379944428100872521867716532,[(127,331686087079491687385929505254),(191,392233369116692655977605113524),(1663,1591616184701670569390892716584),(149503,928032000848154055890790921417),(524287,422551007077578888311615624399),(4194271,234168445092931442819120350374),(8126431,2617095757796643917699068363551),(33548287,234168445092931442819120350374)]⟩ else 
  if s.den=3977974509723809869426141423244618739924581574713507322336642205073302298457745 then some ⟨114818303,1054249105,1054249105,1679432066110691195774564379394,[(127,1920905132656908234399050563200),(191,645544521322479023519540208539),(16381,645544521322479023519540208539),(149503,2559588153752688869424527823048),(524287,645544521322479023519540208539),(4194271,645544521322479023519540208539),(8126431,2617095757796643917699068363551),(54493183,1040749045014910560749087119546)]⟩ else 
  if s.den=4859749936530055417144876213973514108053417171585861019274638440740457823645745 then some ⟨81314047,887596121,887596121,3503126009157207525049174949483,[(191,766750459741899803690950576905),(1663,1760522928530514749507109193100),(149503,2424193259524164604341392199503),(524287,766750459741899803690950576905),(4194271,766750459741899803690950576905),(8126431,2617095757796643917699068363551),(66572383,851910740586327778582574710690)]⟩ else 
  if s.den=5935883874657933502280113215599092839104447296124877600622556294527962177250705 then some ⟨114818303,1674032857,1674032857,1495499709563484634519590174175,[(127,1715103136157342831594709097004),(16381,406542040675057626378924302598),(149503,2765390150252254272228869289244),(524287,422551007077578888311615624399),(4194271,406542040675057626378924302598),(8126431,2617095757796643917699068363551),(81314047,4184791972114368327747147244792)]⟩ else none
private def state127 : State := ⟨16777183,[127,191,1663,16381,149503,4194271,12189647,16777183],0,3672498112690277496589261005025593300044070540190902018725510257510119144161280,1837088752638331340904290926840981905318054197753191285387750174168439186928065⟩
private def state128 : State := ⟨54493183,[127,191,149503,16777183,32505727,33548287,33554167,54493183],1,600743852072143366857382905638876347056921745864633545856863501443209175519453742631980456745610772480,300509274760726321860468391845687945036457195977553971247840107151459564881133631739043689867042807655⟩
private def state129 : State := ⟨81314047,[127,149503,16777183,32505727,33548287,33554167,81314047],1,896422466763901430232501054508010799124000417657382869208288506059788691595434881583658337800091074560,448416186146249043479424834782631183611129802184743632301374634720802034583739576095404269794666657895⟩
private def state130 : State := ⟨33548287,[127,191,1663,149503,4194271,16777183,32505727,33548287],1,328549398303973024681321455743381470401997043132373215743959496175743039900363039703040,164349823674665161799119876635737704799722115097987298774476526001154303242832441583855⟩
private def pick130 (s : State) : Option Offer :=
  if s.den=164349823674665161799119876635737704799722115097987298774476526001154303242832441583855 then some ⟨81314047,1397586821,1397586821,4638616918619612729785172049646,[(127,3975242745475495601421050075071),(191,2874470855452121305694991705150),(1663,2217315764714344939516948291117),(149503,2923945030672672967508330875722),(4194271,486957034522492056990246343246),(16777183,2122199715133405624893182119628),(32505727,486957034522492056990246343246),(33548287,486957034522492056990246343246)]⟩ else none
private def state131 : State := ⟨33554167,[127,191,1663,16381,149503,16777183,32505727,33554167],1,328606983074380008232467975355940271704941734158443409087613112176580798568543488573440,164378629227783478425878757793354430139654445056794917336842882351118961268533362014055⟩
private def pick131 (s : State) : Option Offer :=
  if s.den=164378629227783478425878757793354430139654445056794917336842882351118961268533362014055 then some ⟨99356671,698735445,698735445,4418267337126514533549564488381,[(127,2111066183936644117566988963590),(191,1190091804138293877645524431340),(1663,1837559430267071741291759043551),(16381,973994862736463765519651310753),(149503,2877606365444897651450141030746),(16777183,2342549296626503821128789680894),(32505727,973994862736463765519651310753),(33554167,1419608154197612968285166318286)]⟩ else 
  if s.den=13366291582823559470545391327510438420034078109107139577689156967114357719180701419878882930585 then some ⟨114818303,789376525,789376525,2000051684480490378605491831192,[(127,1930409124480863312823866503528),(16381,862154766816604948983945544699),(149503,2550084161928733790999711882720),(16777183,862154766816604948983945544699),(32505727,862154766816604948983945544699),(33554167,1380376647032619900429646452000),(81314047,4184791972114368327747147244792)]⟩ else none
private def state132 : State := ⟨16777183,[127,191,1663,16381,149503,253951,4194271,16777183],1,301280079021992882533544939527834872675902580631606590996352828031631360,150708937891173660804475382005810496835392706429742492574867030535702895⟩
private def pick132 (s : State) : Option Offer :=
  if s.den=150708937891173660804475382005810496835392706429742492574867030535702895 then some ⟨33554167,2137007065,2137007065,6238068223563598036289365659322,[(127,7495569774941375860086278168120),(191,4532265550107819794415088949787),(1663,12488988692968542870679660711749),(16381,3255305607798842719685082975027),(149503,2850092183320886596914294319843),(253951,1268799421222351333308630746771),(4194271,318466300363811350771902672612),(16777183,2001027924378172086486992006371)]⟩ else 
  if s.den=4898903591550446727700877145701588423865639252996354143938154755894222057979665 then some ⟨54493183,948547189,948547189,4505587078731217404985605533099,[(127,6728727682033157706334887329158),(191,4576467983480640222141055243914),(1663,3793115960748096433353239245671),(16381,3494201307376849087875198391728),(149503,2959480588805800057640815965843),(4194271,717481156166155616456894286220),(16777183,2255229555021800949692748636176),(32505727,717481156166155616456894286220)]⟩ else 
  if s.den=5056026701838268739509190999965566215446346273011746476997008127249524468190865 then some ⟨54493183,469436067,469436067,4813423946809797380292852798958,[(127,3812085279796252735157470753423),(191,4670877160259890272471693378608),(1663,3698706783968846383022601110976),(149503,3043033923660642480172988062776),(253951,2165497304645940203743868184874),(4194271,1449749564815344550265988009106),(16777183,2663140426773816627863381546085),(33548287,1449749564815344550265988009106)]⟩ else 
  if s.den=5056912870393068840634721315211760381167738382125553362853348345389074401213465 then some ⟨66572383,469409907,469409907,4827387356665558854110565689093,[(127,3812065081325763503763045284765),(191,4726963082093562328778437828724),(1663,3642620862135174326715856660860),(16381,1449830358697301475843689883741),(149503,2986937902591725808169030878331),(253951,2151533894790178729926155294740),(16777183,2635132813180336754650253891180),(33554167,1674214442972968163859518621521)]⟩ else 
  if s.den=169650764309940476276370892847741603042644682384463734250819269202087794676262472084455 then some ⟨97517183,1376571685,1376571685,4704035054998024732600674040703,[(127,3954604842822410143271897468071),(191,2895108758105206763844144312151),(1663,2054690551819620220035193665454),(149503,2785674732925972124742928202577),(253951,494391059512368894124645034279),(16777183,2056781578754993622077680128572),(33548287,494391059512368894124645034279),(33554167,1111793912407068661725457631047)]⟩ else 
  if s.den=266956849913715747264355067561234321372391847225513624698430207795264171248122495123695 then some ⟨66572383,591218755,591218755,4353545319586147004190571463409,[(127,3886742247896851507171030748964),(191,3260782108493056452361142565682),(16381,1448932447875240514627879561368),(149503,3425545081773729118308293433346),(4194271,1151121692412949462211748026944),(16777183,2705082069629162402903914240289),(32505727,1151121692412949462211748026944),(54493183,1151121692412949462211748026944)]⟩ else 
  if s.den=275518988316159214825253675343076593476935174136597061920603254330695623508102485373295 then some ⟨97517183,583720311,583720311,4050189343203140212954689761390,[(127,3883045433949707681291197303900),(191,2966668166977909225824844476321),(149503,3421848267826585292428459988283),(253951,1165908948201524765731081807198),(4194271,1165908948201524765731081807198),(16777183,2710627290549878141723664407884),(33548287,1165908948201524765731081807198),(54493183,1165908948201524765731081807198)]⟩ else 
  if s.den=275567278461384782264305704783835142203123321353291708378232913548034037545940770309095 then some ⟨66572383,1167359725,1167359725,5532189475695457455113294947875,[(127,4085993224502458058057499209477),(191,2855897952176079836215614691777),(16381,675172448082906679850683950809),(149503,3136946188571762702236636489230),(253951,1538909351511201116080498156990),(16777183,2276719212987697310109017669647),(33554167,1151775873974951351986834194926),(54493183,1040749045014910560749087119546)]⟩ else 
  if s.den=336650740405436739404100630494541038199324666818662692558811078881657745053078456737095 then some ⟨66572383,508172271,508172271,5017499873292882806594055079083,[(191,3919230231802495966515305516744),(1663,4450353712426240688978988972841),(149503,2558258312213399562438569465310),(253951,1961421378162854777442665904749),(16777183,2365497938636012037751107160179),(33554167,1618919363617806569825602597031),(66572383,1339240199986978287775857834761)]⟩ else 
  if s.den=13794990222684422455139207770453224553664952707710356156666627844404219434431956439411561839385 then some ⟨114818303,774759403,774759403,1991918694186573373918875521698,[(127,1938542114774780317510482813022),(149503,2541951171634816786313095573225),(253951,878420747404438958357178163688),(16777183,878420747404438958357178163688),(33548287,878420747404438958357178163688),(33554167,1388509637326536905116262761495),(81314047,4184791972114368327747147244792)]⟩ else none
private def state133 : State := ⟨4194271,[127,191,1663,16381,149503,253951,524287,4194271],1,17957726339652285063664136933101220841107934480041858693112791040,8982970376562838994155060596633564576090795840382887435564542065⟩
private def pick133 (s : State) : Option Offer :=
  if s.den=8982970376562838994155060596633564576090795840382887435564542065 then some ⟨33548287,1441504321,1441504321,5803100397936596010705376855747,[(127,7910626413824414212855237669987),(191,4552176736851783467230118251495),(1663,12488988692968542870679660711749),(16381,3359182529479887826441629004499),(149503,2921678443147742542624074372169),(253951,2222700807413436818418125081684),(524287,472121188904765639566021956353),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=109499237901758080656585251936572540534251441243335742680267013489001055 then some ⟨54493183,395627537,395627537,1720215784276605920195967589748,[(127,6093792717530652821715024911469),(191,4907104765475921436499218494130),(1663,3462479178752815218995075995455),(16381,4129136271879353972495060809418),(149503,2240246643204798551911789193124),(524287,1720215784276605920195967589748),(4194271,1720215784276605920195967589748),(12189647,3489460876209123812942434062839)]⟩ else 
  if s.den=291997982709638842688958995422627769147278136800221714452191095244906255 then some ⟨33554167,288755201,288755201,5473144437331529105255400940113,[(127,8154931852649492062745860110015),(191,4718774527068013952827847128744),(1663,12488988692968542870679660711749),(16381,4577481939751357772024342976491),(149503,2963659634340686064695283574493),(524287,2356891690556517203396621122207),(4194271,2356891690556517203396621122207),(32505727,2356891690556517203396621122207)]⟩ else 
  if s.den=301363268305428196110705295398254058231727356911571297577013264220192655 then some ⟨33554167,286954833,286954833,6994335231482529119303478634144,[(127,6633741058498492048697782415985),(191,4711380902895906254323872518955),(1663,12488988692968542870679660711749),(149503,2963659634340686064695283574493),(253951,3193470278007892059873003875562),(524287,2371678938900732600404570341785),(4194271,2371678938900732600404570341785),(33548287,2371678938900732600404570341785)]⟩ else 
  if s.den=3673511859409457894436270471935441386162200680995064332795747005161878736442785 then some ⟨54493183,561030127,561030127,1213062723531559878114618994184,[(127,3890235854638012801936693412607),(191,4961573672168560464239686777561),(1663,3408010272060176191254607712024),(149503,2143820831879968574871964039177),(524287,1213062723531559878114618994184),(4194271,1213062723531559878114618994184),(12189647,3489460876209123812942434062839),(33548287,1213062723531559878114618994184)]⟩ else 
  if s.den=3674155714928320231950531193216828432700542079469575146962706975201194062646185 then some ⟨66572383,560989027,560989027,1213151596710067070396992301355,[(127,3890213636343386003866100085815),(191,4961584781315873863274983440957),(1663,3407999162912862792219311048627),(16381,1213151596710067070396992301355),(149503,2143865268469222171013150692763),(524287,1213151596710067070396992301355),(12189647,3489460876209123812942434062839),(33554167,1213151596710067070396992301355)]⟩ else 
  if s.den=9796032127364001560877048109670002693522632202199099740074154642120450330835185 then some ⟨33554167,717954561,717954561,6321953719517064502417214504811,[(127,7306122570463956665584046545317),(191,4655681932803139307794075958025),(1663,12488988692968542870679660711749),(149503,3002688197527163195269736355358),(524287,947921736013425683811136363634),(4194271,947921736013425683811136363634),(32505727,947921736013425683811136363634),(33548287,947921736013425683811136363634)]⟩ else 
  if s.den=9797749075502334237272059188563087744805218197643485043755133525760490379614585 then some ⟨33554167,2153771893,2147483646,5184653878840266699398560070338,[(127,8443422411140754468602700979791),(191,4888483456456097238757653964504),(1663,12488988692968542870679660711749),(16381,3434299113896697638912453443655),(149503,2726385623492808694152669656255),(524287,422551007077578888311615624399),(32505727,315987378261267395472854383129),(33554167,1031929543129363525373356158192)]⟩ else 
  if s.den=10111993432386144698807355969577348178335104432279467551305798428859469118043385 then some ⟨33554167,712367853,712367853,7139248893799434151905826681324,[(127,6488827396181587016095434368805),(191,4742663579571556894213444659533),(1663,12488988692968542870679660711749),(149503,2872752433259290432426924034715),(253951,2439855089588693965771787957776),(524287,955355763143732044470498045992),(33548287,955355763143732044470498045992),(33554167,1405628829503064177498301369715)]⟩ else 
  if s.den=328697697938936978161929138738901585268908219192166359928104777245534824516049046965895 then some ⟨49938431,2845812661,2147483646,3239821248999341931644608724428,[(127,4024792925825855840627469976385),(191,4543847300974826704876707610786),(1663,12488988692968542870679660711749),(149503,2687498019682030197745958424558),(524287,422551007077578888311615624399),(32505727,239146006751804568953932704028),(33548287,239146006751804568953932704028),(33554167,991907995468184969894751116993)]⟩ else none
private def state134 : State := ⟨67108351,[1663,16381,149503,4657343,8126431,16777183,67108351],0,182443595201593469408800162199359112558938151103305134629324190344034222243676506030080,91263509375430627607873984116235525973673429209268273356773654277108647922460018828335⟩
private def state135 : State := ⟨8126431,[1663,16381,131071,149503,524287,4657343,8126431],0,162044009440301894809165871483850014473977542920691335819446817715650560,81059058610932322270581562681170954936044021056713364810168243698236495⟩
private def pick135 (s : State) : Option Offer :=
  if s.den=26352912867782760476749997088419564921991819089696997157112699495463768784855025416265736142745 then some ⟨1743768583,13208698457,2147483646,51523981417049388163404055736,[(1663,171083175121430709683587069885),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(149503,171083175121430709683587069885),(16777183,51523981417049388163404055736),(65011447,327136972555075027804766477545),(298069951,285404790104406778635479919668)]⟩ else none
private def state136 : State := ⟨4657343,[1663,16381,131071,149503,253951,524287,4657343],0,19940363672556651530359925670189575754030494923318294648801198080,9974742738962814336401990330216420337051286235828909986458784145⟩
private def pick136 (s : State) : Option Offer :=
  if s.den=9974742738962814336401990330216420337051286235828909986458784145 then some ⟨18629371,1044246277,1044246277,651728187910864753723942857652,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,651728187910864753723942857652),(253951,20936764613160060689822747378833),(524287,651728187910864753723942857652),(4657343,2283238326580310852961693102118)]⟩ else none
private def state137 : State := ⟨16777183,[191,16381,131071,149503,6758431,8126431,16777183],1,3945115110122500006648551871491585123394230313640997104657508739011144969093120,1973459681281801042779190956863961013627824140900022304672083401339557155832945⟩
private def state138 : State := ⟨8126431,[191,16381,131071,149503,524287,6758431,8126431],1,235147633245394459919409113680316382260230937065540742991047170908487680,117627594649340180814573635923501639913436250942725146687145476170794415⟩
private def state139 : State := ⟨9388031,[127,1663,16381,131071,149503,524287,8126431,9388031],0,326639893045017992686192622833587430750694889666905369840774687678791680,163394655508569925036272848806556880444318635549298779787567414951958415⟩
private def pick139 (s : State) : Option Offer :=
  if s.den=163394655508569925036272848806556880444318635549298779787567414951958415 then some ⟨33292033,1250074285,1250074285,544419433315418472852394699779,[(127,5959378099649693436634740107116),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2240246643204798551911789193124),(524287,544419433315418472852394699779),(8126431,10468383272722113071085193442145),(9388031,544419433315418472852394699779)]⟩ else 
  if s.den=2741302036689235700629831222358936383123455058920891150172719645485942536844945 then some ⟨54493183,302151681,302151681,2252394332507046111475213718449,[(127,5111464494705003397105042860443),(1663,2252394332507046111475213718449),(16381,5111464494705003397105042860443),(131071,10141282475904666512092000695347),(149503,2252394332507046111475213718449),(8126431,10468383272722113071085193442145),(9388031,2252394332507046111475213718449),(16777183,2252394332507046111475213718449)]⟩ else 
  if s.den=149382273543579235164554608059119212010904548118051903969442493249160590587775830509935 then some ⟨54493183,701551773,701551773,970084831988411106084895055727,[(127,5746545400313197120018489929142),(16381,4476383589096809674191595791745),(131071,10141282475904666512092000695347),(149503,2240246643204798551911789193124),(8126431,10468383272722113071085193442145),(9388031,970084831988411106084895055727),(16777183,970084831988411106084895055727),(54493183,970084831988411106084895055727)]⟩ else none
private def state140 : State := ⟨8126431,[127,191,1663,16381,131071,149503,524287,8126431],1,34793223227724191043042101138298999273830222315699964576257802240,17404571364173161021333743870951947266079397857686961172962404465⟩
private def pick140 (s : State) : Option Offer :=
  if s.den=17404571364173161021333743870951947266079397857686961172962404465 then some ⟨16777183,147400147,147400147,6573768958435518927264425578477,[(127,8684548968095352444580604585705),(191,4624024984558267644475794207437),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,11757721838381011837622092289738),(149503,4617123847521515205318955447606),(524287,4617123847521515205318955447606),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=282874079146486766010355373744183936594918468344683961456554917995424365 then some ⟨16777183,371340049,371340049,5251475962517466001842161812788,[(127,9338794329017626468134897708718),(191,4754591294519726205512514980960),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,11103476477458737814067799166725),(149503,3043033923660642480172988062776),(524287,1832726461028384597769978790690),(16252861,1832726461028384597769978790690)]⟩ else 
  if s.den=291999678813292766143383124998089203489363750388222104312684911829322095 then some ⟨16777183,1105053673,1105053673,5739570669180964375338640220876,[(127,9116237547317609919185112014877),(191,4594846115368307247192564706695),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,11326033259158754363017584860567),(149503,2879165367533951023826308500487),(8126431,10468383272722113071085193442145),(16777183,2164264252492063807392537604899)]⟩ else 
  if s.den=3644833722844419373979640192209273824588558418109662925326417441310295602182495 then some ⟨16777183,226715761,226715761,3001841296079441635849698225716,[(191,4184791972114368327747147244792),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(149503,3001841296079441635849698225716),(8126431,10468383272722113071085193442145),(12482321,3001841296079441635849698225716),(16777183,3001841296079441635849698225716)]⟩ else 
  if s.den=4745830191797092280433912000339569089913344013498469898521568408759227734263795 then some ⟨33548287,248062283,248062283,5870666997447068289609568199030,[(127,7832321758337123703806802632645),(191,4562914792828601697374361945555),(1663,12488988692968542870679660711749),(16381,4770797906892355440185383050453),(131071,10141282475904666512092000695347),(149503,2963659634340686064695283574493),(16252861,2743523624838512539718701270131),(16777183,3270340312125422414850885932456)]⟩ else 
  if s.den=159214473327673897589481364320135961284741670094578542216462452667187885927441528369165 then some ⟨49938431,298169577,298169577,3721000418433302328763271103522,[(127,3424856800463808453558020890111),(191,4755982656732722673602609921486),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(149503,2963659634340686064695283574493),(16252861,2282475431227099761847095536724),(16777183,3039816215319716025915083065753),(33548287,2282475431227099761847095536724)]⟩ else none
private def state141 : State := ⟨524287,[127,191,1663,16381,131071,149503,253951,524287],1,4281488262957739761194347179463139453308687295445278392320,2141723883974792996006948667988683748878123478521747268015⟩
private def pick141 (s : State) : Option Offer :=
  if s.den=2141723883974792996006948667988683748878123478521747268015 then some ⟨12482321,208747289,208747289,6085454589911651590006628015485,[(127,9045379424387897836480864973705),(191,4390678440497044197933070994429),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,11396891382088466445721831901738),(149503,3260232681833185038042574123507),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=6526712922987507898754531447264062731852431147805436363768859165 then some ⟨54493183,2569177681,2147483646,264895938834787397067828262387,[(127,7036943844578983037689232414318),(191,4853333445087977223674803288964),(1663,3516250499140759431819491200621),(16381,3185985144831023756520853306568),(131071,10141282475904666512092000695347),(149503,1674306604423366031933442163447),(524287,264895938834787397067828262387),(3047411,292310928185489582577069203394)]⟩ else 
  if s.den=20106570216195759865096110310486470683664038438189997526290128465 then some ⟨16777183,126966473,126966473,5360192480434397251680364586197,[(127,7830590405503047510895530383147),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12611680400973316771307166492297),(149503,5360192480434397251680364586197),(253951,20936764613160060689822747378833),(524287,5360192480434397251680364586197),(9388031,5360192480434397251680364586197)]⟩ else 
  if s.den=26106858117121683519397113809902254893460971225592181020317240705 then some ⟨12189647,235622905,235622905,2888364074120370118205397793834,[(127,7840349594224210167446025294339),(191,4453038335286087495423458792931),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12601921212252154114756671581104),(149503,2888364074120370118205397793834),(524287,40564901414425672137713545389419),(12189647,3489460876209123812942434062839)]⟩ else 
  if s.den=242844574854791856693201598200238335085577437487628001107999735842162095 then some ⟨16777183,373841653,373841653,4867385560160313860123301439039,[(191,2097937157897065055528146075711),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2824946854069405868438828219115),(253951,20936764613160060689822747378833),(6758431,2097888123717341044701898369827),(16777183,2739453391157916372957801449237)]⟩ else 
  if s.den=337331608019465827080772755267218337683966683396547777268116796350814095 then some ⟨16777183,313186249,313186249,2173035170014367159928369699475,[(127,7723029280935958431603724393682),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12719241525540405850598972481761),(149503,2240246643204798551911789193124),(253951,20936764613160060689822747378833),(9388031,2173035170014367159928369699475),(16777183,2173035170014367159928369699475)]⟩ else none
private def state142 : State := ⟨4194271,[127,16381,149503,253951,786431,1270531,4194271],0,34223798942656645569760984838830440476541819316194814213616970938449920,17119724387698615869424999678864121971085409713608196173260590792666195⟩
private def state143 : State := ⟨8126431,[127,16381,131071,149503,786431,1270531,8126431],0,66308855240950307841447550265167956218067090028816361089502966993387520,33169592278527079117774523764752312278727239404503611530219729744653395⟩
private def pick143 (s : State) : Option Offer :=
  if s.den=33169592278527079117774523764752312278727239404503611530219729744653395 then some ⟨40656991,244533809,244533809,2783111000581015473924708770490,[(127,5111464494705003397105042860443),(16381,5111464494705003397105042860443),(131071,10141282475904666512092000695347),(149503,2783111000581015473924708770490),(786431,2783111000581015473924708770490),(1270531,2783111000581015473924708770490),(8126431,10468383272722113071085193442145)]⟩ else none
private def state144 : State := ⟨253951,[127,191,1663,16381,131071,149503,253951],1,8166290784755210420979208334852484614007353392496640,4085021913522160564742113895611914369187341052747345⟩
private def pick144 (s : State) : Option Offer :=
  if s.den=4085021913522160564742113895611914369187341052747345 then some ⟨1689607,34350833,34350833,101466150738038621887121844093390,[(127,58111036877305679851306829674498),(191,48025024084133079954860783539266),(1663,207611439435533176815937325428184),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(149503,19812175554574671505833620246227),(253951,129646981635164582722015675977540)]⟩ else 
  if s.den=2074786714899818872993084389695186920024619708031429272845 then some ⟨12189623,111102737,111102737,18094297351058174357613383085033,[(127,12349692807448073418818885378387),(191,6125544268471774254550985677910),(1663,12488988692968542870679660711749),(16381,24078304882950542862387215003080),(131071,11884757568695260105147033522863),(149503,6125544268471774254550985677910),(507901,13613623904872468786400516212072)]⟩ else 
  if s.den=4049804214093539111237189351824189853047749274752277147668285965 then some ⟨8126431,245906253,245906253,2767577991771835614634611242942,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2767577991771835614634611242942),(253951,20936764613160060689822747378833),(780287,3407023336525152363694854536763),(1270531,16739181475113551862219736750398)]⟩ else 
  if s.den=4081692477119054984626648988313850481069394350915378661336044045 then some ⟨8126431,266396205,266396205,2554708817424320766606826155289,[(127,7706226412638350583607869520270),(16381,20286125313283573620623992977273),(131071,12736044393838013698594827355174),(149503,2554708817424320766606826155289),(253951,20936764613160060689822747378833),(786431,2554708817424320766606826155289),(1270531,16739181475113551862219736750398)]⟩ else 
  if s.den=19478161997867661474044139036074495355985650582210006987776318195 then some ⟨9388031,142007033,142007033,4792472030887913325579791635134,[(127,7706226412638350583607869520270),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12736044393838013698594827355174),(149503,4792472030887913325579791635134),(507901,4792472030887913325579791635134),(9388031,4792472030887913325579791635134)]⟩ else 
  if s.den=25290867860037274830070580317569413469631264959273194987144687435 then some ⟨12189623,129500979,129500979,5255286400899540125690858405508,[(127,7778137365735618947900777292802),(191,5255286400899540125690858405508),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12664133440740745334301919582641),(149503,5255286400899540125690858405508),(12189623,13957871415662727187137034285999)]⟩ else 
  if s.den=45533110960140726613331857774959337719620404328258818159057429720004495 then some ⟨4194271,139724789,139724789,4870751558922568327705610025030,[(191,4870751558922568327705610025030),(16381,20286125313283573620623992977273),(149503,4870751558922568327705610025030),(253951,83747073910914993044516376177921),(780287,4870751558922568327705610025030),(3405823,4870751558922568327705610025030),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=45891639852380510980253658258844562221565647250661500990847846384897935 then some ⟨4194271,152290733,152290733,4468851915250003602824271749113,[(127,5111464494705003397105042860443),(191,4468851915250003602824271749113),(16381,20286125313283573620623992977273),(149503,4468851915250003602824271749113),(253951,83747073910914993044516376177921),(786431,4468851915250003602824271749113),(3405823,4468851915250003602824271749113),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=81058453629097979968189333970419566668659677504603227246210302870628615 then some ⟨16252861,128144287,128144287,5310925284104760182767642344162,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,5310925284104760182767642344162),(582167,5310925284104760182767642344162),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else none
private def state145 : State := ⟨8126401,[16381,149503,524287,776221,3405823,8126401],1,140574530799336958152344934126790148136789374887643005290513268200198132203520,70319409536458205403828606180529475098055437582985666171576335605448041564445⟩
private def state146 : State := ⟨3405823,[31,16381,131071,149503,524287,776221,3405823],1,17298495791783000416709010227009462261009161851412593825719336577269760,8653204479628584093232490764426893910115368117200426876741171842916445⟩
private def pick146 (s : State) : Option Offer :=
  if s.den=8653204479628584093232490764426893910115368117200426876741171842916445 then some ⟨32505793,398334485,398334485,9284207617617379511522198725017,[(31,6805606661292813758836812951818),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2963659634340686064695283574493),(524287,1708525772861159452279782441793),(776221,8981766526500543926803679995824),(3405823,1708525772861159452279782441793)]⟩ else 
  if s.den=145176395091148527363050559100599889251591082014637009389205083643056451474435 then some ⟨37258607,283222957,283222957,7500738097241801433548129598997,[(31,6457049729408112153849299952536),(16381,2402929271873525870033018597654),(131071,10141282475904666512092000695347),(149503,2963659634340686064695283574493),(776221,6849740074240264243842097870522),(3405823,2402929271873525870033018597654),(16777183,3100043135642929080008044596218)]⟩ else 
  if s.den=281279273601479471417708045662872377075170762136516815566985046503270477465885 then some ⟨32505793,1270046617,1270046617,7271628245338886034698369286683,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2800296847881259254477609425939),(776221,10994345898779037403627509434158),(3405823,535858073815787288480883544501),(32505793,535858073815787288480883544501)]⟩ else 
  if s.den=4870419368143241955602973352217386956780592826067580591810746847916263391265918542845 then some ⟨48758783,358990013,358990013,3914350018504934714997698906221,[(31,2617085130276399994971479926596),(131071,10141282475904666512092000695347),(149503,2963659634340686064695283574493),(776221,6849740074240264243842097870522),(3405823,1895776231083834989378239931326),(16777183,2846466615248083639680655263054),(33548287,1895776231083834989378239931326)]⟩ else none
private def state147 : State := ⟨4194271,[31,1663,16381,149503,524287,776221,4194271],1,21303096267333035624797680016013578886168932774226737121644422396641280,10656421254415235622434381431743091977261735312815243668486610010784765⟩
private def pick147 (s : State) : Option Offer :=
  if s.den=10656421254415235622434381431743091977261735312815243668486610010784765 then some ⟨32505793,937388161,937388161,9416239326836052727229152629542,[(31,6541543242855467327422905142769),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2435532797465993201867467956395),(524287,726022326883086084684132483794),(776221,8849734817281870711096726091299),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=129874739750599270784700993627255958978474240440729208045664825501868924401195 then some ⟨16777183,1103581249,1103581249,616687474944472282282089784641,[(1663,12488988692968542870679660711749),(149503,616687474944472282282089784641),(524287,616687474944472282282089784641),(776221,6849740074240264243842097870522),(4194271,20282570392060316055143472046468),(12187463,13960345187562155102564402041515)]⟩ else 
  if s.den=178784729510413966025700522772155863088351972240663588215791189200567976016995 then some ⟨33548287,1221835429,1221835429,9763705122506221826107135075177,[(31,5846611651515129129666940251498),(1663,12488988692968542870679660711749),(16381,557001964167039165899607593441),(149503,2367834630475240672099255774555),(776221,8502269021611701612218743645664),(4194271,20282570392060316055143472046468),(16777183,1879166979856963031643325194142)]⟩ else 
  if s.den=259797060422099505596456156767604650862626954529630136154309443717436002778115 then some ⟨24379391,334864557,334864557,2032358216524769227597739508943,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2032358216524769227597739508943),(524287,2032358216524769227597739508943),(776221,6849740074240264243842097870522),(4194271,20282570392060316055143472046468),(24379391,2032358216524769227597739508943)]⟩ else 
  if s.den=346395423416821985189078158903284576992830674899162557932386368282297338643645 then some ⟨32505793,958862977,958862977,7457059036947914803751354075709,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2429435264663201716371639847888),(776221,10808915107170008634574524645132),(4194271,20282570392060316055143472046468),(32505793,709762239408975456695257527775)]⟩ else 
  if s.den=2905243094092480937633298235721916939548428219664143515990784250740958782445343917245 then some ⟨33554167,533779481,533779481,7908373900197503254041177490360,[(1663,12488988692968542870679660711749),(149503,2612116130779428820179987569241),(776221,10357600243920420184284701230481),(4194271,1274992310620267036691785488217),(16249951,1274992310620267036691785488217),(16777183,2360302903235671041079780038873)]⟩ else 
  if s.den=5997921416832737221038450514010320503620738321745815127913180747371955022427265137565 then some ⟨33554167,240070067,240070067,9350051487936875102431006839825,[(31,6673918920653822577019196722201),(1663,12488988692968542870679660711749),(149503,2963659634340686064695283574493),(776221,8915922656181048335894871881015),(4194271,2834858765803055850885188509835),(16777183,3316007882607694070434129552308),(33548287,2834858765803055850885188509835)]⟩ else 
  if s.den=97483011954775818825664273762218566549736865070123355447521945210332004726287738171672909915 then some ⟨37258607,685162173,685162173,4634642553193137083745785496255,[(1663,12488988692968542870679660711749),(149503,2425560797474483841792801449518),(776221,6849740074240264243842097870522),(16249951,993289998573632474784548876232),(16777183,2126174080559881270932568673019),(33554167,1434079506075489500233839492395)]⟩ else 
  if s.den=201255256873282275781840081968338133902014358311158812353125228298503389939013199779133983355 then some ⟨33554167,584729193,584729193,9672259442312885222030569685284,[(31,6029503011901802337820071031285),(1663,12488988692968542870679660711749),(149503,2492504727846652695274103789056),(776221,8593714701805038216295309035557),(16777183,2244949700630309447949586753715),(33548287,1163897308342319975337282698085),(33554167,1531247917795477413606315028693)]⟩ else none
private def state148 : State := ⟨776221,[31,1663,16381,131071,149503,524287,776221],1,5079092692923357289369330366751030664241358875682534924211978240,2540708803607405344679535831552871041776207429804903800561911715⟩
private def pick148 (s : State) : Option Offer :=
  if s.den=2540708803607405344679535831552871041776207429804903800561911715 then some ⟨8126401,80897825,80897825,13513516765801786374468577863625,[(31,18333608175496510664813774318930),(1663,12488988692968542870679660711749),(16381,23994258099885907426483302296086),(131071,10141282475904666512092000695347),(149503,8412645628505796378663446327062),(524287,40564901414425672137713545389419),(776221,9132987072058961719162939360420)]⟩ else 
  if s.den=7742614444415690017699345122398344928742775374358349354619782684260445 then some ⟨16777183,1298818933,1298818933,523987383114222686594259259127,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,523987383114222686594259259127),(524287,523987383114222686594259259127),(776221,6849740074240264243842097870522),(3047423,523987383114222686594259259127)]⟩ else 
  if s.den=335568633376883489613391821700515744183755442958775901783228910869578817039715 then some ⟨16252801,232357453,232357453,7189946852109172629589532212406,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2963659634340686064695283574493),(524287,40564901414425672137713545389419),(776221,11076027292008750808736346508435),(16252801,2928955904168380288308415976929)]⟩ else none
private def state149 : State := ⟨786431,[31,1663,16381,131071,149503,388111,524287,786431],0,5145900302595264911060625979403761484911095464082140554529341440,2574127941822980043855644260518532642449900975661442167603948865⟩
private def pick149 (s : State) : Option Offer :=
  if s.den=2574127941822980043855644260518532642449900975661442167603948865 then some ⟨4194271,469505269,469505269,1449535881229645852870607965134,[(31,44964811782208267630802820059342),(1663,12488988692968542870679660711749),(16381,25557512599973666630908000689470),(131071,38782571295400135466109615319614),(149503,1449535881229645852870607965134),(388111,3424865590419485882852904942593),(524287,40564901414425672137713545389419),(786431,1449535881229645852870607965134)]⟩ else 
  if s.den=10796590176677812331522456908209326424780988615088492701758382209952415 then some ⟨16777183,293302393,293302393,2320351794204000670825584484282,[(31,10616727719535528257523709463304),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2320351794204000670825584484282),(388111,3424865590419485882852904942593),(524287,10319994383463128933377814020990),(786431,2320351794204000670825584484282),(4194271,20282570392060316055143472046468)]⟩ else none
private def state150 : State := ⟨67108351,[31,149503,1048573,3405823,6209773,33548287,67108351],1,1014355404861889675621823203759450525313843241350897049778498600974542294029081185311820618965975040,507409611975158923225693417024829939647405611814125818927988169229386093346140470629246011319199295⟩
private def pick150 (s : State) : Option Offer :=
  if s.den=507409611975158923225693417024829939647405611814125818927988169229386093346140470629246011319199295 then some ⟨536866807,10480326513,2147483646,596518010082355486744573476997,[(31,234758145403760202640625619796),(149503,64937359823445505177911933140),(1048573,316913557049165736464488099147),(3405823,243045731910094603258434550754),(6209773,71037375159029051743634958126),(33548287,64937359823445505177911933140),(67108351,291734709316892122561368905142)]⟩ else 
  if s.den=272411378222212534429736165159039889416505356648531205904129171347956162504946380240200586914424383303301065 then some ⟨633483077,13863158801,2147483646,339005473843851197101421458377,[(31,188658328880384227262717920551),(149503,49091606293421764788074666654),(1048573,316913557049165736464488099147),(3405823,193838247847607938105442680060),(6209773,61560664624461836661174239158),(33548287,50964789854057769398177718625),(536866807,49091606293421764788074666654)]⟩ else none
private def state151 : State := ⟨3405823,[31,16381,131071,149503,1048573,3104887,3405823],1,72555011705492271515800934759104879523501683516732436632839310528696245288960,36294101391311190737749483477398512070163056125249425624290129991429335112795⟩
private def pick151 (s : State) : Option Offer :=
  if s.den=36294101391311190737749483477398512070163056125249425624290129991429335112795 then some ⟨8126401,1124760013,1124760013,14191083487740928940738275633211,[(31,17659701780004974793976022566285),(16381,24221333782681490513717183558261),(131071,10141282475904666512092000695347),(149503,2843643961271101094563643574476),(1048573,605075505864269133585165260373),(3104887,605075505864269133585165260373),(3405823,605075505864269133585165260373)]⟩ else none
private def state152 : State := ⟨6209773,[31,1663,16381,149503,1048573,4194271,6209773],1,554852568540023825238027704835085033354014695392608960968592741256744218299329413120,277553166556249710263392972015719325807726364987394933669544800255154313845396721695⟩
private def pick152 (s : State) : Option Offer :=
  if s.den=9313065302007217671879501769641772883279860341090002499301829041743090457538853781006553065 then some ⟨48758783,1029148521,1029148521,3737822390674089169924162173670,[(31,2617085130276399994971479926596),(1663,12488988692968542870679660711749),(16381,661289133642817455816709291918),(149503,2189496878007282959466404975317),(1048573,661289133642817455816709291918),(6209773,951892465034719252706202591323),(33554167,1112428024529402786785586479308)]⟩ else none
private def state153 : State := ⟨3104887,[31,1663,16381,131071,149503,1048573,3104887],1,21303218165557665785372624879942380910904874566839753502482603484119040,10656484905795512784354760502057362367381703666118123468039921625824165⟩
private def pick153 (s : State) : Option Offer :=
  if s.den=44696185602315851201548425685724635314000425617392927836419270117467146358715 then some ⟨16249951,893611273,893611273,14388470272682397777076878972224,[(31,13527106525665589064544228646283),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(149503,2448870391388163421886436896450),(1048573,761589244008873338068049657274),(3104887,761589244008873338068049657274),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=66174352242916518809441014187142253280182984119861337922500668234159002564545 then some ⟨8126401,115621277,115621277,13958641425615241999897851990868,[(31,17777202350729691133027181659877),(1663,12488988692968542870679660711749),(16381,24105539264839271332840620827896),(131071,10141282475904666512092000695347),(149503,5886154793480415606608022629465),(1048573,5886154793480415606608022629465),(6209773,5886154793480415606608022629465)]⟩ else none
private def state154 : State := ⟨1048573,[31,1663,16381,131071,149503,388111,1048573],1,6861187316759144222069403108885853824970457732079145367717806080,3432165133802136046933353935926609363684315617965524499938297795⟩
private def pick154 (s : State) : Option Offer :=
  if s.den=11689346952501392397774696302119372482851406870926196548953353211060285 then some ⟨6291437,149406601,149406601,22967286670796476298943735998457,[(31,45691224962996089569380159080936),(16381,24104686238398022753753322646282),(131071,38056158114612313527532276298020),(149503,4555118243014422949938799657611),(388111,13564616514636905828071981846814),(1048573,4555118243014422949938799657611),(3405823,4555118243014422949938799657611)]⟩ else 
  if s.den=49028288931814967593606873233786522543021653147926489325575129725907032627235 then some ⟨18629327,134665961,134665961,13957788399173993420810553809254,[(31,13957788399173993420810553809254),(16381,20286125313283573620623992977273),(149503,5053725000647171165449517082224),(388111,5053725000647171165449517082224),(1048573,5053725000647171165449517082224),(3405823,5053725000647171165449517082224),(4194271,20282570392060316055143472046468)]⟩ else none
private def state155 : State := ⟨524287,[31,1663,16381,131071,149503,388111,524287],1,6543350604496339049098492914077455501443348521019160657920,3273177102406924503046858860495749331409749839034120180415⟩
private def pick155 (s : State) : Option Offer :=
  if s.den=34612851362099911725506458279393530131104897918646985593077573036335415 then some ⟨4194271,34274315,34274315,19856406578566980169457776613874,[(31,42308317456513179427859076822827),(16381,21155377148701529379429711243972),(131071,41439065621095223669053358556128),(149503,19856406578566980169457776613874),(524287,40564901414425672137713545389419),(3104887,109595768386001438849405294568551),(3405823,19856406578566980169457776613874)]⟩ else 
  if s.den=145175678695366158852851698273970181016519471298141410910463065336683577407465 then some ⟨4194271,43073995,43073995,15799898148334672159541951352865,[(31,18697404198868781923305582250069),(16381,23183631363817683384387623874477),(149503,15799898148334672159541951352865),(524287,40564901414425672137713545389419),(3104887,109595768386001438849405294568551),(3405823,15799898148334672159541951352865),(4194271,20282570392060316055143472046468)]⟩ else none
private def state156 : State := ⟨1048573,[31,127,191,1663,131071,149503,393143,1048573],0,6950144871737944191473732880817444748330857161387752830229544960,3476664400644076493321548645701861027043662496022581680187477835⟩
private def state157 : State := ⟨524287,[31,127,191,1663,16381,131071,149503,524287],1,16859439039494627965892559142921258557950665068380160,8433610751581182968395275734250637913920888197021265⟩
private def pick157 (s : State) : Option Offer :=
  if s.den=8433610751581182968395275734250637913920888197021265 then some ⟨1136831,10093337,10093337,132035370079019128741410660458394,[(31,91289372553237554752621086658855),(127,135199065837716640163369696966423),(191,167742732551492166270339771393455),(1663,367911469900930780788564162290550),(16381,67427128792180121096397476361241),(131071,162260592151167408613834878265715),(149503,67427128792180121096397476361241),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=6632452936976741303018065090962463425282718025671630455215 then some ⟨1048573,28499713,28499713,23879704818145955607579248775718,[(31,41873691538804201548456217689478),(127,126660162340750966748231048735078),(191,141699568815992246818361333485021),(1663,393954633636430700240542600198983),(16381,23879704818145955607579248775718),(131071,162260592151167408613834878265715),(149503,23879704818145955607579248775718),(524287,40564901414425672137713545389419),(786431,23879704818145955607579248775718)]⟩ else 
  if s.den=8843256526617735768719139462490394149313767499415178904845 then some ⟨1136831,77518477,77518477,121537580179068275527274799317365,[(31,102017687629110738215795004476627),(127,127308908412125640704969574237268),(191,147839379345922634159919697055047),(1663,387814823106500312898984236628958),(16381,24788766249619512853738220704121),(131071,162260592151167408613834878265715),(149503,8779387317450482507889689510587),(1048573,39869910390027841211038904603630)]⟩ else none
private def state158 : State := ⟨149503,[31,127,191,1663,16381,131071,149503],1,32156828001965766841683500562517659297849016320,16085866618056871462377048704718289627476722095⟩
private def pick158 (s : State) : Option Offer :=
  if s.den=6243101779000670440134618749836920105609618089012545 then some ⟨786431,9755871,9755871,111662371316128341747015873558624,[(31,111662371316128341747015873558624),(1663,199823929096082216547649646653154),(16381,69759505208902098738979760481001),(131071,162260592151167408613834878265715),(149503,69759505208902098738979760481001),(388111,219191536772002877698810589137101)]⟩ else 
  if s.den=4909768775161276254905508358052998915574677563360224776895 then some ⟨786431,29770225,29770225,22860584152181480889941181662670,[(31,41873691538804201548456217689478),(1663,199823929096082216547649646653154),(16381,22860584152181480889941181662670),(131071,162260592151167408613834878265715),(149503,22860584152181480889941181662670),(388111,219191536772002877698810589137101),(786431,22860584152181480889941181662670)]⟩ else none
private def state159 : State := ⟨1048573,[31,1663,16381,131071,195071,223087,1048573],0,5145890487569358166552052331664390368727843299059359025788354560,2574122966176784501436413137131763304638589412718518809672488355⟩
private def state160 : State := ⟨507901,[73,191,1663,16381,131071,195071,507901],0,5411864163844110536003374291483636883566361054280721367040,2707174566812857048846069744300982640322418888352734993165⟩
private def state161 : State := ⟨8126431,[16381,195071,524287,892351,3405823,4194271,8126431],0,578697733913390832934699257730087154908502681326823741364111886318235835699214417920,289481231269665756316148205600525284094997988268794562210542456220230059204208602415⟩
private def state162 : State := ⟨650511871,[1048573,12484543,65011447,67108351,153064063,650511871],0,328011480768763213741102582940217842291346554210287498412076984979791205239479232092184353964598950567416541657169920,164080731871167785829009937980316280749271038987125652707505547688102992602309508331306574426389943075576137443446145⟩
private def state163 : State := ⟨153064063,[1048573,1270531,12484543,65011447,67108351,153064063],0,504235963842275908134544519027959942122849610668270014927686031500730558902819274130302657973010753241743360,252233263043969547834754176192914211629000447536991454391929993984849190557368796012804160535280905082170495⟩
private def state164 : State := ⟨12484543,[73,16381,131071,1048573,1270531,8126431,12484543],0,755082082101990842312750730131678349178132485559121007147458082844930605363694141440,377713685861025745982165676298965021597562267793667848131978074893371403058539487545⟩
private def pick164 (s : State) : Option Offer :=
  if s.den=25347742608265452981408013945223325606091789411453457529855478974248655689814941477529988295 then some ⟨153064063,1426349121,1426349121,477137556171899465086675098014,[(73,555684046534244466363842535692),(16381,477137556171899465086675098014),(1048573,555684046534244466363842535692),(1270531,1046198793946491594268294004941),(8126431,2617095757796643917699068363551),(12484543,477137556171899465086675098014),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=1647893425146891258431799083975147135804179244457867647168950388993980844199652507674542524951012865 then some ⟨612366631,3652094757,2147483646,186349144566261024570329683498,[(73,186686941272215925301471038005),(16381,186349144566261024570329683498),(1048573,316913557049165736464488099147),(1270531,1046198793946491594268294004941),(12484543,186686941272215925301471038005),(65011447,327136972555075027804766477545),(67108351,186349144566261024570329683498)]⟩ else 
  if s.den=541760318420413630385861929404976554761191686354675958810215452051694901702301471773162291851616630717760143217996705 then some ⟨612366631,30180666625,2147483646,22549691903694884901395023937,[(16381,22549691903694884901395023937),(1270531,1046198793946491594268294004941),(12484543,22549691903694884901395023937),(65011447,327136972555075027804766477545),(536866807,22549691903694884901395023937),(612366631,22549691903694884901395023937)]⟩ else 
  if s.den=575507384838575626594208552890435362975937142597545338103754689447242005627059086779686873661545396687244089389264905 then some ⟨1301023741,5574959353,2147483646,122075281764278887815372600236,[(73,186686941272215925301471038005),(16381,122075281764278887815372600236),(1048573,316913557049165736464488099147),(12484543,186686941272215925301471038005),(65011447,327136972555075027804766477545),(536866807,122075281764278887815372600236),(650511871,130774849092536127044755626941)]⟩ else 
  if s.den=748748770795810342823016300415710579057646634243108893196856772210944016293259463910151859179738159839367312157359831943109605 then some ⟨1301023741,12656401685,2147483646,53772371546050288536393684701,[(73,186686941272215925301471038005),(16381,53772371546050288536393684701),(1048573,316913557049165736464488099147),(12484543,186686941272215925301471038005),(65011447,327136972555075027804766477545),(536866807,53772371546050288536393684701),(1301023741,65387424583961894060343765375)]⟩ else none
private def state165 : State := ⟨16252861,[73,16381,131071,195071,1048573,1270531,16252861],0,982995044038158469013597809998459698454344884803913268315498737580101005575580549120,491722286838766686683641300755508066245370573620136533300269726035590989216458876715⟩
private def state166 : State := ⟨1270531,[73,16381,131071,195071,253951,1048573,1270531],0,7442546808794494150074086157446503569296524430978654989507458949447680,3722975852658185523373950762249098296146655408215536504509093909243865⟩
private def pick166 (s : State) : Option Offer :=
  if s.den=3722975852658185523373950762249098296146655408215536504509093909243865 then some ⟨32505727,295937285,295937285,2299692429231676322659881180108,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(195071,2299692429231676322659881180108),(253951,2299692429231676322659881180108),(1048573,2299692429231676322659881180108),(1270531,16739181475113551862219736750398)]⟩ else 
  if s.den=121018036694099202938145762389111095210708332662527786774106875631243852114855 then some ⟨32505727,1016322361,1016322361,669634714296989601438818696683,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(195071,669634714296989601438818696683),(1048573,669634714296989601438818696683),(1270531,16739181475113551862219736750398),(32505727,669634714296989601438818696683)]⟩ else none
private def state167 : State := ⟨524287,[73,191,1663,16381,131071,195071,253951,524287],0,5586462425297598797996733819778959355173321436865243381760,2794513954708914500204487425758817733272271627182837543855⟩
private def pick167 (s : State) : Option Offer :=
  if s.den=2493687321998454563171974558863306763103244858788232265096553105 then some ⟨4194271,41695209,41695209,16322372525866867028457615234968,[(1663,16322372525866867028457615234968),(16381,20286125313283573620623992977273),(131071,16322372525866867028457615234968),(195071,54512591158079882059489984883990),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(892351,16322372525866867028457615234968)]⟩ else 
  if s.den=3550516609390271848859307613536776453472152542756237767431637005 then some ⟨2541061,180455557,180455557,3771370331598471788412418991695,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(195071,54512591158079882059489984883990),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1270531,16739181475113551862219736750398)]⟩ else 
  if s.den=8493057636070742515706063907991504029832582714692713577807937785730415 then some ⟨8126431,63180725,63180725,10771714535435877428230670269510,[(16381,20286125313283573620623992977273),(131071,10771714535435877428230670269510),(195071,54512591158079882059489984883990),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(892351,10771714535435877428230670269510),(3405823,10771714535435877428230670269510)]⟩ else 
  if s.den=9022079285973853574534281063761374711636401412448708297547602959562305 then some ⟨4194271,89615245,89615245,7594296415100766916686432256739,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(195071,54512591158079882059489984883990),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(2541061,7594296415100766916686432256739)]⟩ else 
  if s.den=9979919252208611512646318040988776115086597936118727669294708862092045 then some ⟨4194271,108584713,108584713,6267592509471171387879887059826,[(73,17781839485836183171706410193153),(191,6267592509471171387879887059826),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(195071,54512591158079882059489984883990),(253951,83747073910914993044516376177921),(1048573,6267592509471171387879887059826),(3405823,6267592509471171387879887059826)]⟩ else 
  if s.den=10459200417725780019129880904978160520587809917114577730758784888261455 then some ⟨8126431,57601077,57601077,11815139044047334860192791444916,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(195071,54512591158079882059489984883990),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(892351,11815139044047334860192791444916),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=12290270487303733992564670864016137945219226076082824039951690922785965 then some ⟨4194271,50508479,50508479,13474267040230550734397470469534,[(73,17781839485836183171706410193153),(191,13474267040230550734397470469534),(1663,13474267040230550734397470469534),(16381,20286125313283573620623992977273),(195071,54512591158079882059489984883990),(253951,83747073910914993044516376177921),(1048573,13474267040230550734397470469534),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=35622185344300069282092988373435433598709936535336922470706077024493293452465 then some ⟨12484543,651831997,651831997,1044079973020834886886887841537,[(16381,20286125313283573620623992977273),(195071,1044079973020834886886887841537),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(892351,5958319177362271839108966905623),(3405823,1044079973020834886886887841537),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=37841045508860840805915473571583484873149920988592656199863282212806348554655 then some ⟨8126431,127430361,127430361,5340679634752638948631317264051,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(195071,54512591158079882059489984883990),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(2541061,5340679634752638948631317264051),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=41858485901880265217758585016096034985000380212122632020220387833715663674195 then some ⟨8126431,160535641,160535641,4239337318507837938160717935923,[(73,17781839485836183171706410193153),(191,5958312604596540810416885451761),(16381,20286125313283573620623992977273),(195071,54512591158079882059489984883990),(253951,20936764613160060689822747378833),(1048573,4239337318507837938160717935923),(3405823,4239337318507837938160717935923),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=47744837210151464791093478738391380157035457225906044097211010491038464895155 then some ⟨8126431,67348791,67348791,10105077221681335406997123598901,[(191,10105077221681335406997123598901),(16381,20286125313283573620623992977273),(195071,54512591158079882059489984883990),(253951,20936764613160060689822747378833),(1048573,10105077221681335406997123598901),(3884767,10105077221681335406997123598901),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=84995970509819728246637657212522577977480916732547335023147843038299424017105 then some ⟨12484543,143445397,143445397,4744416677531150943287146501213,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(195071,4744416677531150943287146501213),(524287,40564901414425672137713545389419),(892351,5958319177362271839108966905623),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else 
  if s.den=307512645295617511411256487811796750561196585569250007714911172335898107891353586305 then some ⟨12484543,488732761,488732761,1392508929520844883420346799432,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(195071,1392508929520844883420346799432),(524287,40564901414425672137713545389419),(2541061,1392508929520844883420346799432),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else 
  if s.den=340160097446102745553815115790938317679191624767579932650711586523929814467552148045 then some ⟨12484543,213176141,213176141,3192499548257968169743485575450,[(73,17781839485836183171706410193153),(191,5958312604596540810416885451761),(16381,20286125313283573620623992977273),(195071,3192499548257968169743485575450),(1048573,3192499548257968169743485575450),(3405823,3192499548257968169743485575450),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else 
  if s.den=3839154843236884532766822306115352439641532903992481199067140272207930371588243176428983615 then some ⟨16252861,198971809,198971809,3420407831955113434822061726662,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(2541061,3420407831955113434822061726662),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145),(12484543,3420407831955113434822061726662)]⟩ else 
  if s.den=4246743363450059909284663627141948437413528044650716675114912782556222297702176897010168435 then some ⟨16252861,135511683,135511683,5022184942104784625298685242243,[(73,17781839485836183171706410193153),(191,5958312604596540810416885451761),(16381,20286125313283573620623992977273),(1048573,5022184942104784625298685242243),(3405823,5022184942104784625298685242243),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145),(12484543,5022184942104784625298685242243)]⟩ else 
  if s.den=17246493450332371657431478445478161201530198041615523514097388531031322670117690763132780915 then some ⟨16252861,199829841,199829841,3405721239811610153494288247288,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(892351,5958319177362271839108966905623),(4194271,20282570392060316055143472046468),(12484543,3405721239811610153494288247288),(16252861,3405721239811610153494288247288)]⟩ else 
  if s.den=69021729588826304147276247363693915222449270829309891671024836482009505689654100504517583160642535 then some ⟨16252861,342392625,342392625,1987673460670704945606667827217,[(73,17781839485836183171706410193153),(191,5840580876357540070696124037781),(16381,20286125313283573620623992977273),(1048573,1987673460670704945606667827217),(3405823,1987673460670704945606667827217),(4194271,20282570392060316055143472046468),(12484543,1987673460670704945606667827217),(16252861,1987673460670704945606667827217)]⟩ else none
private def state168 : State := ⟨195071,[31,73,191,1663,16381,131071,195071],0,41958052975167661529730868884654891070138613760,20988783416058353163731518885093285592406250415⟩
private def pick168 (s : State) : Option Offer :=
  if s.den=8360893521989517869557645390397724806469472806750911846781467105 then some ⟨3405823,62846869,62846869,10828936185219933978361741694142,[(31,50106059166229693586483646635408),(16381,25669112345375052474977728703838),(131071,162260592151167408613834878265715),(195071,54512591158079882059489984883990),(223087,21910684407979439200062863859437),(524287,40564901414425672137713545389419),(3405823,10828936185219933978361741694142)]⟩ else none
private def state169 : State := ⟨393143,[127,1663,131071,223087,253951,393143],0,4790710084670502087010788495195889338422325202724082155520,2396455084840918244000132870513592195544918490453035392215⟩
private def state170 : State := ⟨1689607,[16381,131071,223087,507901,524287,1689607],1,5482568109115031963453020106560110963342786740663852772374268755312640,2742537683464143927500920674395690465551525759723294616216571548701045⟩
private def pick170 (s : State) : Option Offer :=
  if s.den=705251049575717988446880192414798296537659481161604130997710309154196648024761522878672339595 then some ⟨195033983,2643209637,2147483646,505090615224348553784885575589,[(507901,257476639126628958687755122945),(524287,422551007077578888311615624399),(1689607,257476639126628958687755122945),(33548287,257476639126628958687755122945),(67108351,1267660295320767004035539524237),(114220543,744792396201729796681811441121)]⟩ else none
private def state171 : State := ⟨3405823,[127,16381,131071,223087,507901,3145721,3405823],0,34764870787712114047269011785874112261701740429938043506532242056062162698240,17390384291572137759056831188833148582601630345742466089215589244277455839605⟩
private def state172 : State := ⟨4194271,[127,1663,16381,223087,507901,3145721,4194271],0,42812935761953308218295218015129902362574308665555559422398221385768600862720,21416258129972274487199438845535542786192095922738086796195914677652023896085⟩
private def state173 : State := ⟨33554167,[127,16381,223087,507901,3405823,16777183,33554167],1,26094105463716136288725875104058344080613939461487213839681453914995972197930543476511866880,13053018951837050512009019027391336336141153098790546097525976015808160520499450257550956155⟩
private def pick173 (s : State) : Option Offer :=
  if s.den=99254291152303077180494466690840576351278210163779834592626901508717204229876161082681983322035666039279195 then some ⟨201325001,2624181941,2147483646,852332617437873818768046534244,[(507901,259343577977117451295938635859),(3405823,260187331680209531666882282967),(16777183,259343577977117451295938635859),(33554167,633830307042730286126058675436),(66572383,851488863734781738397102887136),(114220543,744792396201729796681811441121)]⟩ else none
private def state174 : State := ⟨16777183,[127,16381,223087,507901,3405823,4194271,16777183],1,777671062018767274716091160539529517781932171928304520609226666415807782744919900160,389013351213190615401330601573012864129249672590308860819759763841199232289076055965⟩
private def pick174 (s : State) : Option Offer :=
  if s.den=389013351213190615401330601573012864129249672590308860819759763841199232289076055965 then some ⟨66572383,1188754049,1188754049,4152151343179421138006331413496,[(127,2237219554486326906689585186148),(16381,572502557963423539873679298706),(223087,5958339208737749878010114983201),(507901,3038195846254378919747829276640),(3405823,572502557963423539873679298706),(4194271,572502557963423539873679298706),(16777183,2608665290573597216672022755778)]⟩ else 
  if s.den=437906426012668547810375516919385412718391876669164593366531433333448706083784940582543394212356485 then some ⟨799014911,5203579309,2147483646,303839284618655660249353978796,[(127,159704012702132058033561455671),(223087,130787808435010618750761354998),(507901,218091714311902875915704746656),(3405823,216535378741763403084410587138),(16777183,130787808435010618750761354998),(33548287,130787808435010618750761354998),(33554167,633830307042730286126058675436)]⟩ else none
private def state175 : State := ⟨4194271,[127,16381,223087,507901,524287,3405823,4194271],1,46352895814861854928460649924297755677110781638223942743265298062881576714240,23187048219786993764169503400720661158029311153744276427083126162550604132355⟩
private def pick175 (s : State) : Option Offer :=
  if s.den=23187048219786993764169503400720661158029311153744276427083126162550604132355 then some ⟨33554167,315203595,315203595,5218224558947782899220848666550,[(127,8409851731033238268780412383579),(16381,4872174368788068435213966831117),(223087,5958339208737749878010114983201),(507901,2637707700370352913218707231394),(524287,2159127448536482989436555172741),(3405823,2159127448536482989436555172741),(4194271,2159127448536482989436555172741)]⟩ else 
  if s.den=778022088203785493190902133414848984846928897347698126528510538140292117007929773285 then some ⟨33554167,823896689,823896689,4976452634063725469453894846340,[(127,8651623655917295698547366203789),(16381,4312727903865436256759535066913),(223087,5958339208737749878010114983201),(507901,2851910578288856986473847636159),(524287,826031640772714559272551239569),(3405823,826031640772714559272551239569),(33554167,1690214165756555139517569141596)]⟩ else 
  if s.den=26101308307399910212004930560713643805303421716814115538140785216054966205219609310010112795 then some ⟨49938431,594426293,594426293,2017385706435737299747734495716,[(127,2474121930030761833103624554334),(223087,5958339208737749878010114983201),(507901,2801293470709943993333789908454),(524287,1144910213185803554162011495787),(3405823,1144910213185803554162011495787),(33548287,1144910213185803554162011495787),(33554167,1690214165756555139517569141596)]⟩ else none
private def state176 : State := ⟨4194271,[127,1663,16381,223087,507901,524287,4194271],1,13609891707516846122542048539295558336869662565718000326283829717237760,6808060260262202047543135213051488922950285776373075296949702366373885⟩
private def pick176 (s : State) : Option Offer :=
  if s.den=6808060260262202047543135213051488922950285776373075296949702366373885 then some ⟨12482321,190242117,190242117,15192683536788157140647525671704,[(127,7581089882017643776149416932553),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(223087,5958339208737749878010114983201),(507901,12723058149475516761603151599594),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=82987687933878124109378894485122329559440031356250095220429921808305535195355 then some ⟨16777183,106357895,106357895,6398817256037992543259240086160,[(127,6398817256037992543259240086160),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(223087,6398817256037992543259240086160),(524287,6398817256037992543259240086160),(4194271,20282570392060316055143472046468),(12189623,13957871415662727187137034285999)]⟩ else 
  if s.den=1392299627213565187879761729114588100405034783589546041280578136853632883885411584965 then some ⟨16777183,129090063,129090063,5272014886551546008051364998277,[(127,5272014886551546008051364998277),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(223087,5958339208737749878010114983201),(4194271,20282570392060316055143472046468),(12189623,13957871415662727187137034285999),(16777183,5272014886551546008051364998277)]⟩ else none
private def state177 : State := ⟨524287,[127,1663,16381,131071,223087,507901,524287],1,3244875799069980707627461580769096123682408428856783805695918080,1623180824572900045691643485376001913789138988962104570007446435⟩
private def pick177 (s : State) : Option Offer :=
  if s.den=5528266585489348152317650290293750966027066718803881872936471239591005 then some ⟨12482321,656953837,656953837,14920873689803522356516416815837,[(127,9521051324261913448770166718904),(16381,20286125313283573620623992977273),(131071,10921219482214450833432530156539),(223087,6047880596565006945394652132547),(507901,12994867996460151545734260455460),(524287,40564901414425672137713545389419),(3405823,1035939963376569679623850366314)]⟩ else 
  if s.den=67387485520612424492498733284521383531755751098066330967629487360957025141115 then some ⟨16777183,127080273,127080273,5355392444285014456388122607067,[(127,7828190387428356113249409393582),(16381,20286125313283573620623992977273),(131071,12614080419048008168953287481862),(223087,5958339208737749878010114983201),(524287,5355392444285014456388122607067),(3405823,5355392444285014456388122607067),(12189623,13957871415662727187137034285999)]⟩ else 
  if s.den=1130572176489164917784333375582606318925452547474709780782486985650963065928087179045 then some ⟨16777183,321887309,321887309,2114295018204265166995910406843,[(127,7706226412638350583607869520270),(16381,20286125313283573620623992977273),(131071,12736044393838013698594827355174),(223087,5958339208737749878010114983201),(3405823,2114295018204265166995910406843),(12189623,13957871415662727187137034285999),(16777183,2114295018204265166995910406843)]⟩ else none
private def state178 : State := ⟨8126431,[1663,16381,223087,780287,1048573,4194271,8126431],0,178167573439056122469531408397811633358338038186821420536449404632845920159840337920,89124522817832656990305508771412687223613182012756706736454009870782793483870838685⟩
private def pick178 (s : State) : Option Offer :=
  if s.den=661806869165339125119629442207060332608141638811606702357168130813953912588789444059852614589866885 then some ⟨199753471,10352379581,2147483646,65739932400753121778982923759,[(1663,65739932400753121778982923759),(16381,65739932400753121778982923759),(780287,65739932400753121778982923759),(1048573,316913557049165736464488099147),(4194271,65739932400753121778982923759),(65011447,327136972555075027804766477545),(114220543,744792396201729796681811441121)]⟩ else none
private def state179 : State := ⟨1048573,[1663,16381,131071,223087,253951,780287,1048573],0,5227236724396854580448907174923341051676693045930889373268016868884480,2614814458813838810553093688775043208467113196318080536353764501230685⟩
private def pick179 (s : State) : Option Offer :=
  if s.den=21249109277353002939081787698365863155626611159068335531121858809500576735235 then some ⟨16252861,133574655,133574655,5095013974334254705181527250537,[(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(223087,5958339208737749878010114983201),(780287,5095013974334254705181527250537),(1048573,5095013974334254705181527250537),(8126431,10468383272722113071085193442145)]⟩ else none
private def state180 : State := ⟨114220543,[127,1663,16381,786431,1048573,8126431,33554167,114220543],0,688217343213149290327685893063412301114089683344118135721042615698496431549306616018935223376936960,344266015268658180497207398677847854035545501944915167798500853135063952449749426424300049570556805⟩
private def state181 : State := ⟨8126431,[127,1663,16381,223087,786431,1048573,4194271,8126431],0,179570467718103808473228506101731409998954873133174345107602549551214785672909946880,89826291613407572174780499442654883428729862657553271598086682767609332287112341405⟩
private def state182 : State := ⟨1048573,[127,1663,16381,131071,223087,253951,786431,1048573],0,5268396068683443986594174160552658697752887479363416061246505190686720,2635403575427280051599065501228453127474891031240587622612227770637405⟩
private def pick182 (s : State) : Option Offer :=
  if s.den=11053596789710953329300464058902965327427238680492490688481411183779119306755 then some ⟨33548287,1461993721,1461993721,465504553177131550024454048161,[(127,5111464494705003397105042860443),(1663,12488988692968542870679660711749),(16381,5111464494705003397105042860443),(223087,5958339208737749878010114983201),(253951,465504553177131550024454048161),(786431,465504553177131550024454048161),(1048573,465504553177131550024454048161),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=21416425312863086856996245460213439577158906197895479714612308734368697751555 then some ⟨16252861,143100133,143100133,4755863740824593971039490332714,[(127,7706226412638350583607869520270),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12736044393838013698594827355174),(223087,5958339208737749878010114983201),(786431,4755863740824593971039490332714),(1048573,4755863740824593971039490332714),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=348078183726845262717686854986730063779462477346433724329913522748780367307035948855 then some ⟨16252861,366977633,366977633,1854512843952745553096826516573,[(127,7706226412638350583607869520270),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,12736044393838013698594827355174),(223087,5958339208737749878010114983201),(786431,1854512843952745553096826516573),(1048573,1854512843952745553096826516573),(16252861,1854512843952745553096826516573)]⟩ else none
private def state183 : State := ⟨1338521,[127,1663,16381,131071,253951,1048573,1338521],0,8966908827014034031962085960046470420117175362462969961969750240133120,4485508619554033757502479879060986035190396383188331316042401339445355⟩
private def pick183 (s : State) : Option Offer :=
  if s.den=520703035462601253558236720890085566831783980160729874321525611359418525274004329080574165 then some ⟨8126431,794225761,794225761,856890782521315028116733693890,[(127,5111464494705003397105042860443),(16381,20286125313283573620623992977273),(1048573,856890782521315028116733693890),(1338521,856890782521315028116733693890),(3405823,856890782521315028116733693890),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else none
private def state184 : State := ⟨524287,[127,1663,16381,131071,223087,253951,524287],1,6388783267382252299907189931855153402984056823672251351040,3195860659012091028943915222407520193480892908189006459935⟩
private def pick184 (s : State) : Option Offer :=
  if s.den=3195860659012091028943915222407520193480892908189006459935 then some ⟨1689607,30443493,30443493,130318606368384610138807661256721,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(16381,22355014710101660375396122083085),(131071,162260592151167408613834878265715),(223087,60775303702944561952709337374833),(253951,93007015665367634202042180039180),(524287,95287588021991421189092242926098)]⟩ else 
  if s.den=2513323893927537759983392192273168513279372090679988539293141985 then some ⟨3405823,58985937,58985937,11537745578948367420640435276354,[(127,49873700241238686541100567180855),(1663,50824943355258861991139792616250),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(223087,11537745578948367420640435276354),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(786431,11537745578948367420640435276354)]⟩ else 
  if s.den=3351093198802285326492808016505520671838840319418471070713422755 then some ⟨3405823,143356765,143356765,92413575442325370655982232021127,[(127,51588372882548955095320585744292),(1663,49110270713948593436919774052812),(16381,26604674305580924272914994392831),(131071,162260592151167408613834878265715),(223087,34697706266985411226630265212488),(253951,83747073910914993044516376177921),(1048573,44498986708724144979441314899081)]⟩ else 
  if s.den=4277726605161523096153038347412136336898238256362057115758656135 then some ⟨1689607,38283045,38283045,17777183968565638572552136719103,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1338521,17777183968565638572552136719103)]⟩ else 
  if s.den=5399748540491442087140841767186302971546671023926502637751395545 then some ⟨3047411,17682013,17682013,119668496038076554486983401774475,[(16381,38489098149734248409768119436602),(131071,162260592151167408613834878265715),(223087,63555640854655390941306248616808),(253951,83747073910914993044516376177921),(524287,96677756597846835683390698547086),(1689607,38489098149734248409768119436602)]⟩ else 
  if s.den=17811096138345308072837436379890444001493796297664421756704599208630668951545 then some ⟨4194271,410660113,410660113,1657245766748904895291715888813,[(16381,20286125313283573620623992977273),(223087,5958339208737749878010114983201),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(786431,1657245766748904895291715888813),(1689607,1657245766748904895291715888813),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=47870180828481746269994563289703831716138123146863457969123578905424826150915 then some ⟨4194271,35022881,35022881,82815764337130088208435956404411,[(127,19432003147938541290385254567251),(16381,20286125313283573620623992977273),(223087,44295517372180693674176540829205),(253951,83747073910914993044516376177921),(1048573,50220944979913918462158726548464),(3405823,19432003147938541290385254567251),(4194271,20282570392060316055143472046468)]⟩ else none
private def state185 : State := ⟨223087,[31,127,1663,16381,131071,223087],1,47984016784183292709074598495631819733509079040,24003182051346483240652753887142659867192628255⟩
private def pick185 (s : State) : Option Offer :=
  if s.den=12584556308154293658792110377228363713790821489929185 then some ⟨786431,6092399,6092399,254222848310774933107741839816939,[(31,111707183630270592409779663949052),(127,157339093256761875820060790760328),(1663,245455838722573499957930773464430),(16381,111707183630270592409779663949052),(131071,162260592151167408613834878265715),(223087,254222848310774933107741839816939),(524287,649039583206376793321535588270083)]⟩ else none
private def state186 : State := ⟨4194271,[16381,242797,388111,507901,4194271],1,10965052560879766151149761938277287354679907240074948833127865295831040,5485033782909634103769400564521220558392723294330564867757752219534055⟩
private def state187 : State := ⟨507901,[16381,131071,242797,388111,507901],1,2614292196805492383696088841705375177070039148647238146006712320,1307744249932737799672315061311303098534339649090524877328563705⟩
private def state188 : State := ⟨2913563,[16381,131071,253951,388111,524287,2913563],0,7862645288985684732274156763386294570015900265836488898886923053957120,3933120514262878970929923273359452781491156725118531747875621659303105⟩
private def state189 : State := ⟨3104887,[16381,131071,242797,253951,524287,3104887],1,8378958899144890826843426828707708282676312771777975134332803654615040,4191395468080878120505270242123204910402051759575167134901938041802645⟩
private def state190 : State := ⟨32505727,[16381,131071,242797,388111,3145721,32505727],0,275946161877464905250197781050375766077257564662633220333099671319993416417280,138036177943254983117650265859069871233784563172390834954292431406657757781445⟩
private def state191 : State := ⟨198712831,[242797,524287,4194271,33548287,65011447,198712831],1,39864537762963319583408034534493355862358005503451658155886523728222959245052284426892450257971445760,19941382927493522512811950290720178854812663699967948723462448199343154928920322691057975113104903765⟩
private def state192 : State := ⟨33548287,[242797,388111,524287,4194271,8126431,33548287],1,3085822779698976313249774915649921121274798965759993394298670836516608471545843548160,1543616918837963466423520593199930514930530835781654278137321229200936280644321777645⟩
private def pick192 (s : State) : Option Offer :=
  if s.den=12475059805220626154254716806348932692578566821727927270543659250121512456046201044516992155945525845 then some ⟨6441271103,85360987857,85360987857,13204693752889799156546918931,[(388111,53513524320118514632382472736),(524287,7972784183121041957867898798),(4194271,7972784183121041957867898798),(33548287,7972784183121041957867898798),(65011447,20446060766264490279258477749),(124312063,7972784183121041957867898798)]⟩ else none
private def state193 : State := ⟨198712831,[16381,242797,524287,33554167,65011447,198712831],1,39871524810470668522321115262876956865558844397894209017198928485196607229723243118806330561118863360,19944878048767931006824635178854986889919383111977146437148811953039793381756440716917936931532922365⟩
private def state194 : State := ⟨65011447,[16381,242797,388111,524287,33554167,65011447],1,200648968711143266894415330273572654158332585174440113747656359128315413620209706028477972480,100370358312533582729867278569721483611289213186123579695509506142760320201751042019616422915⟩
private def pick194 (s : State) : Option Offer :=
  if s.den=100370358312533582729867278569721483611289213186123579695509506142760320201751042019616422915 then some ⟨794851327,8499352689,2147483646,490178591879999339387625940261,[(16381,80072537138348763365071979174),(242797,215327706743189665517092610897),(388111,80072537138348763365071979174),(524287,354923422275158437235605308538),(33554167,633830307042730286126058675436),(65011447,327136972555075027804766477545)]⟩ else 
  if s.den=12477246305880248425930973115197766963140052180813825164893698544717707918820248245858204001244123645 then some ⟨5966979023,84316674333,84316674333,13204693752889799156546918931,[(16381,8071531986117677928680660063),(388111,53513524320118514632382472736),(524287,8071531986117677928680660063),(33554167,8071531986117677928680660063),(65011447,20446060766264490279258477749),(124312063,8071531986117677928680660063)]⟩ else none
private def state195 : State := ⟨124312063,[16381,388111,524287,8126431,33554167,124312063],1,383672233234270359696458995645651536516776344706096233764335431599156657918801941916958064640,191923836211186753402534989187331378166987302725531169378428056596213093346780117751543109035⟩
private def state196 : State := ⟨8126431,[16381,242797,388111,524287,4194271,8126431],1,91981527632616493373664102193528358921766707313350636381167075843530628792320,46011795440940500670675691822951512097488936939810198897407823809332985634835⟩
private def pick196 (s : State) : Option Offer :=
  if s.den=46011795440940500670675691822951512097488936939810198897407823809332985634835 then some ⟨65011447,670944615,670944615,1014338171328607990879767646490,[(16381,1014338171328607990879767646490),(242797,5474647615787090129087788881369),(388111,3424865590419485882852904942593),(524287,1014338171328607990879767646490),(4194271,1014338171328607990879767646490),(8126431,2617095757796643917699068363551)]⟩ else 
  if s.den=2144932926341618461396404151251442567333420015568681657635035162899623405997772796205 then some ⟨65011447,5961935737,2147483646,114151638639488563633061718603,[(16381,114151638639488563633061718603),(388111,3424865590419485882852904942593),(524287,114151638639488563633061718603),(4194271,114151638639488563633061718603),(8126431,2617095757796643917699068363551),(46617023,3649765135910798072349801056383)]⟩ else none
private def state197 : State := ⟨12189647,[16381,242797,388111,524287,4194271,12189647],0,137972291448924740060496153290292538382650060970025954571750613765295943188480,69017695992407251249509155347847712062604078924874470915853538567418390723395⟩
private def state198 : State := ⟨33548287,[242797,388111,4194271,16777183,32505727,33548287],1,207085666265604760876132446873772824948454467246260436059733406318692237532333526570772725760,103590183677448737954712543638755556977385171131664081085423788007298490066540801298747912595⟩
private def state199 : State := ⟨16777183,[16381,242797,253951,388111,4194271,16777183],1,189897732940297945120902186432573223629819538718865706755921192248808403107840,94992292713889341072796756087052374970794157424662276978443462533667806683155⟩
private def pick199 (s : State) : Option Offer :=
  if s.den=3187387253434726169876581510803221927516647280851407960334947341912932707970298956885 then some ⟨33554167,824708089,824708089,7053858603056198170461309956809,[(16381,825218938578735010960646967613),(242797,7545202097172077392202242744254),(253951,1995617129784526676689864889908),(388111,3424865590419485882852904942593),(16777183,2947910703287599113060715997646),(33554167,1690214165756555139517569141596)]⟩ else none
private def state200 : State := ⟨524287,[16381,131071,242797,253951,388111,524287],1,2698634829708798135985396841595480507727271570432806315181998080,1349934947094975797993701620098639631781141071985926423377706835⟩
private def pick200 (s : State) : Option Offer :=
  if s.den=1349934947094975797993701620098639631781141071985926423377706835 then some ⟨12189647,520317337,520317337,19706987225049211678479937529241,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(242797,8292123845143748449866490545258),(253951,20936764613160060689822747378833),(388111,16824915960384170448535780316029),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=10970153202055971269065754650319808161534850022759664050655721532855885 then some ⟨16777183,246511117,246511117,19524818865950604629631165412295,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(242797,8656460563340962547564034779150),(388111,17007084319482777497384552432975),(524287,2760787189333440596623272024132),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=184048267808929006223858404801516430050963739709393048796372310153763695271955 then some ⟨18629327,154857803,154857803,6759592533296150358938950057390,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(242797,7839468166932125203724602643673),(388111,4394771982151115284302136295086),(8126431,10468383272722113071085193442145),(16777183,4394771982151115284302136295086)]⟩ else 
  if s.den=2991310913989297697024505536920779126834536577536945616453656461178009966101441813255 then some ⟨18629327,421191253,421191253,6252410700658847305457470452165,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(242797,8346649999569428257206082248897),(388111,3424865590419485882852904942593),(16252861,1615809276651518988042112106406),(16777183,3380408316876509177339177084637)]⟩ else none
private def state201 : State := ⟨388111,[16381,131071,242797,253951,388111],1,5147237452905269882174295123282395377592604771485912924160,2574801486771512164127093786606647946222471798816156844205⟩
private def pick201 (s : State) : Option Offer :=
  if s.den=2574801486771512164127093786606647946222471798816156844205 then some ⟨2913563,27556765,27556765,83747118568180284824461704842507,[(16381,24696829756391104940175278733318),(131071,162260592151167408613834878265715),(242797,24696829756391104940175278733318),(253951,139578503465571959516388136453393),(388111,219191536772002877698810589137101)]⟩ else none
private def state202 : State := ⟨8126431,[127,191,242797,393143,524287,4194271,8126431],0,93174098455078376012325822939699141330180593179288253363558840915583660195840,46608355071197856425536646759176179805630587989847752383013117576859707587355⟩
private def state203 : State := ⟨393143,[127,191,131071,242797,253951,393143],0,5213973082988903776635432766695526158243669379666327633920,2608184722705134888579344652812977198589427329815388768165⟩
private def state204 : State := ⟨524287,[127,191,16381,131071,253951,485593,524287],1,3376450306864034407711415245850980546000424390311941269052456960,1688998664723985103939737731753438358396179537732406372680111605⟩
private def pick204 (s : State) : Option Offer :=
  if s.den=1688998664723985103939737731753438358396179537732406372680111605 then some ⟨4657343,42901221,42901221,41213272165683916091342878536899,[(127,16699899345862021320289190009652),(191,31279544095222464366191792194186),(16381,21122496349732747998241103447194),(131071,15863528309412846942672079539731),(253951,83747073910914993044516376177921),(485593,15863528309412846942672079539731),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=7866246108161598955938009946817753864407937996801258692957109022765515 then some ⟨4657343,44589365,44589365,15262938457228016746296997386340,[(16381,20286125313283573620623992977273),(131071,15262938457228016746296997386340),(253951,83747073910914993044516376177921),(485593,15262938457228016746296997386340),(524287,40564901414425672137713545389419),(4657343,36531816902121592245295960886683)]⟩ else 
  if s.den=32993167930325057814521072917649247318624146509781612099367906618023739364565 then some ⟨8126431,133544877,133544877,5096150066781497929918713503803,[(16381,20286125313283573620623992977273),(253951,20936764613160060689822747378833),(485593,5096150066781497929918713503803),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(4657343,36531816902121592245295960886683)]⟩ else 
  if s.den=57568597085763146476588968669742660254298242913530546449827388007671600375605 then some ⟨9388031,140129857,140129857,13556006309191096945745957482288,[(127,13810798939584721455718123193905),(191,4856671864311378887132877148826),(16381,27155489792680972237355402790305),(485593,4856671864311378887132877148826),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else 
  if s.den=181094744793223930897481927112751550957811322996194224108697460830880714405148536205 then some ⟨16252861,142288507,142288507,4782991600592709338968250013781,[(127,5111464494705003397105042860443),(191,4782991600592709338968250013781),(16381,20286125313283573620623992977273),(485593,4782991600592709338968250013781),(3145721,4782991600592709338968250013781),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=540455774067654077779758012129572856489819787717755089517919463265049222145791383755 then some ⟨9388031,155045273,155045273,4389458128413092135525790682207,[(127,5111464494705003397105042860443),(16381,20286125313283573620623992977273),(485593,4389458128413092135525790682207),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961),(9388031,4389458128413092135525790682207)]⟩ else 
  if s.den=4498242985836420431852669147717733597222956915058955744631139686238433786896549730150260245 then some ⟨16777183,215793577,215793577,3153776601246463081367566444592,[(16381,20286125313283573620623992977273),(485593,3153776601246463081367566444592),(4194271,20282570392060316055143472046468),(4657343,36531816902121592245295960886683),(8126431,10468383272722113071085193442145),(16777183,3153776601246463081367566444592)]⟩ else none
private def state205 : State := ⟨24379247,[127,191,16381,131071,242797,1048573,24379247],0,90278921782711113571263387368380069391313070936814679293864693801722167951360,45160102061510467197953192859052038957475710501520002515322500938341888057035⟩
private def state206 : State := ⟨33548287,[191,242797,507901,1048573,33292033,33548287],1,4135964004468763279063688085940951700828801244890711041589974734295195685028825661440,2068927600815538039733306573959090997267131054880545265318896400852200515016508441755⟩
private def state207 : State := ⟨67108351,[127,191,242797,507901,1048573,33548287,67108351],1,8337061300346483460159875196857351459938371013323008083834909700626536183995113144320,4170436801775277977895632986902726495721744346280201474521205316630143052066199120485⟩
private def state208 : State := ⟨33548287,[127,191,131071,242797,507901,1048573,33548287],1,124232842140818529713855515284555809982315927134121965680738363246150586204160,62144826085434255088396271082606790557582682165446167415456316556342489358235⟩
private def state209 : State := ⟨1048573,[127,191,16381,131071,242797,507901,1048573],1,3703105271446892601907301954858495610336835284534399063246934187704320,1852399381388213803238188318903042368678397265572640636329846485346405⟩
private def pick209 (s : State) : Option Offer :=
  if s.den=1852399381388213803238188318903042368678397265572640636329846485346405 then some ⟨75090503,578467469,578467469,1744733730150361507069955672811,[(127,3684432804700125779736417032497),(191,3165280796227491127379624747724),(16381,1176496121758364474125249755166),(131071,1176496121758364474125249755166),(242797,5474647615787090129087788881369),(507901,2921826504566351429691060190217),(1048573,1176496121758364474125249755166)]⟩ else none
private def state210 : State := ⟨524287,[127,191,16381,131071,242797,253951,524287],1,6953237286424532444205272811960157139504245090161619107840,3478218723754224430623459835198279955428063291135593743485⟩
private def pick210 (s : State) : Option Offer :=
  if s.den=3647166241823138373892133149773366007703070609375922938387296905 then some ⟨1048573,39253561,39253561,162052006948844475112612762524945,[(127,27736611005374210752171711132514),(191,42256123850205761841752374075741),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(242797,71533114576586226868930521902687),(253951,115469073751960669250037751362301),(1048573,42437601747896839306554543762874)]⟩ else 
  if s.den=11936209105634339582100129375875699677998425218675729286997638941797186870185 then some ⟨4194271,138986893,138986893,4896610890077792637085204968670,[(191,4896610890077792637085204968670),(16381,20286125313283573620623992977273),(242797,5474647615787090129087788881369),(253951,83747073910914993044516376177921),(780287,4896610890077792637085204968670),(1048573,4896610890077792637085204968670),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=12030195124554323360366873785157643756038457058939047374751649317028866900905 then some ⟨4194271,151501725,151501725,4492125313041002846183759391938,[(127,5111464494705003397105042860443),(191,4492125313041002846183759391938),(16381,20286125313283573620623992977273),(242797,5474647615787090129087788881369),(253951,83747073910914993044516376177921),(786431,4492125313041002846183759391938),(1048573,4492125313041002846183759391938),(4194271,20282570392060316055143472046468)]⟩ else none
private def state211 : State := ⟨253951,[127,191,16381,131071,242797,253951],1,13262247631882729423914476035995783118256082706759680,6634188381085597069207246861353190057026138910817155⟩
private def state212 : State := ⟨393143,[31,131071,242797,388111,393143],0,7968456720896033197444915109736225933752311500917723627520,3986064953135890808626144541852158067980599526688142004565⟩
private def state213 : State := ⟨260046847,[485593,776221,1048573,33548287,67108351,260046847],1,2458948079676271327984079955405360190252779286839903120740681985993465883384723360642360715708989440,1230036217340221550101388247978393881815347359897780230447357702471406557289209055607955361614857235⟩
private def state214 : State := ⟨397425151,[31,485593,1048573,33548287,67108351,397425151],1,3757968311638410027247532067210937681605584108040410078055012190984583861254830345343163032991170560,1879843324583383116052540678420294914085001686733877810294527172081851175888527729757704220082484755⟩
private def pick214 (s : State) : Option Offer :=
  if s.den=3381589744185237081905831324312432233223594046743647031094078278281981292036678875473444067351340871288884117980772027229825365 then some ⟨2147483647,51710851029,51710851029,13160965644526115480781622912,[(485593,42770771894878697303418737877),(1048573,13160965644526115480781622912),(33548287,13160965644526115480781622912),(397425151,214054373684438027141752683497),(536866807,13160965644526115480781622912),(1560281087,109045213027690720348732051183),(2147483647,13160965644526115480781622912)]⟩ else 
  if s.den=7261887900013321698114141133473645164059717384186712407447274579131528314915640935914559608565821317977297257337705715047753381956263595 then some ⟨3179401207,38847730985,38847730985,17518776942330520695319554836,[(485593,42770771894878697303418737877),(33548287,17518776942330520695319554836),(397425151,53513593395862491736720303085),(536866807,17518776942330520695319554836),(1560281087,109045213027690720348732051183),(2147477503,17518776942330520695319554836),(2147483647,17518776942330520695319554836)]⟩ else none
private def state215 : State := ⟨33548287,[31,131071,485593,776221,1048573,33548287],1,140903308525094612226827277469925455347123819443024790633900119849051689356770672640,70483869631301760994606624741710210216623201780491626067082079629410248675338804755⟩
private def pick215 (s : State) : Option Offer :=
  if s.den=70483869631301760994606624741710210216623201780491626067082079629410248675338804755 then some ⟨99356287,3305927757,2147483646,1011445031245523531486933697525,[(31,2617085130276399994971479926596),(131071,678768672761354616209956823289),(485593,205861949766096152150958577304),(776221,1712434992707122150993084395549),(1048573,316913557049165736464488099147),(33548287,205861949766096152150958577304)]⟩ else none
private def state216 : State := ⟨1048573,[31,16381,131071,485593,776221,1048573],1,4200014871849633943372230424095723017136487544253369669233199615105596129280,2100967767185900162193277550705054187017751510844402459865747530698370640365⟩
private def state217 : State := ⟨786431,[31,16381,131071,388111,485593,524287,786431],0,4058139503992611474722145426263893971621109814625284592973895769784320,2029999613441712691124686474862968204781336142352212386243184512222555⟩
private def pick217 (s : State) : Option Offer :=
  if s.den=26436152095778205008086322798744163152462860903880730460664811908839924929865513235 then some ⟨6209773,78007257,78007257,8724377192776781356723634249357,[(31,16031635650451110141259987444710),(16381,25849399912235355166433218679836),(485593,8724377192776781356723634249357),(524287,40564901414425672137713545389419),(786431,8724377192776781356723634249357),(3104887,8724377192776781356723634249357),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=39139698772029015637682741288039313208841001724417462590021939698601408242697183305 then some ⟨6209773,133610589,133610589,5093643691982204546128819287396,[(31,44818868126077423363040211064159),(16381,25849399912235355166433218679836),(131071,38928514951530979733872224314796),(485593,5093643691982204546128819287396),(524287,40564901414425672137713545389419),(786431,5093643691982204546128819287396),(6209773,5093643691982204546128819287396)]⟩ else none
private def state218 : State := ⟨524287,[31,16381,131071,388111,485593,524287],1,5160191223135136254275188988067492131069322986126307923601653760,2581281273807508466889894313503623591620035505152025271439178405⟩
private def pick218 (s : State) : Option Offer :=
  if s.den=2581281273807508466889894313503623591620035505152025271439178405 then some ⟨3047423,31392345,31392345,98730336264355286426049895654256,[(31,41873691538804201548456217689478),(16381,21679321307212854819439236376370),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(485593,21679321307212854819439236376370),(524287,117615916371568103744324204667305)]⟩ else none
private def state219 : State := ⟨388111,[31,16381,131071,242797,388111],1,20268544657672591206898528553751871919073702004654080,10138969670414812952605399414086370781065921373871955⟩
private def pick219 (s : State) : Option Offer :=
  if s.den=5315729991592771038482627042613101077692708719343205671085 then some ⟨786431,16540769,16540769,168626262504355446619600194457838,[(31,78512653926549594978650457322973),(16381,41144685222426897257724185306230),(131071,162260592151167408613834878265715),(242797,64958859021075255361943089969793),(388111,219191536772002877698810589137101),(524287,649039583206376793321535588270083)]⟩ else none
private def state220 : State := ⟨67108351,[73,1663,388111,393143,507901,524287,67108351],0,148938564978283917787196763535006520399422772757600649879478203549572095016960,74503333849771627038102639209910469270935237849623531888324302017252168361115⟩
private def state221 : State := ⟨33554167,[73,393143,524287,776221,3405823,8126431,33554167],0,13211793856981510462789853492921084340978919249974710805840113457399312407990021470578911572131840,6608917569873871482155698234519858405614230411241323540213681235785865162579423316094537541974765⟩
private def state222 : State := ⟨3405823,[73,131071,253951,393143,524287,776221,3405823],0,11552043546109962377568551266701898573447000752562429391648037733663474974720,5778665203152616297898476714590700939117387388706023556392297937002693180795⟩
private def state223 : State := ⟨776221,[73,1663,131071,253951,393143,524287,776221],0,3391849827269395710867194331445752503196583485395143551648011680481280,1696701561752509246046690246260801262754226331992597253701175292140165⟩
private def pick223 (s : State) : Option Offer :=
  if s.den=7116426156113258707925497545874537173133431631712922875878482193740021994715 then some ⟨8126431,77673789,77673789,8761832564159795615567939074835,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(253951,20936764613160060689822747378833),(393143,8761832564159795615567939074835),(524287,40564901414425672137713545389419),(776221,8761832564159795615567939074835),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=57831146124249625075105708947218760994403885948332479559148049932156920678533812165 then some ⟨16252861,634507273,634507273,1072587758725150069204564050543,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(393143,1072587758725150069204564050543),(524287,40564901414425672137713545389419),(776221,6849740074240264243842097870522),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else none
private def state224 : State := ⟨3405823,[73,131071,253951,393143,1048573,3104887,3405823],0,48452690037274830760386264303722706379014461468469587347671798074153778432568197120,24237432650922991233460566913077231569566629736225301676176682191473227836817797645⟩
private def state225 : State := ⟨1048573,[73,1663,131071,253951,388111,393143,1048573],0,4581943749055269417933087994029283484991219434149930373689179384053760,2292021791102680651070914251988064175653566919236240297679658859532645⟩
private def pick225 (s : State) : Option Offer :=
  if s.den=29848398135258181462676682096244976069665921473425786450628599604827557624796597165 then some ⟨6209773,151254333,151254333,4499472645467134663353738202420,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(253951,83747073910914993044516376177921),(393143,4499472645467134663353738202420),(1048573,4499472645467134663353738202420),(3104887,4499472645467134663353738202420),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=185351776833576603276030168210845453783057558185799666204879310853868836994406039567093545 then some ⟨8126431,114291873,114291873,5954620534059118332296026112579,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(253951,20936764613160060689822747378833),(393143,5954620534059118332296026112579),(1048573,5954620534059118332296026112579),(4194271,20282570392060316055143472046468),(6209773,5954620534059118332296026112579)]⟩ else 
  if s.den=1506248425165458749737033115883829031831706215625386167236983582981516186885288066525255563987895 then some ⟨16252861,1125423097,1125423097,604719003596099935850836029949,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(393143,604719003596099935850836029949),(1048573,604719003596099935850836029949),(4194271,20282570392060316055143472046468),(6209773,604719003596099935850836029949),(8126431,10468383272722113071085193442145)]⟩ else none
private def state226 : State := ⟨393143,[73,1663,131071,253951,388111,393143],0,8334523024015805000690001902601067753145689051314499092480,4169183230904058150394848505327073207336751403032081739895⟩
private def pick226 (s : State) : Option Offer :=
  if s.den=2185848568580995935496063938312415230654963382841481039164329865 then some ⟨3104887,36177501,36177501,18811822680673187651262844685252,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(388111,18811822680673187651262844685252),(393143,18811822680673187651262844685252),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=23114683146450453362293866915395715481484483899762154543533623497337074134865 then some ⟨3405823,52382653,52382653,12992177655489822688567324279348,[(73,17781839485836183171706410193153),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(393143,12992177655489822688567324279348),(524287,40564901414425672137713545389419),(3104887,109595768386001438849405294568551),(3405823,12992177655489822688567324279348)]⟩ else none
private def state227 : State := ⟨786431,[73,1663,16381,131071,507901,524287,776221,786431],0,3446085619062192257330420577943480162603282090985886851299798568243224903680,1723830675023320654463147987027550964473227294312034693901472297729565507305⟩
private def pick227 (s : State) : Option Offer :=
  if s.den=685093666319575139621435412679770483215967992899281829341031407047489528905081228055 then some ⟨2147483647,15814070489,15814070489,43035392710261804305199541271,[(73,66585534052690884180811743784),(1663,48785203355784355343930320397),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(507901,43035392710261804305199541271),(524287,72335344698213435219542522910),(786431,43035392710261804305199541271),(397425151,214054373684438027141752683497)]⟩ else 
  if s.den=1471227445084562288324774319396503560419579234026619846554109732747884315727395752454790116585 then some ⟨2147483647,42641200525,42641200525,15960262034434756968577380711,[(73,59357066127326766936104781941),(1663,51497699253095625742626061151),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(507901,15960262034434756968577380711),(524287,79563812623577552464249484753),(786431,20440969167599758619698395323),(397425151,214054373684438027141752683497),(2147483647,15960262034434756968577380711)]⟩ else none
private def state228 : State := ⟨2147483647,[16381,131071,507901,1048573,3405823,38273023,397425151,2147483647],1,511168596880837113462789184744260801855930200444495658479457776727313636763365722823325367778564721564712960,255701163742831615180027081291470210451469419522557578719626894107729744133077652850412923456450062539601595⟩
private def state229 : State := ⟨397425151,[16381,131071,507901,1048573,3405823,38273023,397425151],1,238031426854821440513613254178436846405235212503231902830050222914346324635374230716063346610667520,119070133130020344774260849722535843110645777840727640576825726164763546687476895534382117442242885⟩
private def state230 : State := ⟨38273023,[16381,131071,507901,776221,1048573,3405823,38273023],1,598933977019203456236240564307406609245595035976061985201304579017551271227479409043701760,299603919959309129819669741340894258377336007707090587673515726146792221228789054506472635⟩
private def state231 : State := ⟨99356287,[73,16381,507901,1048573,3405823,67108351,99356287],1,104341747208396768747190051230809529829237293109251621146716852952450393020531677393866180515594240,52194728826282933474032378265555982157447564703673308277693679031593190719946900268617180965178565⟩
private def state232 : State := ⟨536866807,[507901,1048573,3405823,153064063,397425151,536866807],1,34297138759554643057831892387831390518794935639581487737665570155088533409176906649659297031492794684193197543915520,17156410578215353382134308573007750177282865174160057839168844020882379424107138987718601425964605279085708965240045⟩
private def state233 : State := ⟨153064063,[507901,776221,1048573,3405823,67108351,153064063],1,160744450040020258696793280177253689727139223474826768199158384119507926001822994661818346734878720,80408975642719891345115390744008897826208319992871991982101009692457198352520638169282001350719685⟩
private def pick233 (s : State) : Option Offer :=
  if s.den=80408975642719891345115390744008897826208319992871991982101009692457198352520638169282001350719685 then some ⟨805300211,4564860395,2147483646,294689317287831075197946910591,[(507901,218091714311902875915704746656),(776221,149087743096659788853575491407),(1048573,316913557049165736464488099147),(3405823,225685346072587988135817655342),(67108351,149087743096659788853575491407),(153064063,555784226563884381579592247286)]⟩ else 
  if s.den=31956549286563274868536077278861738563924413330623470337157283074277265616287465855043262948391974769797435 then some ⟨1307836031,40222460425,2147483646,282667278268523988772312407810,[(507901,153516150355281763059097085501),(1048573,316913557049165736464488099147),(3405823,99699231829058568920529158856),(67108351,16920017489006626996432658306),(153064063,54764676971968385481754385899),(397425151,214054373684438027141752683497)]⟩ else 
  if s.den=43168910007447800861839034875293411355545701671407449095160170225065548063683415415544753547730564437995795 then some ⟨1224512503,5976421411,2147483646,308241033040135016545868751327,[(507901,209982360163322475138862352529),(776221,113874957443471505380889415809),(1048573,316913557049165736464488099147),(3405823,212133630320284046787895814607),(153064063,113874957443471505380889415809),(536866807,113874957443471505380889415809)]⟩ else 
  if s.den=39131194154132459977148107934540416479842708870288312213098718601962789435796002381686061086222616850477505934829805 then some ⟨1560271871,47436221305,2147483646,160236020013474311232411780188,[(507901,34414206124293149928480575834),(1048573,316913557049165736464488099147),(3405823,99951311467790302636736627937),(67108351,14346942381140763735770947595),(397425151,214054373684438027141752683497),(1224512503,14346942381140763735770947595)]⟩ else none
private def state234 : State := ⟨3405823,[73,16381,131071,507901,776221,1048573,3405823],1,15648984961815493237122850922555965508385097450780528478787162964116743720785674240,7828070439048128751671111564427358099655101916226752918720732515610073999871634245⟩
private def pick234 (s : State) : Option Offer :=
  if s.den=525328898676365930160336791425750261354347558334917530459785388634673825119359585857079995 then some ⟨397425151,2774013007,2147483646,663133352749418878166056883337,[(73,519895174058502436700663857279),(16381,245335812097681677138130742321),(507901,245335812097681677138130742321),(776221,478489973806963039066856530473),(1048573,591472919009986496027021214105),(3405823,260187331680209531666882282967),(67108351,1267660295320767004035539524237)]⟩ else none
private def state235 : State := ⟨3884767,[16381,131071,507901,776221,1048573,3884767],1,17849623472070796973593251833540398158001751779796540296116607755945660806521159680,8928893167757009682019038881000502563616151310797552972012927240337798042428901605⟩
private def state236 : State := ⟨33554167,[73,1663,16381,776221,1048573,24379247,33554167],0,15764759248048809898474209727891083212299339339166014540554314640609221587735708005247643371438080,7885983929374700544152789837280106813964990895665587119529091274006706275882217734343135757825885⟩
private def pick236 (s : State) : Option Offer :=
  if s.den=1207060740982796714696336905279202018019466646248583853795589357097312751834131155869214995253414004670755 then some ⟨397425151,8937456133,2147483646,76147476833929309192028592066,[(1663,76147476833929309192028592066),(776221,76147476833929309192028592066),(1048573,316913557049165736464488099147),(24379247,76147476833929309192028592066),(33554167,633830307042730286126058675436),(153064063,555784226563884381579592247286)]⟩ else none
private def state237 : State := ⟨397425151,[73,507901,1048573,33548287,33554167,326959097,397425151],0,153613137620748456274171718808304389182385535283876123656400944543884715860558681090691517703530888404413176052569572638720,76841688487268159797450166516983174703979496424953564765027369591291206558518502122418880190065406081835818964070960498085⟩
private def state238 : State := ⟨397425151,[73,507901,1048573,33548287,33554167,54493183,397425151],1,469823713609426633156945272733485425698065558291563807948849138750329913928740655782857333743717657321201614192640,235019270582546781983099759163401331219053056122654892104217456874402875410799480286119337398541341340430173025805⟩
private def pick238 (s : State) : Option Offer :=
  if s.den=235019270582546781983099759163401331219053056122654892104217456874402875410799480286119337398541341340430173025805 then some ⟨2147477503,9906672111,2147483646,68697613710885129235983574471,[(73,69854650729546058878053302059),(507901,68697613710885129235983574471),(1048573,68697613710885129235983574471),(33548287,69091408975128841826153328189),(33554167,69460855465302346287883548341),(54493183,68697613710885129235983574471),(397425151,214054373684438027141752683497)]⟩ else 
  if s.den=541913261489875196876814026095751089844906182941978712247331088724279651812641676308303466550274608716722551298428106297102450271405 then some ⟨2147483647,16662301467,16662301467,63508448663429132060995376180,[(73,66474681927609523823597030429),(507901,45537408387688790198931299501),(1048573,52818926142066556699307139103),(33548287,72471377777065376880609599820),(54493183,40844581715782067894255631815),(397425151,214054373684438027141752683497),(1073733343,40844581715782067894255631815),(2147483647,40844581715782067894255631815)]⟩ else 
  if s.den=845532018424519820987479977015460378102600869878349409800313892560298815460938969746133022590182879306233604102291900771166921963649537148755 then some ⟨2147483647,20002223391,20002223391,34024454208830455058622298479,[(73,69473029852337450352103315124),(1048573,34024454208830455058622298479),(33548287,69473029852337450352103315124),(54493183,34024454208830455058622298479),(397425151,214054373684438027141752683497),(1073733343,34024454208830455058622298479),(1560271871,109045857121006932702814053403),(2147483647,34024454208830455058622298479)]⟩ else 
  if s.den=1163746537626863247570653983355480389329667787013501638856054084827887522148321170872289786513627740691289378806137797535920146044018481701715 then some ⟨2147483647,20229615233,20229615233,64116152965573646311381187709,[(73,59879805412322765170685465255),(507901,44929704085544275948545487971),(33548287,79066254292352135533521164993),(54493183,33642000898350794990958255112),(397425151,214054373684438027141752683497),(1073733343,33642000898350794990958255112),(2147477503,33642000898350794990958255112),(2147483647,33642000898350794990958255112)]⟩ else 
  if s.den=1691072554904200100963243064068336606701808638769249530811582337730943293580774098011612448601969625121254069570493320933584266996814277754355 then some ⟨2147483647,16224251637,16224251637,41947372924728566753229606289,[(73,83229771122624340119430286150),(33548287,55716288582050560584776344098),(33554167,69460855465302346287883548341),(54493183,41947372924728566753229606289),(397425151,214054373684438027141752683497),(1560271871,109045857121006932702814053403),(2147477503,41947372924728566753229606289),(2147483647,41947372924728566753229606289)]⟩ else 
  if s.den=1815760987632837819148200495303658245163209193851985704319501806611600777159915012785818287257808521965900912472280367645189315974693964803314126958765 then some ⟨2147483647,156441980905,156441980905,4350269217411357777301657947,[(73,69473029852337450352103315124),(33548287,69473029852337450352103315124),(54493183,4350269217411357777301657947),(397425151,214054373684438027141752683497),(1073733343,4350269217411357777301657947),(1560271871,109045857121006932702814053403),(2147477503,4350269217411357777301657947),(2147483647,4350269217411357777301657947)]⟩ else none
private def state239 : State := ⟨54493183,[73,507901,776221,1048573,33548287,33554167,54493183],1,1182169048046125256704802802046825223829984364682494498860628576296876937292435522004549258482054143672320,591354799743277400133892782149062657635004726016081685037134091381153870180700969995025144743648449517555⟩
private def pick239 (s : State) : Option Offer :=
  if s.den=634957366027444784622113344580483771698898098286046459435995067077953832226512066596101042034656527717251067336365 then some ⟨1073733343,7114209785,2147483646,218091714311902875915704746656,[(73,95662730564512995581665886293),(507901,218091714311902875915704746656),(776221,95662730564512995581665886293),(1048573,316913557049165736464488099147),(33548287,95662730564512995581665886293),(54493183,95662730564512995581665886293),(1073733343,95662730564512995581665886293)]⟩ else none
private def state240 : State := ⟨33554167,[73,1663,507901,776221,1048573,33548287,33554167],1,21693888322732715649443475390368550015906289577105542206170749286679173257566221896752248106516480,10851904168330145077667655826767591418453290313690827805693311975943006856118149126928870070659085⟩
private def pick240 (s : State) : Option Offer :=
  if s.den=10851904168330145077667655826767591418453290313690827805693311975943006856118149126928870070659085 then some ⟨201325001,1606116177,1606116177,1090127931801016990768180840516,[(73,1172427239471033242580279020977),(1663,1564885272323839186563551419604),(507901,423733191650604317975653647167),(776221,1712434992707122150993084395549),(1048573,555684046534244466363842535692),(33548287,423733191650604317975653647167),(33554167,633830307042730286126058675436)]⟩ else 
  if s.den=1078204905045106205088384902941543095270582208501385916730044938662330484839442530563944243326114328417395 then some ⟨326959103,2695415871,2147483646,547476222165147904657798920719,[(73,640248192722086005617977275598),(1663,637150588082771132675414037691),(507901,252489695992398839342869334490),(1048573,543058794103816300915844359534),(33548287,252489695992398839342869334490),(33554167,633830307042730286126058675436),(99356287,252489695992398839342869334490)]⟩ else none
private def state241 : State := ⟨54493183,[507901,776221,1048573,4194271,33548287,38273023,54493183],1,1348422179561314262265989684441151719674597907154719626329605614291977144122300387604086677966977509621760,674519377928078203541893366946795744448242791541276906123313653815784007988187648369929947906380337568795⟩
private def state242 : State := ⟨54493183,[16381,507901,776221,1048573,33554167,38273023,54493183],1,1348658517177583102209837907615595493738767340649927183609512656970638923394239364826385235487004934799360,674637600773322644780780655975819705015211700195667000860729161328416077994235067225396851122442889924595⟩
private def pick242 (s : State) : Option Offer :=
  if s.den=268117950357615468873721114099069198614445967247229687362792416911049120387686648721548494592261385017158546488845 then some ⟨397425151,10366185753,2147483646,218091714311902875915704746656,[(16381,65652376877861733887333054321),(507901,218091714311902875915704746656),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(38273023,65652376877861733887333054321),(54493183,65652376877861733887333054321),(397425151,214054373684438027141752683497)]⟩ else none
private def state243 : State := ⟨33554167,[73,1663,16381,507901,776221,1048573,33554167],1,646646658176200098480240642692960964681902384321535042448984260737214765104145460321320960,323471185528195376344182814066410944274242387210137668301612895345237950781753748766035955⟩
private def pick243 (s : State) : Option Offer :=
  if s.den=32138895945569626404125638454849962839252633331215567481285853392822425921163799825724164197299085 then some ⟨99356287,895900999,895900999,2467041366224992377900156582838,[(73,2457367091286434983964875974563),(1663,1695954762904779064012603850278),(16381,1988906743010977866131505335791),(507901,1209171482788843455250004596572),(1048573,759642789327749066308105785318),(33554167,1549661047462325109087130345396),(99356287,759642789327749066308105785318)]⟩ else none
private def state244 : State := ⟨4194271,[73,1663,16381,507901,776221,1048573,4194271],1,19271723804214132160280077357094980411432117295280128610221664883397340238152990720,9640268689376058012233855010211129493223371845593355612184111003120356132868795365⟩
private def state245 : State := ⟨776221,[73,1663,16381,131071,507901,524287,776221],1,4381924462715393393618800580270741987359723524711465010706327525130240,2191966841367291796054768933355311482473640146830471705593335331045655⟩
private def pick245 (s : State) : Option Offer :=
  if s.den=2298437246753025260464537224755179027111832269682468207749120408080535600315 then some ⟨12189623,247727481,247727481,16125121491027551802699685074974,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(507901,11790620195236122099550992196323),(776221,11184241370031693946990790749173),(1048573,2747231478294799788186395093016)]⟩ else 
  if s.den=28017083527077352034539513639231899638000014206663617161947456356107882605918531245 then some ⟨33548287,149440505,149440505,4554084810151551126829698647389,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(16381,4554084810151551126829698647389),(131071,10141282475904666512092000695347),(776221,6849740074240264243842097870522),(1048573,4554084810151551126829698647389),(12189623,13957871415662727187137034285999)]⟩ else 
  if s.den=485124102935741137274047786076894571491880857495695783705610088423830563840825429463701985 then some ⟨38273023,268293147,268293147,2536645983886710781050062433625,[(73,2536645983886710781050062433625),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(507901,2536645983886710781050062433625),(776221,6849740074240264243842097870522),(6291437,2536645983886710781050062433625),(33548287,2536645983886710781050062433625)]⟩ else 
  if s.den=939925159069363277254765516409366228610820582609228341007138744754681448625662784825727315 then some ⟨33548287,341085497,341085497,1995290740379609065954361627002,[(73,17781839485836183171706410193153),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(776221,6849740074240264243842097870522),(1048573,1995290740379609065954361627002),(12189623,13957871415662727187137034285999),(33548287,1995290740379609065954361627002)]⟩ else none
private def state246 : State := ⟨33548287,[73,131071,388111,507901,786431,1048573,3405823,33548287],0,531902173499765065456192781259497330468409413474229796462296780244293031351368253408542720,266072696505699711616124977144999844900839146770398539723753933613106963986129693556891465⟩
private def pick246 (s : State) : Option Offer :=
  if s.den=82344645950536917282778815507264025511239784086794870735408660915019106808434167160389577570841650975350011040773815 then some ⟨4898049901,216780303069,216780303069,3139421452073793100721228769,[(73,23153465064911029018394136077),(388111,53513524320118514632382472736),(507901,3139421452073793100721228769),(786431,23153465064911029018394136077),(3405823,3139421452073793100721228769),(33548287,3139421452073793100721228769),(67108351,3139421452073793100721228769),(2147477503,3139421452073793100721228769),(2147483647,3139421452073793100721228769)]⟩ else none
private def state247 : State := ⟨33548287,[73,1663,388111,507901,786431,1048573,4194271,33548287],0,655037486684340300796834072764427752948595255500984418709689767019314979632584075677532160,327668523832758670999601601144550273009515617506789476025527202937257678671225185784627305⟩
private def pick247 (s : State) : Option Offer :=
  if s.den=10994644369327864517418689058271631000456879618930937712403036030399634672166627978423410624729935 then some ⟨54493183,960838609,960838609,708302859051615115652319935932,[(73,1979201983952427151616011963076),(1663,1368656255897436214571915220290),(388111,3424865590419485882852904942593),(507901,708302859051615115652319935932),(786431,1151645078435470869210402446491),(1048573,708302859051615115652319935932),(33548287,708302859051615115652319935932),(33554167,708302859051615115652319935932)]⟩ else none
private def state248 : State := ⟨1048573,[73,1663,16381,131071,388111,507901,786431,1048573],0,4655209182324797782126747795213877947316069262753999911384674724366316994560,2328669673200323630270743092755079027069076157020556201247258849795591323465⟩
private def pick248 (s : State) : Option Offer :=
  if s.den=532238796830996758425659474837377761986806469612246420023446264619683274431435220723439945 then some ⟨153064063,2568626877,2147483646,264952741846544544634829504225,[(73,1880301359012569208339659075488),(16381,264952741846544544634829504225),(388111,3424865590419485882852904942593),(507901,264952741846544544634829504225),(786431,1349446328315186755763108221667),(1048573,581664454135555062278671833153),(3405823,264952741846544544634829504225),(67108351,1267660295320767004035539524237)]⟩ else none
private def state249 : State := ⟨786431,[73,1663,16381,131071,388111,507901,524287,786431],0,4439561902474024515319612917365753821204864189607981803272515553853440,2220798812481652331569421578426183992024471502718986852844064123142205⟩
private def pick249 (s : State) : Option Offer :=
  if s.den=98499398217959689535294429009671425007144965208371115960849386194864111716908230812442555 then some ⟨6209773,91068561,91068561,7473102971747592749672954806693,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(507901,7473102971747592749672954806693),(524287,40564901414425672137713545389419),(786431,7473102971747592749672954806693),(3104887,7473102971747592749672954806693),(3405823,7473102971747592749672954806693),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=611658903570134195164653892314674353880893612036882329873551575459439899608640375176873842090015 then some ⟨16777183,143785013,143785013,4733210503947841399344931831411,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(507901,4733210503947841399344931831411),(524287,4733210503947841399344931831411),(786431,4733210503947841399344931831411),(3405823,4733210503947841399344931831411),(4194271,20282570392060316055143472046468),(6209773,4733210503947841399344931831411)]⟩ else none
private def state250 : State := ⟨1048573,[73,1663,16381,131071,388111,507901,1048573],1,5919404579575599393369989770525459222559699074750264372996870326190080,2961060376816686562801750048961802150562574665826444025282903204217015⟩
private def state251 : State := ⟨388111,[73,1663,16381,131071,253951,388111],1,21199669902162579107629779171502217388910142470225920,10604750004207268475834107450284179566561661794899265⟩
private def pick251 (s : State) : Option Offer :=
  if s.den=5559932565455816167389636692787141652413913977462350949055 then some ⟨1048573,8822663,8822663,123875837220399473190760257639380,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,77138244296747697030561998669057),(131071,162260592151167408613834878265715),(253951,99449784813352771150089583656521),(388111,219191536772002877698810589137101),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=2823895309927574487233363865903282032402679323067105509375983555 then some ⟨3104887,31190293,31190293,101848547598942523408194709662236,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,21819760841678432675407993597994),(131071,162260592151167408613834878265715),(388111,21819760841678432675407993597994),(507901,27915743976387328783728864392331),(524287,114497705036980866762179390659324)]⟩ else 
  if s.den=4235845657972927674287978871164427101996562002717951909629771715 then some ⟨786431,11247601,11247601,60507545906178297658918485360882,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,60507545906178297658918485360882),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(507901,60507545906178297658918485360882),(786431,60507545906178297658918485360882)]⟩ else 
  if s.den=4315736415890679081267351183311927880578380721499803516026421155 then some ⟨1048573,12324787,12324787,123875837220399473190760257639380,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,55219188278213402546165642851559),(131071,162260592151167408613834878265715),(253951,99449784813352771150089583656521),(524287,108173126317961695085187050160780),(776221,55219188278213402546165642851559)]⟩ else 
  if s.den=4372503327383982964336399373945284596849526783209694119216272705 then some ⟨1048573,12261599,12261599,55503750680631206984239919676344,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,55503750680631206984239919676344),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(388111,219191536772002877698810589137101),(524287,55503750680631206984239919676344),(786431,55503750680631206984239919676344)]⟩ else 
  if s.den=5829995169957701526088253515865891483896615021089629721703448515 then some ⟨1048573,11172853,11172853,100245449124398373387027577450780,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,60912350125959495477721689783580),(131071,162260592151167408613834878265715),(253951,123080172909353870953822263845121),(388111,219191536772002877698810589137101),(1048573,60912350125959495477721689783580)]⟩ else 
  if s.den=3394028905285322640560164258443182755051136529189811978912174415347805 then some ⟨1048573,40528301,40528301,16792333185688611198548619515621,[(73,88088797919035021608846647741812),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(776221,16792333185688611198548619515621),(786431,16792333185688611198548619515621)]⟩ else 
  if s.den=4525364680819737036281750232338938153521714408285213472210372509761815 then some ⟨1048573,104720341,104720341,100689374491435294744380437266522,[(73,90240470165395055772781127143748),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(253951,122636247542316949596469404029378),(776221,9308418044413840035585258995021),(1048573,46372994232768516094375987275857)]⟩ else 
  if s.den=4584888931505005168863111300735928905572298847650538591668964719099965 then some ⟨3104887,17326939,17326939,39277839775500850261361756676326,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,39277839775500850261361756676326),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(388111,39277839775500850261361756676326),(786431,39277839775500850261361756676326),(1048573,39277839775500850261361756676326)]⟩ else 
  if s.den=8767875837155096966942537433512843639740657795359856023689869452133285 then some ⟨3145721,35669241,35669241,27915743976387328783728864392331,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(507901,27915743976387328783728864392331),(524287,40564901414425672137713545389419),(3104887,109595768386001438849405294568551)]⟩ else 
  if s.den=14235562039873780983735879057208076091835658252185137816271276859792133028955 then some ⟨3405823,40272405,40272405,16899033813398453033205968574848,[(73,88035447605180100691517973212198),(1663,87152641932742370553017531593893),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(786431,16899033813398453033205968574848),(1048573,16899033813398453033205968574848),(3104887,109595768386001438849405294568551)]⟩ else 
  if s.den=27581291146331368785947445797887456007248621780677201650697719822834169423485 then some ⟨3145721,37403817,37403817,18195061050637610779850334923400,[(73,87594044768961235622267752403046),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(131071,162260592151167408613834878265715),(507901,18195061050637610779850334923400),(3104887,109595768386001438849405294568551),(3145721,18195061050637610779850334923400)]⟩ else 
  if s.den=50838504793674626435077860724307631177703189155091949783914165067649659604707843109364745 then some ⟨4194271,491582269,491582269,1384437105972748026285604729295,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(253951,83747073910914993044516376177921),(776221,6849740074240264243842097870522),(786431,1481821776858381418670200088670),(1048573,1384437105972748026285604729295),(3405823,1384437105972748026285604729295),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=57987671629385613260676821952399283065300952229302312094964089234043626222972266483736105 then some ⟨4194271,137294937,137294937,4956954340143489245541146319646,[(16381,20286125313283573620623992977273),(253951,83747073910914993044516376177921),(776221,6849740074240264243842097870522),(786431,4956954340143489245541146319646),(1048573,4956954340143489245541146319646),(3884767,4956954340143489245541146319646),(4194271,20282570392060316055143472046468)]⟩ else none
private def state252 : State := ⟨507901,[73,127,191,1663,131071,393143,507901],0,10906957045759150429413296538975572808772214619853899694080,5455996692078817757403665319210550097986254897056247691445⟩
private def state253 : State := ⟨524287,[73,127,191,1663,16381,131071,507901,524287],1,14545272713323803645321404919893029314362083253499891548160,7275999159847503645177188654542855091462698359662842613005⟩
private def pick253 (s : State) : Option Offer :=
  if s.den=7275999159847503645177188654542855091462698359662842613005 then some ⟨892351,51347185,51347185,116297429693864563603818905886001,[(73,71895647013264037357337092106019),(127,129611376928662803675272400016066),(191,150406079549464889344248628354399),(1663,385248122902958057714655305329606),(16381,22627498915319962749728891199965),(131071,162260592151167408613834878265715),(507901,26745057175369134219176415280985),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=5722071295278032139180341650780792072434101333688008978988135155 then some ⟨1048573,11369777,11369777,59857351102126007126327034810229,[(73,87594044768961235622267752403046),(127,131414176992689583178334476190917),(191,162065399283951580792786940230196),(1663,373588803168471366266116993453809),(16381,59857351102126007126327034810229),(131071,162260592151167408613834878265715),(507901,59857351102126007126327034810229),(524287,59857351102126007126327034810229),(786431,59857351102126007126327034810229)]⟩ else 
  if s.den=6000009464303571994276748385784167485768442937769236639124525843883815 then some ⟨1270531,15087945,15087945,45106522713456135141448965704975,[(73,84972645226564916059932145306257),(127,126660162340750966748231048735078),(191,45106522713456135141448965704975),(1663,276134769638584409029760515489680),(16381,45106522713456135141448965704975),(131071,162260592151167408613834878265715),(507901,45106522713456135141448965704975),(786431,45106522713456135141448965704975),(1048573,45106522713456135141448965704975)]⟩ else none
private def state254 : State := ⟨253951,[73,127,191,1663,16381,131071,253951],1,54622557154024042306421288626742325382647644160,27324012986509705923908643275465471389787101615⟩
private def pick254 (s : State) : Option Offer :=
  if s.den=27324012986509705923908643275465471389787101615 then some ⟨524287,4435733,4435733,865385010543693560681496401286239,[(73,341925129417929565467551572346533),(127,178199398991577954836216636564823),(191,420740566600310953305070397579547),(1663,303410970170138808779293752892949),(16381,153427795099902750442091355558042),(131071,162260592151167408613834878265715),(253951,153427795099902750442091355558042)]⟩ else 
  if s.den=14325624796658214189728290856963965598537310144423505 then some ⟨892351,6188169,6188169,111662811016876122170424920647950,[(73,109978369020283209286422076524339),(127,156474685951768184258381997047972),(191,199656162722569482412858221515778),(1663,335998039729853464646045712168226),(16381,109978369020283209286422076524339),(131071,162260592151167408613834878265715),(253951,111662811016876122170424920647950),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=11178098795710047975460518887907841824985882120661783445935 then some ⟨892351,6862509,6862509,99171415854154351845185079518809,[(73,99171415854154351845185079518809),(191,217500844605247541178219683274830),(1663,318153357847175405880684250409175),(16381,99171415854154351845185079518809),(131071,162260592151167408613834878265715),(253951,99171415854154351845185079518809),(524287,649039583206376793321535588270083),(780287,99171415854154351845185079518809)]⟩ else 
  if s.den=11266115434460716043442209506933028429623295354189121460655 then some ⟨892351,15071629,15071629,45155353402202039801188658164525,[(73,84997060570937868389801991536032),(127,126660162340750966748231048735078),(191,152337393108020288915166038179425),(1663,383316809344402658143737895504580),(16381,45155353402202039801188658164525),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(524287,649039583206376793321535588270083),(786431,45155353402202039801188658164525)]⟩ else none
private def state255 : State := ⟨131071,[31,73,127,191,1663,16381,131071],1,215090084559381466995421530945778436014080,107595610911198246606269096303875438134865⟩
private def pick255 (s : State) : Option Offer :=
  if s.den=107595610911198246606269096303875438134865 then some ⟨524287,3087519,3087519,865385010543693560681496401286239,[(31,348931868405722114513932102069454),(73,486138931667812776759799704809487),(127,348931868405722114513932102069454),(191,405034164488302135775319569582035),(1663,267827101226211473529451966842002),(16381,220424468267847720751434797604011),(131071,220424468267847720751434797604011)]⟩ else 
  if s.den=56410980057799395118461005693869941833413966255 then some ⟨574801,3982599,3982599,865385010543693560681496401286239,[(31,174733345619395185223268909297343),(73,342182841020028987839908208809582),(127,186927788481054466646572967230983),(191,420482854998211530932713761116497),(1663,290318385935924041063759256893709),(16381,170884574078855774062804016890362),(131071,170884574078855774062804016890362),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13696416725093519736576976799454540267327410764815235 then some ⟨582167,11544937,11544937,865385010543693560681496401286239,[(31,186115921099656342619979159562161),(127,58949194252153729979362313961830),(191,158014710068585713405237968064842),(16381,58949194252153729979362313961830),(131071,162260592151167408613834878265715),(242797,78129989214276053830488678365681),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=32425087748203150113486504533842136435788181217340255 then some ⟨574801,7734989,7734989,865385010543693560681496401286239,[(191,211907748292865416982704532692290),(1663,323746454159557530076199400991714),(16381,87985223229390103454154778353730),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(574801,592001334239628502893831954474197)]⟩ else none
private def state256 : State := ⟨253951,[191,1663,16381,149503,195071,253951],0,12153737456998965509347962404604674366940631416176640,6079676737742760668071571131149619274376054249227345⟩
private def state257 : State := ⟨393143,[1663,149503,253951,388111,393143],0,9506565324268027578912033420154342905931801574155600527360,4755479095832406906626797965163258277700378764238506735735⟩
private def state258 : State := ⟨388111,[1663,16381,149503,253951,388111],1,24180873482154191794640216867494716709225631255101440,12096054351298145729739046517840221694651510428110145⟩
private def pick258 (s : State) : Option Offer :=
  if s.den=3377462669203905449707029301446821241278059984779629827436045179635895 then some ⟨1048573,14107461,14107461,54086597546400927143401698345461,[(1663,199823929096082216547649646653154),(16381,48241475474706393087086982899584),(149503,48241475474706393087086982899584),(388111,219191536772002877698810589137101),(507901,48241475474706393087086982899584),(1048573,54086597546400927143401698345461)]⟩ else none
private def state259 : State := ⟨253951,[127,191,1663,16381,149503,253951],1,62303854253808673255761782339877964889582469120,31166481628446876614522769305276639143573643695⟩
private def pick259 (s : State) : Option Offer :=
  if s.den=16340181153533527599598299150755573306666794931920465 then some ⟨524287,9936713,9936713,865385010543693560681496401286239,[(127,135730464229717416440525037889402),(191,168539830139493330686072782777924),(1663,367114372312929616372831150906080),(16381,68489925576181673650708158207200),(149503,68489925576181673650708158207200),(253951,99449784813352771150089583656521),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=8299194348060832201363575736967906438029371812717336093965 then some ⟨786431,6576697,6576697,108173126317961695085187050160780,[(127,153226119402426425413658346517329),(191,194783312898556844145772745719815),(1663,340870889553866102913131187964190),(16381,103481235921599691596974775463054),(149503,103481235921599691596974775463054),(507901,103481235921599691596974775463054),(524287,649039583206376793321535588270083)]⟩ else none
private def state260 : State := ⟨388111,[16381,242797,253951,388111],1,39270305274240645463365899072894251843205297634017280,19644326256544255892814534005284524770715656390934355⟩
private def state261 : State := ⟨242797,[31,127,191,16381,242797],1,398433245474614726437029700245461370142720,199310995890824062388036390775167998663555⟩
private def pick261 (s : State) : Option Offer :=
  if s.den=199310995890824062388036390775167998663555 then some ⟨393143,11660317,524286,895999763284339434036272095485904,[(31,206723110820102734043302045353455),(127,88980638834641167558762533911102),(191,184041378338615559855048705705933),(16381,58365886093995294203986839711437),(242797,1401515539469095304137525360515694)]⟩ else none
private def state262 : State := ⟨16381,[31,73,127,191,1663,16381],1,1641007114863445030177471396986224640,820895628409016842827697174080272815⟩
private def pick262 (s : State) : Option Offer :=
  if s.den=820895628409016842827697174080272815 then some ⟨388111,1748875,524286,1103666054663849990636200833681177,[(31,394667556159752335262554636316132),(73,394667556159752335262554636316132),(127,394667556159752335262554636316132),(191,389144297815382418369951663134036),(1663,389144297815382418369951663134036),(16381,627425341935538848324656095528974)]⟩ else 
  if s.den=122726359134033245053269210616523026660945 then some ⟨393143,5181349,524286,865385010543693560681496401286239,[(31,171438710007816225780503033794533),(127,167159974811580709989977714214122),(191,255773859280196236041141320202897),(1663,319970106440134676048652136419000),(16381,131348946739908260749613510856640),(149503,131348946739908260749613510856640)]⟩ else 
  if s.den=208467265730098236252936525054859361642065 then some ⟨507901,2162553,524286,865385010543693560681496401286239,[(73,381332848009120259386310984963040),(127,314704302665357532012741058768750),(191,381332848009120259386310984963040),(1663,314704302665357532012741058768750),(16381,314704302665357532012741058768750),(253951,314704302665357532012741058768750)]⟩ else 
  if s.den=318598623237451935886700377929468762502465 then some ⟨388111,3553949,524286,1202490524884835660866235385158984,[(31,191495357373411077909882560178421),(73,191495357373411077909882560178421),(1663,199823929096082216547649646653154),(16381,528600871714553178094621544051166),(388111,876767841387592340994497970760270)]⟩ else 
  if s.den=8588604449764577638852218074264249098239328895 then some ⟨8126401,84143587,84143587,8088135508673726102581640771549,[(31,22988577809172591162791717751773),(73,17781839485836183171706410193153),(127,18296326978858900972060430581184),(191,15280480309706101602799960250912),(16381,26084802554546249645119807852136),(79823,8088135508673726102581640771549),(131071,11247708886853652345856528399621)]⟩ else 
  if s.den=105880732731582624291102714011888124637366455565 then some ⟨507901,4905253,524286,865385010543693560681496401286239,[(73,340089408142306617492503936341275),(127,170856513889086162936026092543790),(191,422576287875933901280118033584805),(1663,314425297823876496629579568924499),(16381,138742024894919166641710267515975),(507901,138742024894919166641710267515975)]⟩ else 
  if s.den=12383981388506229796763917917586666110651013488583321787485 then some ⟨524287,4343461,4343461,865385010543693560681496401286239,[(127,179829100456545434294279302899349),(1663,222965831522789941483712261325410),(16381,156687198029837709358216688227093),(223087,254222848310774933107741839816939),(507901,156687198029837709358216688227093),(524287,649039583206376793321535588270083)]⟩ else none
private def state263 : State := ⟨4194271,[191,1663,18541,63487,262111,4194271],1,16992026903747321688274632323562018922125605337063342735360,8499900460006496850743632638022186625888781351561464795455⟩
private def state264 : State := ⟨262111,[191,1663,18541,63487,131071,262111],1,4051245818999655169782654134868224788980210472058880,2026550134697185005628780934284452918251772799507105⟩
private def state265 : State := ⟨786431,[191,1663,8191,18541,63487,131071,524287,786431],0,6372836638014987567877118888049639386489990905392361635840,3187878924486951055981385176675101153137012586551211390335⟩
private def state266 : State := ⟨54493183,[191,18541,63487,131071,1048573,2096893,54493183],1,1017972980482111894733298516251594290795101857653140392090120501811869688791040,509219225869866051483413407492461948819428242981589231327744583426553623225865⟩
private def pick266 (s : State) : Option Offer :=
  if s.den=509219225869866051483413407492461948819428242981589231327744583426553623225865 then some ⟨679935551,7037398523,2147483646,105650598020524586450775456189,[(191,106190930078094317522431633276),(18541,280044057106302832863506574356),(63487,96706862858145532214695810381),(131071,96706862858145532214695810381),(1048573,316913557049165736464488099147),(2096893,105650598020524586450775456189),(54493183,96706862858145532214695810381)]⟩ else 
  if s.den=166493858265450443703972358191428393092860474381557002699843480043787138472007047443905 then some ⟨2147483647,13712029003,13712029003,49632678992509342705534037797,[(191,107925526201833953068774641808),(18541,280044057106302832863506574356),(63487,49632678992509342705534037797),(131071,49632678992509342705534037797),(1048573,104456333954354681976088624745),(2096893,53101871239988613798220054860),(326959097,130093630278710403086783134574)]⟩ else 
  if s.den=309376897886225988069566371557782198296161523513261851116358206016998209076112017611255 then some ⟨2147477503,9905973681,2147483646,117973378951854652880908992015,[(191,106190930078094317522431633276),(63487,68702457300812702101378540385),(131071,68702457300812702101378540385),(1048573,106190930078094317522431633276),(2096893,93327817089194520020641920364),(54493183,68702457300812702101378540385),(607551487,93348019163472834961645612036)]⟩ else 
  if s.den=357541815012725430015648630949950241602358458652301501410024135015262334789380929643239641969215 then some ⟨2147483647,16668446169,16668446169,40829524656448913113249003460,[(191,53101871239988613798220054860),(18541,280044057106302832863506574356),(63487,40829524656448913113249003460),(131071,40829524656448913113249003460),(2096893,53101871239988613798220054860),(326959097,130093630278710403086783134574),(2147477503,40829524656448913113249003460)]⟩ else 
  if s.den=357542837950990612943174748156118969738405621187056101696248722853603723817559701654539137321535 then some ⟨2147483647,111122905909,111122905909,6124432476587682851780607271,[(191,129679649459794782995651357071),(18541,281500957171333193820426879017),(63487,7581332541618043808700911932),(131071,9903595873011468038156846017),(1048573,82702210696393852049211909482),(2096893,53101871239988613798220054860),(326959097,130093630278710403086783134574),(2147483647,6124432476587682851780607271)]⟩ else 
  if s.den=440313986395128143082458259411752499715200352214063311751872854421945556526765663352462302941705 then some ⟨2147483647,14626771637,14626771637,46528704401203261017778424681,[(191,109477513497486993912652448366),(18541,280044057106302832863506574356),(63487,46528704401203261017778424681),(1048573,102904346658701641132210818187),(2096893,53101871239988613798220054860),(54493183,46528704401203261017778424681),(402650111,46528704401203261017778424681),(2147483647,46528704401203261017778424681)]⟩ else 
  if s.den=767815200858526957859648389062956219304763866587943133191574271820595959375234735662514675231024089927105 then some ⟨2147483647,141667463785,141667463785,4803959326008180551735633762,[(191,53101871239988613798220054860),(18541,282161193746622944970449365771),(63487,6921095966328292658678425177),(131071,9903595873011468038156846017),(2096893,53101871239988613798220054860),(326959097,130093630278710403086783134574),(2147477503,4803959326008180551735633762),(2147483647,4803959326008180551735633762)]⟩ else none
private def state267 : State := ⟨536866807,[191,1663,63487,1048573,2096893,151887871,536866807],1,102225746928304828941323938946882398950846135978098965781966296058626651746261368918592580485120,51136244726295010141021505813672441474103548198752882591495660987978725595353211697941694408785⟩
private def pick267 (s : State) : Option Offer :=
  if s.den=109814249318708525175542847610176997080201943741498121159347913243140176799921361310258892302337120638895 then some ⟨20816396287,397402785401,397402785401,17111360072070180445672117196,[(191,13548782195481474761450440669),(1663,6258247016400861267632325360),(63487,2259160140433031429320572904),(1048573,9298102992814148025835737376),(2096893,13002153418297827329938907357),(151887871,2757034828920673412624429045),(536866807,1712531363249383997809039592),(2147483647,1712531363249383997809039592)]⟩ else none
private def state268 : State := ⟨151887871,[191,1663,63487,1048573,2096893,67108351,151887871],1,190411747206217354642874362512056060934290681606263439892090136551385854620130229616640,95249406481364026927113610534078784040197791924120357456734442865227698078479289739255⟩
private def state269 : State := ⟨163479551,[191,18541,63487,1048573,2096893,67108351,163479551],0,204943467302048084205447428849069130683604166017722518013405467074022766560558700298240,102518588891076635010549609824342523133512754122062992817816563152976037136193429489655⟩
private def pick269 (s : State) : Option Offer :=
  if s.den=220156993157102937908942959580006110955937837143062118980139519616758799132840101657881668171785 then some ⟨2147483647,15680565775,15680565775,43401797078452478665537769148,[(191,111040967158862385088772776132),(18541,280044057106302832863506574356),(63487,43401797078452478665537769148),(1048573,101340892997326249956090490420),(2096893,53101871239988613798220054860),(67108351,43401797078452478665537769148),(163479551,43401797078452478665537769148),(2147483647,43401797078452478665537769148)]⟩ else none
private def state270 : State := ⟨536866807,[191,1663,18541,1048573,2096893,195032063,536866807],0,131263267796450205119690811820844133181712865436901374803132805091567948858237733843940870717440,65661643931016625905628404036336975629483779391592819936334383263783512068403671884539757057105⟩
private def state271 : State := ⟨243942143,[18541,63487,1048573,2096893,67108351,243942143],0,305814080114774875650316085235720343441940591479570319848128470399518346977083685601280,152976957169555890948723607812967192815547776726938343799168992068199473624995508167415⟩
private def pick271 (s : State) : Option Offer :=
  if s.den=149270106893265756415667869069623433003508520679071684934021838377897334922014056885937363313965 then some ⟨975768571,47887502881,2147483646,14211739867352740675197146012,[(18541,280044057106302832863506574356),(63487,14211739867352740675197146012),(1048573,316913557049165736464488099147),(2096893,14211739867352740675197146012),(67108351,14211739867352740675197146012),(975768571,14211739867352740675197146012)]⟩ else none
private def state272 : State := ⟨67108351,[191,1663,18541,63487,1048573,2096893,67108351],1,1253633648947411381488538877627148933486214630792005828431713998543516724101120,627103440546375338470006012093479037837048831398264562262081103666452063696905⟩
private def pick272 (s : State) : Option Offer :=
  if s.den=627103440546375338470006012093479037837048831398264562262081103666452063696905 then some ⟨607551487,8758904225,2147483646,712236302011587785253015428307,[(191,139604876428200170002616314471),(1663,328512720721504504467924402606),(18541,352417843603182244445780154798),(63487,77699757453607380542712717568),(1048573,316913557049165736464488099147),(2096893,105650598020524586450775456189),(67108351,408578010965414986018923955552)]⟩ else 
  if s.den=122305277724157429434128536160994165596614691419342712197765624321385009873414788865015 then some ⟨2147477503,17972140553,2147483646,37867761596615915745044708525,[(191,113807984899780666549019306444),(1663,86219216592354763622080349667),(18541,280044057106302832863506574356),(1048573,98573875256407968495843960109),(2096893,53101871239988613798220054860),(67108351,37867761596615915745044708525),(195032063,54523465549268097941645033735)]⟩ else 
  if s.den=336671021784846863387936392983429476565008592415867640882896179300444112455518003132335 then some ⟨679935551,5501379785,2147483646,254445198817924491324545295578,[(191,123708007888765841118302145153),(1663,254445198817924491324545295578),(18541,410781248035461483069749724781),(63487,123708007888765841118302145153),(1048573,316913557049165736464488099147),(2096893,123708007888765841118302145153),(536866807,123708007888765841118302145153)]⟩ else 
  if s.den=110077655288866989445683224070917595521454730563584686829797862826200374510087293704499441895505 then some ⟨2147477503,17092325909,2147483646,39816976195353503127890142015,[(191,112833377600411872857596589699),(18541,280044057106302832863506574356),(63487,39816976195353503127890142015),(1048573,99548482555776762187266676854),(2096893,53101871239988613798220054860),(326959103,39816976195353503127890142015),(536866807,39816976195353503127890142015)]⟩ else 
  if s.den=220155310914405000676213311529771584026338937692177966075463366535296928320618699864516886923345 then some ⟨653918207,6269963751,2147483646,108543647279194122876317282056,[(191,108543647279194122876317282056),(18541,280044057106302832863506574356),(63487,108543647279194122876317282056),(1048573,316913557049165736464488099147),(2096893,108543647279194122876317282056),(536866807,108543647279194122876317282056),(653918207,260187255484328270850319723765)]⟩ else none
private def state273 : State := ⟨2147477503,[63487,131071,2096893,81314047,303775741,2147477503],1,150509689374370066110714736091621222661082604527200376492607670617402821383008323209475857740275887636480,75289254872124236652808164467906398298083859595007215821388006071695335575461510740072061682317073842405⟩
private def pick273 (s : State) : Option Offer :=
  if s.den=1355020620985295203662521672589178819076957523287168276995581045701548974098529584638872307597816261629207400411801913365524193421435 then some ⟨4254997829,919079531545,919079531545,740485138100973033923131634,[(63487,740485138100973033923131634),(131071,9903595873011468038156846017),(303775741,17502753728491914101274184363),(2147477503,740485138100973033923131634),(2147483647,740485138100973033923131634),(2602049503,32693686895782335002636279826),(3220827647,13206324748977820273455959149)]⟩ else none
private def state274 : State := ⟨81314047,[18541,63487,131071,1048573,2096893,81314047],1,1519006556813151342922343879719175855795816053216795428821976686297399301242880,759850568202006184774097294651923765437129680292897680263567930336207418219785⟩
private def pick274 (s : State) : Option Offer :=
  if s.den=115412085082343017334170254031540386786549011490598885076072051802642858967809753727735 then some ⟨402650111,6986173653,2147483646,105650598020524586450775456189,[(63487,97415948650178353493434013680),(131071,97415948650178353493434013680),(1048573,316913557049165736464488099147),(2096893,105650598020524586450775456189),(81314047,261549495241646224041263153058),(151887871,97415948650178353493434013680)]⟩ else 
  if s.den=123573048871658704604017078825701460754419711299733631185387789886534261277537089420005 then some ⟨607551487,6442560485,2147483646,105650598020524586450775456189,[(18541,280044057106302832863506574356),(63487,105635753894187448505848092921),(131071,105635753894187448505848092921),(1048573,316913557049165736464488099147),(2096893,105650598020524586450775456189),(162628093,105635753894187448505848092921)]⟩ else none
private def state275 : State := ⟨4194271,[191,1663,18541,63487,1048447,1048573,4194271],1,37365791050579195392343952460971707841640261465052770563024227695329280,18691443136844668770918934517517634079509033068901789282229403180400285⟩
private def state276 : State := ⟨1048573,[191,1663,18541,63487,131071,1048447,1048573],1,8908766777781506633891162151851789259647505327516377231382282240,4456422376342556017701034224426040682518853233112926962094104835⟩
private def pick276 (s : State) : Option Offer :=
  if s.den=10576191035387842041340926370016427771665820878925554574008948017349245 then some ⟨54493183,1005439145,1005439145,2623057857569646602018128123101,[(191,3758511062089429653718148236954),(1663,4611072882139307001776146252631),(63487,1490094096719768274739116057471),(131071,10141282475904666512092000695347),(1048447,743617142870552780829054161149),(1048573,676883068683263696607664121595),(2373247,746784469614369141667409519283)]⟩ else 
  if s.den=6408182029159376548867620746023888671929817162346735166148056640863159680162003227335 then some ⟨67108351,1075635995,1075635995,632709147895219820090484434620,[(191,632709147895219820090484434620),(18541,4480704969013502703848234983239),(63487,632709147895219820090484434620),(1048447,632709147895219820090484434620),(3405823,632709147895219820090484434620),(6291437,1690205913068550438734848285489),(67108351,1267660295320767004035539524237)]⟩ else none
private def state277 : State := ⟨9492991,[63487,131071,524287,1270531,2096893,9492991],1,214873918825930370572783058697799026428732548720014831920595168223816958607360,107486093848575124053457464814899471436888132486089125289602585550796616882935⟩
private def state278 : State := ⟨2096893,[18541,63487,131071,524287,1270531,2096893],1,22635004730429602234235850899042054015081077569644515861868962727854080,11322679421962490436729315851547680961341702787465944641641668632235785⟩
private def state279 : State := ⟨4194271,[63487,524287,1048447,1270531,2373247,4194271],1,107449358582488269226180239102517213337595143648772189856671169050086127697920,53749245176220151509484379359526242278795115452682402649398590196494989217565⟩
private def state280 : State := ⟨2373247,[63487,131071,524287,1048447,1270531,2373247],1,25618118849346983034524284334091163696010927199946066887572186317455360,12814919488087477301653703196461612108229324107260213431463677525008515⟩
private def pick280 (s : State) : Option Offer :=
  if s.den=4081927568136288136141228643202232367921680629271520734004613265465390354353584811145 then some ⟨195032063,1748547653,1748547653,870205989785056712650740353968,[(63487,389217149829588846170696392719),(524287,422551007077578888311615624399),(1048447,820202779741776948778021805985),(1270531,1046198793946491594268294004941),(4746493,1120176939193300857393143556283),(67108351,1267660295320767004035539524237)]⟩ else none
private def state281 : State := ⟨33554167,[18541,63487,524287,1048447,2541061,33554167],1,3860312295050574222922228971464084923191088324207522568125691097924589578328096112640,1931038717502478043515231216222282118127790110908226393327309186114029965388237203865⟩
private def pick281 (s : State) : Option Offer :=
  if s.den=1931038717502478043515231216222282118127790110908226393327309186114029965388237203865 then some ⟨805304831,12465632585,2147483646,105637751572628700745406681269,[(18541,280044057106302832863506574356),(63487,54595282606099442239156065650),(524287,105637751572628700745406681269),(1048447,79237910696394224121581550991),(2541061,54595282606099442239156065650),(33554167,633830307042730286126058675436)]⟩ else none
private def state282 : State := ⟨1270531,[18541,63487,131071,524287,1048447,1270531],1,10794539318835192543941587366381922030909086281731225260727992320,5399741151295030522172240477481531466480026776505021783010229245⟩
private def pick282 (s : State) : Option Offer :=
  if s.den=5399741151295030522172240477481531466480026776505021783010229245 then some ⟨6290681,107859521,107859521,27916018793953884536330902397143,[(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,6309732581158754885688294637092),(1270531,16739181475113551862219736750398)]⟩ else 
  if s.den=161247780824615891295171064602349206290266277247343983785184208285679418963485 then some ⟨16777183,110856981,110856981,6139123830567575414368800236979,[(63487,6139123830567575414368800236979),(524287,6139123830567575414368800236979),(1048447,6139123830567575414368800236979),(1270531,16739181475113551862219736750398),(4194271,20282570392060316055143472046468),(7119743,23897097888086434548958379283505)]⟩ else 
  if s.den=214997048648813761188014407223760688296001858144674774353077017330271633836445 then some ⟨12189503,222377453,222377453,4320065508482667712152499633314,[(63487,3060403492623314320120166206165),(524287,40564901414425672137713545389419),(1048447,3060403492623314320120166206165),(1270531,17998843490972905254252070177547),(4194271,20282570392060316055143472046468),(9492991,3060403492623314320120166206165)]⟩ else 
  if s.den=2705283527238471712967191967138434863836548452107426279913068151118959891284058162755 then some ⟨16777183,279408297,279408297,2435735592497014957743896971190,[(63487,2435735592497014957743896971190),(1048447,2435735592497014957743896971190),(1270531,16739181475113551862219736750398),(4194271,20282570392060316055143472046468),(7119743,23897097888086434548958379283505),(16777183,2435735592497014957743896971190)]⟩ else none
private def state283 : State := ⟨33554167,[191,1663,63487,2096893,4746493,16777183,33554167],1,473841587877081468243875046166706147704995090579899543442905027719255252650079134067809062926417920,237029129576857086548354972399399431344073464188305320096741168099774044835729054436044022330762735⟩
private def pick283 (s : State) : Option Offer :=
  if s.den=237029129576857086548354972399399431344073464188305320096741168099774044835729054436044022330762735 then some ⟨291024407,2242367823,2147483646,1040749025916209127168983377719,[(191,303502720143106926363859625747),(1663,1040749025916209127168983377719),(63487,303502720143106926363859625747),(2096893,303502720143106926363859625747),(4746493,1120176939193300857393143556283),(16777183,303502720143106926363859625747),(33554167,633830307042730286126058675436)]⟩ else none
private def state284 : State := ⟨4746493,[191,1663,63487,524287,2096893,4194271,4746493],1,841719973353979052470414679335953948015282535738007138768012335048612049032744796160,421052468955408214242643116719372882289229865560227182527018711684948260681423682135⟩
private def state285 : State := ⟨2373247,[191,1663,63487,131071,524287,2096893,2373247],1,42280304397278142261033775359022642961517802920354393262152226040709120,21149830244310618585061315825224240257389478977880264804984817494770045⟩
private def state286 : State := ⟨2096893,[191,1663,18541,63487,131071,524287,2096893],1,17815375551681974349513314815401779738787435160739372059789885440,8911769505791271867218758024438349761904040741600122029011231235⟩
private def pick286 (s : State) : Option Offer :=
  if s.den=8911769505791271867218758024438349761904040741600122029011231235 then some ⟨4194271,40911889,40911889,44489890093059800511647776242106,[(191,28002926167846579945886894488978),(1663,16634889037802114855335797739957),(18541,71691293664259303646875137850513),(63487,22710184624892433651565125301201),(131071,16634889037802114855335797739957),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=30351909553522546924626592111066693701137305750678752409213118598481405 then some ⟨9388031,116942577,116942577,38529473056541035647055447159021,[(191,5819648850750714403418262408084),(18541,71691293664259303646875137850513),(63487,17302564531366733425606357635264),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841),(3405823,5819648850750714403418262408084)]⟩ else 
  if s.den=37378376396824663645791487437919061694211022865311885422742965843254685 then some ⟨9388031,108211829,108211829,38294702569645401999294927430245,[(191,6289189824541981698939301865636),(1663,12488988692968542870679660711749),(18541,71691293664259303646875137850513),(63487,17537335018262367073366877364040),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=906372717166486487474587658147575873806926287263608716692298780361006558340310695965 then some ⟨7119743,235894101,235894101,2885043462116405051293543007520,[(191,2885043462116405051293543007520),(63487,2885043462116405051293543007520),(524287,40564901414425672137713545389419),(2096893,2885043462116405051293543007520),(3405823,2885043462116405051293543007520),(4194271,20282570392060316055143472046468),(7119743,23897097888086434548958379283505)]⟩ else none
private def state287 : State := ⟨2373247,[191,1663,63487,131071,524287,1048447,2373247],1,20163300766408861039725315327824221425364278270792130294689300480,10086270612907105219513497267254094633054466287922304478571304065⟩
private def state288 : State := ⟨1048447,[191,1663,18541,63487,131071,524287,1048447],1,8496078271806764838620032684247167352659426351899224309760,4249987722688411791740807959413451121208397730165593584895⟩
private def pick288 (s : State) : Option Offer :=
  if s.den=4249987722688411791740807959413451121208397730165593584895 then some ⟨3405823,54997701,54997701,69914490190838835254381814308436,[(191,28475609484720894777081987715877),(1663,12488988692968542870679660711749),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,38271704917142643206889338391040)]⟩ else 
  if s.den=14474705935649814713782053786753398337987348782545772440087843585 then some ⟨4194271,34453299,34453299,64380366523945919228584656002477,[(191,32165025262649505460946759919849),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,19753253058346515000689751505757),(524287,40564901414425672137713545389419),(1048447,43805828584035559232686496696999),(3405823,19753253058346515000689751505757)]⟩ else 
  if s.den=60710839339423884009389368518219962800468535365517039518059679801101535 then some ⟨6290681,43357063,43357063,42356045350538481338195982656714,[(191,30136770910367899119338688074371),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(524287,40564901414425672137713545389419),(1048447,15696744353783302317473607814800),(3405823,15696744353783302317473607814800),(4194271,20282570392060316055143472046468)]⟩ else none
private def state289 : State := ⟨4746493,[8191,63487,131071,1048573,1270531,4746493],1,121610860559027941311601181730058630325135293063316597976464711390213355601920,60833235568572201738711980520078592439246932098299561655822543364700302392805⟩
private def state290 : State := ⟨2373247,[8191,63487,131071,1048573,1270531,2373247],1,25621197574257534363595778637886960422816355200979206542021271150919680,12816459556260211852985347396504870530567922906090783586075560074501385⟩
private def pick290 (s : State) : Option Offer :=
  if s.den=53755704639495075028832706010085879825115652575252296962352725429238998565335 then some ⟨455663423,27460589977,2147483646,311556512733653817498649386595,[(8191,111045274999485739330868610212),(63487,24783325282227854842812549776),(1048573,316913557049165736464488099147),(1270531,1046198793946491594268294004941),(2373247,24783325282227854842812549776),(4194271,197258962156557231154098736832)]⟩ else none
private def state291 : State := ⟨33554167,[8191,18541,63487,1048573,2541061,33554167],1,3860776218248650209859195040215615256312351445629710552502201747072986540587425464320,1931270785388031926766824209605108343532492591390286465534639877085963089118515337035⟩
private def pick291 (s : State) : Option Offer :=
  if s.den=1931270785388031926766824209605108343532492591390286465534639877085963089118515337035 then some ⟨1073733343,6111545053,2147483646,211300893866569778414758998403,[(8191,211300893866569778414758998403),(18541,280044057106302832863506574356),(63487,111357230935867065909814084924),(1048573,316913557049165736464488099147),(2541061,111357230935867065909814084924),(33554167,111357230935867065909814084924)]⟩ else 
  if s.den=2073669836632927072918073340072625691578335699276225304366163157524620246053830396031362258005 then some ⟨1610416127,14518585217,2147483646,52818926142066556699307139103,[(8191,46875416830904077402898727282),(18541,280044057106302832863506574356),(63487,46875416830904077402898727282),(1048573,316913557049165736464488099147),(2541061,46875416830904077402898727282),(1073733343,46875416830904077402898727282)]⟩ else 
  if s.den=3339471346987121137442170256621711764952279893934255457836752661990889843795796579891702578070386846635 then some ⟨1610416127,14752650909,2147483646,46131691045891400271237124741,[(18541,280044057106302832863506574356),(63487,46131691045891400271237124741),(1048573,316913557049165736464488099147),(2541061,46131691045891400271237124741),(1073733343,46131691045891400271237124741),(1610416127,105650446900482669583902296893)]⟩ else none
private def state292 : State := ⟨1270531,[8191,18541,63487,131071,1048573,1270531],1,10795836581030526250773530047381040844790074699727633412951900160,5400390080029685849380762894256211228990460287568375135868942455⟩
private def pick292 (s : State) : Option Offer :=
  if s.den=161267159219884227798879112366461169985133612983850612486450875280047275046615 then some ⟨7119743,110812983,110812983,6141561353346808892661514353996,[(8191,6141561353346808892661514353996),(63487,6141561353346808892661514353996),(1048573,6141561353346808892661514353996),(1270531,16739181475113551862219736750398),(4194271,20282570392060316055143472046468),(7119743,23897097888086434548958379283505)]⟩ else none
private def state293 : State := ⟨1048573,[191,1663,8191,18541,63487,131071,1048573],1,8497099310391651883442156551256513684653416600075900026880,4250498476644557157110501746321979730514611833610022215805⟩
private def pick293 (s : State) : Option Offer :=
  if s.den=4250498476644557157110501746321979730514611833610022215805 then some ⟨3405823,54993369,54993369,69907259104280909980356025306437,[(191,28476096870699636901609928381025),(1663,12488988692968542870679660711749),(8191,12375396274446777882016088428108),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(1048573,38265935988520944306447371384485)]⟩ else none
private def state294 : State := ⟨1270531,[8191,18541,63487,131071,524287,1270531],1,10295731708997673269386357135863602230066809495302795427840,5150228052820057210495371227617162781218341772645657608835⟩
private def pick294 (s : State) : Option Offer :=
  if s.den=13087043646126987395358578507020095274005460763140747369163873935 then some ⟨3145721,58641985,58641985,27916018793953884536330902397143,[(8191,11605417753881914586055523442182),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(2541061,11605417753881914586055523442182)]⟩ else none
private def state295 : State := ⟨786431,[191,1663,8191,18541,63487,131071,786431],0,12155221248655295501474607254122999928455335436615680,6080408105650056278300597147507188149118731890264705⟩
private def pick295 (s : State) : Option Offer :=
  if s.den=6080408105650056278300597147507188149118731890264705 then some ⟨1048447,70955125,70955125,9591481007776068704364190956799,[(191,172710877182058399607809238993825),(1663,362943325270364547451094694690180),(8191,9591481007776068704364190956799),(18541,286765355905741304073302647455653),(63487,9591481007776068704364190956799),(131071,162260592151167408613834878265715),(786431,9591481007776068704364190956799)]⟩ else 
  if s.den=6374985637144484554815426177512468893379087094152359163135 then some ⟨2096893,103330057,103330057,6586319156311671510321040613222,[(191,6586319156311671510321040613222),(1663,199823929096082216547649646653154),(18541,286765355905741304073302647455653),(63487,6586319156311671510321040613222),(131071,162260592151167408613834878265715),(786431,6586319156311671510321040613222),(1048447,6586319156311671510321040613222)]⟩ else none
private def state296 : State := ⟨63487,[191,1663,8191,18541,63487],1,117921166128316889337289295063460788305920,58988247256336798785511377602744544856705⟩
private def pick296 (s : State) : Option Offer :=
  if s.den=7731648556135320553615761773769330238913181055 then some ⟨1048447,8341561,8341561,81587215371544597818891357968076,[(191,208708744363942664165072822499463),(1663,326945458088480282893831111184541),(8191,81587215371544597818891357968076),(18541,286765355905741304073302647455653),(63487,81587215371544597818891357968076),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=30926771189283051224859403629210129189287294335 then some ⟨524287,7172909,7172909,865385010543693560681496401286239,[(191,215355075888459867529164226926322),(1663,320299126563963079529739706757683),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(63487,94879878420579004547074166821793),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4053602826550518807093546893084200842969074955782785 then some ⟨2373247,33217137,33217137,107870793826429360102492426896049,[(191,32532579829545378285210371871127),(1663,199823929096082216547649646653154),(8191,20488362192138260649216975408313),(18541,71691293664259303646875137850513),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(524287,108475458809494030067881673425511)]⟩ else 
  if s.den=8106223733734408428476784584423132980997807937571585 then some ⟨1905797,64248397,64248397,71250772691732106941610646523023,[(191,27584754484125380318929432906152),(1663,199823929096082216547649646653154),(18541,286765355905741304073302647455653),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=8106246923194169839599123144655896171933282005441185 then some ⟨786431,5785335,5785335,117636184221290025024782353115859,[(191,226733228788815377768018320073355),(1663,308920973663607569290885613610650),(18541,286765355905741304073302647455653),(63487,117636184221290025024782353115859),(262111,117636184221290025024782353115859),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4249464868323770907484491934014658547147037026174383441885 then some ⟨1048573,8342891,8342891,108173126317961695085187050160780,[(191,208702241162807460893503103710970),(1663,326951961289615486165400829973034),(18541,286765355905741304073302647455653),(63487,81574208969274191275751920391090),(524221,81574208969274191275751920391090),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=6374985634001548623389260513746089839581249384582089075765 then some ⟨1048573,16011049,16011049,42505942854954533392955652990853,[(191,189168108105647631952104970010852),(1663,346486094346775315106798963673153),(18541,286765355905741304073302647455653),(63487,42505942854954533392955652990853),(196583,216373353300063944699770139840366),(1048573,42505942854954533392955652990853)]⟩ else 
  if s.den=6375003874054514181125778013774881082389662900821116560735 then some ⟨786431,43626913,43626913,15599653678037612400555345615757,[(191,175714963517189171455904816323304),(1663,359939238935233775602999117360701),(18541,286765355905741304073302647455653),(63487,15599653678037612400555345615757),(262111,15599653678037612400555345615757),(524287,649039583206376793321535588270083),(786431,15599653678037612400555345615757)]⟩ else 
  if s.den=9620200747302539107378338883371400397973828231586627152895 then some ⟨3145721,120783097,120783097,45774864464152575509936000274790,[(191,26717951796753804947598670456295),(1663,199823929096082216547649646653154),(8191,12083609806694427507576603151872),(63487,24691515113814571002747871823918),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(2373247,143382677952870652036651323727827)]⟩ else 
  if s.den=10299208546645311675041037594831707569480125916730763461635 then some ⟨2096893,74566525,74566525,63487633369210472570754902193376,[(18541,286765355905741304073302647455653),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(1048447,44698561738771005890516250506100),(1270531,267827101226211473529451966842002)]⟩ else 
  if s.den=3341910905860731478543936476159081935891391475531346544585062435 then some ⟨1048573,23657053,23657053,28767942221792246351510867176209,[(191,182299107789066488431382577103530),(1663,353355094663356458627521356580475),(18541,286765355905741304073302647455653),(63487,28767942221792246351510867176209),(524221,28767942221792246351510867176209),(524287,40564901414425672137713545389419),(786431,28767942221792246351510867176209)]⟩ else 
  if s.den=4455874125372861431773736160725552556757610055646751768807680105 then some ⟨1048573,21419781,21419781,77893052956456783184500945588063,[(191,186038340743396960370010811198196),(1663,349615861709025986688893122485808),(18541,286765355905741304073302647455653),(63487,31772721385054166843570866334420),(524221,31772721385054166843570866334420),(1048573,51849754173701415450803463829900)]⟩ else none
private def state297 : State := ⟨16252861,[191,18541,79823,131071,524287,2096893,16252861],0,751308345897248662947742527917622798649313630247645297957407650013820550790680412160,375825969469856055399961626011970284882519211492727149659630232446006992800892429415⟩
private def state298 : State := ⟨2096893,[191,18541,79823,131071,253951,524287,2096893],0,5688378152149847681902203367298526663475872897083438541202671261450240,2845490323681249740628162442549767912423570922546220498099336326323565⟩
private def state299 : State := ⟨1048447,[191,18541,79823,131071,253951,524287,1048447],0,2712763807874812785912021955949383547034744196456014725209128960,1357003110640957712495660218499354956320408777437008229842598705⟩
private def pick299 (s : State) : Option Offer :=
  if s.den=1357003110640957712495660218499354956320408777437008229842598705 then some ⟨4194271,97252573,97252573,6997909801747630131356516550607,[(191,6997909801747630131356516550607),(18541,71691293664259303646875137850513),(79823,6997909801747630131356516550607),(131071,10141282475904666512092000695347),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1048447,6997909801747630131356516550607)]⟩ else 
  if s.den=5691638793871160345746885280305508012000957243349497945190146313019055 then some ⟨8126431,430347421,430347421,1581430957017114149097571133960,[(191,1581430957017114149097571133960),(18541,71691293664259303646875137850513),(79823,2081524128252304315312270260403),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(1048447,1581430957017114149097571133960),(4194271,20282570392060316055143472046468)]⟩ else none
private def state300 : State := ⟨253951,[191,8191,18541,79823,131071,253951],0,4935091048953553813220769497950817597905571980247040,2468682694081163999135064021744866776390432729031345⟩
private def pick300 (s : State) : Option Offer :=
  if s.den=2588282964561314151401160468406340337106220023454726571215 then some ⟨1048447,72516121,72516121,9385012938597155892091211206175,[(191,9385012938597155892091211206175),(18541,286765355905741304073302647455653),(79823,9385012938597155892091211206175),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=12883497871268981338172323685249903879697529560299629785700831007131055 then some ⟨4194271,69609117,69609117,9776948238574509240316167419040,[(191,9776948238574509240316167419040),(8191,9776948238574509240316167419040),(79823,9776948238574509240316167419040),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(2373247,143382677952870652036651323727827),(4194271,20282570392060316055143472046468)]⟩ else none
private def state301 : State := ⟨79823,[31,191,8191,18541,79823],0,148263280699136330872917412568449060700160,74166661847977889795641228824544832864945⟩
private def pick301 (s : State) : Option Offer :=
  if s.den=5096645587659553337512060636770680042974474619929265 then some ⟨524287,38353129,38353129,17744699105042431529556538004071,[(31,41873691538804201548456217689478),(191,17744699105042431529556538004071),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(79823,17744699105042431529556538004071),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1335886871627033184848623725564599716744082517104279578415 then some ⟨1048573,39631873,39631873,17172156709370685733847330780041,[(31,41873691538804201548456217689478),(191,17172156709370685733847330780041),(18541,286765355905741304073302647455653),(79823,17172156709370685733847330780041),(131071,162260592151167408613834878265715),(262111,17172156709370685733847330780041),(524287,40564901414425672137713545389419)]⟩ else none
private def state302 : State := ⟨1048573,[191,1663,18541,95231,131071,524221,1048573],0,1751314326668316363986884802088018250976600451675483864371131035156480,876058415879476725453537069347111746129937036587106212628472539755415⟩
private def state303 : State := ⟨524287,[191,1663,18541,95231,131071,524221,524287],0,1670186678926157203961651540175531961479686175391993187291627520,835476801214104049459157416171417484648123722990298446201144355⟩
private def state304 : State := ⟨131071,[31,191,1663,8191,18541,131071],1,243450149426202610244726286582628724244480,121783176967494456402346335057087754011265⟩
private def pick304 (s : State) : Option Offer :=
  if s.den=121783176967494456402346335057087754011265 then some ⟨262111,1794021,524286,1057430541030033041042820002183924,[(31,571397128846602223621714206617204),(191,379351598360262743260390605719519),(1663,571397128846602223621714206617204),(8191,649117583396643152748686355676436),(18541,379351598360262743260390605719519),(131071,379351598360262743260390605719519)]⟩ else 
  if s.den=30926959574072184697832254134082492218914758015 then some ⟨507901,4464013,524286,865385010543693560681496401286239,[(191,244143043478831219841708010088119),(1663,291511158973591727217195923595886),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(253951,152455813601321709172161733145387)]⟩ else 
  if s.den=8235413004256917470559199978260123084720706323576629319805 then some ⟨524287,3264559,3264559,865385010543693560681496401286239,[(191,267827101226211473529451966842002),(1663,267827101226211473529451966842002),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(131071,208470649126536517467366714727330),(507901,208470649126536517467366714727330),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2158592337958784895125742465501739121859229055178993887643408355 then some ⟨524287,9481281,9481281,865385010543693560681496401286239,[(191,203805051439787330670255673925163),(1663,331849151012635616388648259758841),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(262111,71779829523233930829257060819476),(507901,71779829523233930829257060819476),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2227952758504299413680445285612328355723195887653277616650321955 then some ⟨524287,9412905,9412905,865385010543693560681496401286239,[(191,204065758289770446576258192849480),(1663,331588444162652500482645740834525),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(253951,99449784813352771150089583656521),(524221,72301243223200162641262098668109),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1131579433997092176507711841007787184200166914534987354774315171266455 then some ⟨786431,6125479,6125479,111103920826743006861463277380192,[(191,223467097091541868686358782205521),(1663,312187105360881078372545151478483),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(507901,111103920826743006861463277380192),(524221,111103920826743006861463277380192),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=889909145857767197463136330835595083057721466764664640402519454454249472105 then some ⟨786431,45640021,45640021,14911578017062632966946908610396,[(191,175370925686701681739100597820623),(1663,360283276765721265319803335863381),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(507901,14911578017062632966946908610396),(524221,14911578017062632966946908610396),(524287,649039583206376793321535588270083),(786431,14911578017062632966946908610396)]⟩ else none
private def state305 : State := ⟨18541,[31,191,1663,8191,18541],1,1857377238664265520055589955006627840,929138993122006060855157396045561215⟩
private def pick305 (s : State) : Option Offer :=
  if s.den=929138993122006060855157396045561215 then some ⟨253951,1155407,524286,917647623763510893998825354248339,[(31,641288587479863297143711530584996),(191,589025974260045963826382577622896),(1663,641288587479863297143711530584996),(8191,2596485192636209709384415760037910),(18541,589025974260045963826382577622896)]⟩ else 
  if s.den=6080436164494029589023352248102785302137256085720705 then some ⟨524287,9400985,9400985,72392917746584738399938859051848,[(191,204111595551462734455596573041349),(1663,331542606900960212603307360642655),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(95231,72392917746584738399938859051848),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=31411952281842537503242464342910220543249365561350115 then some ⟨507901,3560637,524286,865385010543693560681496401286239,[(191,263482971006954361900995544571688),(1663,272171231445468585157908389112316),(18541,286765355905741304073302647455653),(262111,1298242596318104854692207880018955),(507901,191135668657567993290736802112526)]⟩ else 
  if s.den=1593548573994976128454753629541486789960696570752848051165 then some ⟨524287,16651989,16651989,40869876495947536773339762286868,[(191,188350074926144133642297024658859),(1663,347304127526278813416606909025145),(18541,286765355905741304073302647455653),(95231,40869876495947536773339762286868),(131071,162260592151167408613834878265715),(524221,40869876495947536773339762286868)]⟩ else 
  if s.den=1593749203511694589608499881102469158328498329884339708255 then some ⟨1048573,18732317,18732317,36331049375359008014158057162045,[(191,186080661365849869262706172096448),(1663,349573541086573077796197761587557),(18541,286765355905741304073302647455653),(95231,36331049375359008014158057162045),(131071,162260592151167408613834878265715),(262111,36331049375359008014158057162045),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=1671162383573868130909553545827259392755988479261811740904070115 then some ⟨1270531,12456955,12456955,54633313987397154997087909112905,[(191,54633313987397154997087909112905),(1663,199823929096082216547649646653154),(18541,286765355905741304073302647455653),(95231,54633313987397154997087909112905),(131071,162260592151167408613834878265715),(262111,54633313987397154997087909112905),(1048573,54633313987397154997087909112905)]⟩ else none
private def state306 : State := ⟨146683,[73,127,1663,8191,63487,131071,146683],0,4483967490623205256715744082461302238977813181890560,2243063083361608857634148545367817933309456224291015⟩
private def state307 : State := ⟨63487,[73,127,1663,8191,36671,63487],0,233222144550622207193240914063597995294720,116668896776717908864866389518917275467355⟩
private def pick307 (s : State) : Option Offer :=
  if s.den=15291908969421193032826902540634006212781687205 then some ⟨149503,1162071,524286,585648152171319073384284794013048,[(73,1401515539469095304137525360515694),(127,585648152171319073384284794013048),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(36671,585648152171319073384284794013048),(63487,585648152171319073384284794013048),(131071,585648152171319073384284794013048)]⟩ else 
  if s.den=17113343785899313026025196613803342717378033465 then some ⟨149503,1006569,524286,676123280015455400401511684607351,[(73,1401515539469095304137525360515694),(127,676123280015455400401511684607351),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(63487,676123280015455400401511684607351),(146683,676123280015455400401511684607351)]⟩ else 
  if s.den=87221045766263509019004964660002707845128870268602522401247935 then some ⟨524287,4104015,4104015,165829007409055991980231362425220,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(63487,165829007409055991980231362425220),(74167,165829007409055991980231362425220),(131071,165829007409055991980231362425220),(146683,579963163563777034899084260814187),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=22861595526841094612480410291997969755994573314973675749113497490785 then some ⟨524287,43576873,43576873,15617567002613448810949542314878,[(1663,199823929096082216547649646653154),(63487,15617567002613448810949542314878),(74167,15617567002613448810949542314878),(131071,162260592151167408613834878265715),(146683,579963163563777034899084260814187),(262111,15617567002613448810949542314878),(524287,649039583206376793321535588270083)]⟩ else none
private def state308 : State := ⟨8191,[31,73,127,191,1663,8191],1,100171353611490967536165999083520,50112668848606119457157510169115⟩
private def pick308 (s : State) : Option Offer :=
  if s.den=50112668848606119457157510169115 then some ⟨95231,441037,131070,1744411580052998736163298341271176,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(127,1744411580052998736163298341271176),(191,1543101222441375501209080450990590),(1663,1543101222441375501209080450990590),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=4000143565502286273428683934229266645 then some ⟨79823,926205,131070,734788447311207483145469107663570,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(127,876767841387592340994497970760270),(191,1596331345196026015359228431672824),(8191,2596485192636209709384415760037910),(79823,734788447311207483145469107663570)]⟩ else 
  if s.den=136295337112146378735497747750713336109555 then some ⟨131071,1369985,524286,496768018512521616606568111960012,[(31,2679916258483468899101197932126547),(1663,496768018512521616606568111960012),(8191,2596485192636209709384415760037910),(36671,4639729031795836755203427924786521),(74167,496768018512521616606568111960012)]⟩ else 
  if s.den=184116511168536600367519018283006678857115 then some ⟨131071,939335,524286,724517593661342254815107725000705,[(31,2679916258483468899101197932126547),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(1663,724517593661342254815107725000705),(8191,2596485192636209709384415760037910),(28031,724517593661342254815107725000705),(131071,724517593661342254815107725000705)]⟩ else 
  if s.den=240866775393721439551827973295855942362715 then some ⟨146683,1540777,524286,441702292961198750323213037878640,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(127,441702292961198750323213037878640),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(36671,441702292961198750323213037878640),(131071,441702292961198750323213037878640)]⟩ else 
  if s.den=320317145308980214409860510313844911270555 then some ⟨131071,672987,524286,1011259851738409400072734265095071,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(191,1330213804292490634402318452414162),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(48767,1011259851738409400072734265095071),(131071,1011259851738409400072734265095071)]⟩ else 
  if s.den=417002780655591421909053544780180693539355 then some ⟨131071,686731,524286,1744411580052998736163298341271176,[(73,4552211568018333714109170545300641),(127,1744411580052998736163298341271176),(191,1320094299419190391079532922316157),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(63487,991020841991808913427163204899061),(131071,991020841991808913427163204899061)]⟩ else 
  if s.den=17864366130626138007240425295433747677215483405 then some ⟨146683,962487,524286,707089793256300528658308335451322,[(31,2679916258483468899101197932126547),(1663,707089793256300528658308335451322),(8191,2596485192636209709384415760037910),(36671,707089793256300528658308335451322),(74167,707089793256300528658308335451322),(131071,707089793256300528658308335451322)]⟩ else 
  if s.den=20335974604231226872238814218295071881833725285 then some ⟨131071,5722981,524286,118917874066308612054932423305885,[(73,4552211568018333714109170545300641),(191,1037658197477721590367042060184727),(1663,1392103229746338327139315390257613),(8191,2596485192636209709384415760037910),(48767,218053822881483216715831994012193),(63487,118917874066308612054932423305885),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=35331061215077241917780782606956037193590124345 then some ⟨149503,901973,524286,754528942487055518210355758834840,[(31,2679916258483468899101197932126547),(73,1401515539469095304137525360515694),(127,754528942487055518210355758834840),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(131071,754528942487055518210355758834840),(146683,754528942487055518210355758834840)]⟩ else 
  if s.den=2620398817138633801316047303610108410536998752295615 then some ⟨146683,7264453,524286,93684236630325356489573160548157,[(31,2679916258483468899101197932126547),(1663,199823929096082216547649646653154),(8191,2596485192636209709384415760037910),(74167,93684236630325356489573160548157),(131071,162260592151167408613834878265715),(146683,579963163563777034899084260814187)]⟩ else 
  if s.den=5282099644837692898433980342087748428553304359950535 then some ⟨149503,1083555,524286,628085084598268594512275994170612,[(31,2679916258483468899101197932126547),(127,628085084598268594512275994170612),(1663,628085084598268594512275994170612),(8191,2596485192636209709384415760037910),(131071,628085084598268594512275994170612),(146683,628085084598268594512275994170612),(149503,628085084598268594512275994170612)]⟩ else none
private def state309 : State := ⟨131071,[127,191,1663,9343,11903,131071],0,178274518871156242147712950017200561848320,89178466897402085122158409230379296612635⟩
private def pick309 (s : State) : Option Offer :=
  if s.den=34611143966017620658846022364811739187626382485 then some ⟨776221,68127865,68127865,9989520937458952029786185356954,[(1663,199823929096082216547649646653154),(9343,9989520937458952029786185356954),(11903,223343504699736386835095040724246),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101)]⟩ else 
  if s.den=46755110874238247002441065900167870283148566245 then some ⟨1270531,22965201,22965201,29634608198808141366877181473985,[(127,126660162340750966748231048735078),(191,29634608198808141366877181473985),(1663,276134769638584409029760515489680),(9343,29634608198808141366877181473985),(11903,223343504699736386835095040724246),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=49026146874732621374090635794136724246411941553218385 then some ⟨1689607,33004749,33004749,20620206317638620033945697174172,[(127,50349321798248774266120179898552),(191,20620206317638620033945697174172),(1663,199823929096082216547649646653154),(9343,20620206317638620033945697174172),(11903,223343504699736386835095040724246),(131071,162260592151167408613834878265715),(1048573,20620206317638620033945697174172)]⟩ else none
private def state310 : State := ⟨1663,[31,73,127,191,1663],1,12227948438902705998067138560,6118015974680273404609633765⟩
private def state311 : State := ⟨4583,[73,3301,3967,4583],0,441360657780304853819930495114280960,220788240976978581665024190210741455⟩
private def state312 : State := ⟨131071,[73,191,3967,24571,26407,131071],0,50313688948290350983528374259442931952177297489920,25168371036799475478822139954883100777279277199285⟩
private def state313 : State := ⟨24571,[73,191,3301,3967,24571],0,14535859713310359278660801174045636689920,7271590765774717020499872028587238073405⟩
private def state314 : State := ⟨8191,[73,191,3301,7933,8191],1,6257936456964804955065103723201371832320,3130404523337553913302135032863709750155⟩
private def state315 : State := ⟨36671,[73,7933,26407,36671],0,739794865254036907673241058414679273987112960,370088299635960100637410742792865542943131885⟩
private def state316 : State := ⟨7933,[73,191,3301,7933],1,763908258906836542366345669336104960,382176110772500782969373096430681205⟩
private def pick316 (s : State) : Option Offer :=
  if s.den=3570671402947474815282852839951854498315 then some ⟨190391,1663241,524286,865385010543693560681496401286239,[(191,409179868607061109560640469338801),(3301,409179868607061109560640469338801),(7933,670228470371802981348394278303540),(9343,409179868607061109560640469338801)]⟩ else none
private def state317 : State := ⟨1048447,[191,9343,126943,131071,524287,633791,1048447],0,42722578255316657900149829968284096400622521443719393120385006305280,21371074876090853732406970019442091432152699098414544863969893985735⟩
private def state318 : State := ⟨1048447,[191,3301,126943,131071,524287,896927,1048447],0,60460019484917227319160839350754061295216028150359026041162846699520,30243872310252971666758578772226391258264039634901193739270398448295⟩
private def state319 : State := ⟨524287,[191,3301,8191,9343,126943,131071,524287],1,64293016924554076339133022636141254288243087569405870080,32161316410716859768061034258550173875120323884179922055⟩
private def pick319 (s : State) : Option Offer :=
  if s.den=35357289857456503438438181946724475638320285633153254861062248669205 then some ⟨3587711,26972239,26972239,71273965009017133571214470836782,[(191,36246408130453190228767335365542),(3301,25232044467716489051085051369430),(9343,25232044467716489051085051369430),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(1048447,36912230098964344890056681862695),(1048573,48579415715032576554560556347405)]⟩ else none
private def state320 : State := ⟨131071,[191,3301,8191,9343,126943,131071],1,122629197930439140966669125816614636017309355868160,61342959887841696948543515781528387839332891878265⟩
private def state321 : State := ⟨262111,[191,3301,3967,9343,131071,262111],1,253202863687478448111415883429264049311263154503680,126660505574644328784412606169794216813494116438905⟩
private def pick321 (s : State) : Option Offer :=
  if s.den=34811659025659354026442497921077338269481767970663207650187435 then some ⟨896927,7213423,7213423,108422970131162920919448077216687,[(191,94346988086221607540102558086991),(3301,94346988086221607540102558086991),(3967,335071667420876414343912425305838),(9343,94846675712624059208624612198804),(131071,162260592151167408613834878265715),(524221,94346988086221607540102558086991),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=31223516894907567428874990332858133782031473700623038848059665512245 then some ⟨896927,48755089,48755089,13958845072395969309516576102724,[(191,28068807770335140905076206054678),(3301,13958845072395969309516576102724),(3967,335071667420876414343912425305838),(131071,162260592151167408613834878265715),(524221,13958845072395969309516576102724),(524287,649039583206376793321535588270083),(896927,189693562917885949106963952693877)]⟩ else none
private def state322 : State := ⟨9343,[191,3301,3967,8191,9343],1,7370072883019805583580580941466299269120,3686798116922068096808502157071176124505⟩
private def pick322 (s : State) : Option Offer :=
  if s.den=3686798116922068096808502157071176124505 then some ⟨131071,9228757,524286,932721358433596447253311809242255,[(191,73743921726607053032900228585880),(3301,141080269616509939604715636541896),(3967,335071667420876414343912425305838),(8191,2596485192636209709384415760037910),(9343,379387337328763424701006111353410)]⟩ else 
  if s.den=245373243591006857108445302611181526616263886627705 then some ⟨524287,3266837,3266837,865430679128156181697070629959247,[(191,208325280337487584145382587151896),(3301,208370948921950205160956815824904),(8191,649117583396643152748686355676436),(9343,379387337328763424701006111353410),(126943,208325280337487584145382587151896),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=253352421249827558574013803506693349575166207543385 then some ⟨524287,7099797,7099797,921664855015324252173302953309459,[(191,95856928563151443192917940451472),(3301,152136773034782134684724492474692),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(9343,373229238451358298754871556498756),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state323 : State := ⟨95203,[73,191,3301,16381,95203],0,29280232505032523340636423256009601649258402938880,14647019398144755253314934539025159686383342728505⟩
private def state324 : State := ⟨9388031,[73,16381,52813,126943,524287,9388031],0,11260225932590854287726415501150017491556801701322629782210640609280,5632687842243921738452127988273282857333460462130024201270820270935⟩
private def state325 : State := ⟨16777183,[73,191,16381,52813,16248703,16777183],1,326971830149599703445855032022038939345592421707633393994873399785491005440,163560681332837781797571217512240843343029451560741971648748289949128545865⟩
private def state326 : State := ⟨16777183,[73,191,16381,52813,126943,16777183],1,20122948276342513436508845999166391322384383499609162305798259343360,10066076125142897977615272893611314290317784229346919052477498662455⟩
private def state327 : State := ⟨524287,[73,191,16381,52813,126943,524287],1,1199423471563673226478820641125852307656897814294053299159040,599986071865753504483754685969111399113771616447583545609385⟩
private def pick327 (s : State) : Option Offer :=
  if s.den=599986071865753504483754685969111399113771616447583545609385 then some ⟨33548287,180795125,180795125,6980708141038094392832055879573,[(73,17781839485836183171706410193153),(191,8266534178063085881036420815971),(16381,3764286973124285994585026641972),(52813,8600365649563356793855186880739),(126943,6980708141038094392832055879573),(524287,3764286973124285994585026641972)]⟩ else none
private def state328 : State := ⟨12123151,[73,16381,52813,131071,3145721,12123151],0,47228720588162089775593753630811513764766727148650700805006961064940666880,23625159004799584023258876738630983078797000625354139265765489751728652495⟩
private def state329 : State := ⟨33548287,[73,191,3967,52813,131071,3145721,33548287],0,130695607888376816398365261592654314446965476899106150117412152533550366720,65377690561938131620475854183884718372280060828951164653964132335442458815⟩
private def state330 : State := ⟨33554167,[73,3967,16381,52813,9388031,16777183,33554167],0,27451557230076949532184808382967481647240118601497459232507765960562622976742164225064960,13732054867964849766276098685611201289067043191205536828283808483259341095272946369718545⟩
private def state331 : State := ⟨9388031,[73,3967,16381,52813,524287,4194271,9388031],0,48764238115417656241364283895703185109444170506941977231537787266746286080,24393270212440013499307706994965171994434660543151920564162503151911730345⟩
private def state332 : State := ⟨33548287,[73,52813,4194271,12123151,16777183,33548287],1,35443113262849643682764252438297290657448139748475802523671464326603798553186142215208960,17729660420778897681226587712537146830469946658170779744231778784182083435240821102457145⟩
private def pick332 (s : State) : Option Offer :=
  if s.den=594903986612105402871789688946619418453109278649354258058170392031502585994004196488971153673215 then some ⟨493484671,5074147677,2147483646,172700360214806833987898752087,[(73,134123950890654562028575585516),(52813,393258997938801713593910132806),(12123151,134123950890654562028575585516),(16777183,134123950890654562028575585516),(33548287,134123950890654562028575585516),(33554167,672406716366882558085381842007)]⟩ else none
private def state333 : State := ⟨33554167,[73,16381,52813,12123151,16777183,33554167],1,35449325368396894138729536085687499900586442217493626554478615743994767366125053867458560,17732767893994271685817809086544997616513453537861836524117323547145718229786343382866945⟩
private def state334 : State := ⟨12123151,[73,16381,52813,524287,4194271,12123151],1,62971267123652943460121130929119314885795906380546492082522917346088058880,31500034263756943505421501842475703353504323686018159605496319116181214745⟩
private def state335 : State := ⟨20280191,[73,191,3967,16381,4194271,16777183,20280191],0,1767331474443722258448016574926285125407640581750723191827220399416221964246712320,884069879360203930222319052402909757846837950942922974900621481128509636315831735⟩
private def state336 : State := ⟨24373247,[73,191,16381,52813,4194271,16777183,24373247],0,2124023693899076727097731771414635969929255353887904539254678454012202308421550080,1062497563997619764117574000019135078496606345931640612715513764789049773140989495⟩
private def pick336 (s : State) : Option Offer :=
  if s.den=1062497563997619764117574000019135078496606345931640612715513764789049773140989495 then some ⟨38273023,665659973,665659973,1022390952507935950246401874105,[(73,6015699863133978533621915115470),(191,8237840548794367019433905984116),(16381,2223136917148706425048190655177),(52813,8629059278832075655457701712594),(4194271,1022390952507935950246401874105),(16777183,1022390952507935950246401874105),(24373247,6980653293785431158368143682291)]⟩ else none
private def state337 : State := ⟨33548287,[73,191,3967,52813,4194271,16777183,33548287],1,2923588953009056034500289399843975449408548185197694669148045353766396606524948480,1462463052780493922844530082363664927581117042769720491333629250694153973273187895⟩
private def pick337 (s : State) : Option Offer :=
  if s.den=1462463052780493922844530082363664927581117042769720491333629250694153973273187895 then some ⟨38273023,335052883,335052883,3683303573168221187851718287157,[(73,6222634596751230673114229224336),(191,8285820810131596954944019530943),(3967,2334111128091498693520277670389),(52813,8581079017494845719947588165767),(4194271,2031215871799786683007736467869),(16777183,3380408316876509177339177084637),(33548287,2031215871799786683007736467869)]⟩ else 
  if s.den=54210064191009717217646276973937257161857410407071901461421528293605404444937963456533065 then some ⟨40349131,389583241,389583241,3380408316876509177339177084637,[(191,2108362400073830978638131327758),(52813,6292144076096811723235651516529),(4194271,1746904543673317115113658636214),(16777183,3380408316876509177339177084637),(33548287,1746904543673317115113658636214),(37067647,9180037138612429380149325032180)]⟩ else none
private def state338 : State := ⟨4194271,[73,191,3967,16381,52813,524287,4194271],1,5194298242210684437522612182798608388791620065519799808046860861440,2598337203236761094984422931173232384344987840703968762370139505495⟩
private def pick338 (s : State) : Option Offer :=
  if s.den=2598337203236761094984422931173232384344987840703968762370139505495 then some ⟨33548287,383147881,383147881,3487841388480810033356660886853,[(73,17781839485836183171706410193153),(191,8484133462877591263577705490805),(3967,2502669732147913056781462860100),(16381,3208308573481603401623388681930),(52813,8382766364748851411313902205906),(524287,1776245589733215637767677527267),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=43592778754411333217834045665689724413682196136265332752567344219219120585 then some ⟨33554167,536222085,536222085,4267473506591785335275020209339,[(73,17781839485836183171706410193153),(191,8350453235615650135280080527690),(3967,1745486859497609222730493993814),(16381,2673587664433838888432888829473),(52813,8516446592010792539611527169020),(4194271,1269184453381618787534178520200),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=87169762216964190164971681024380846747699959091447026079028240360384337065 then some ⟨33554167,223477559,223477559,3109024944449210657966153974462,[(73,17781839485836183171706410193153),(191,8266534178063085881036420815971),(3967,3109024944449210657966153974462),(52813,8600365649563356793855186880739),(524287,3045338139933222229829122193265),(4194271,3045338139933222229829122193265),(33548287,3045338139933222229829122193265)]⟩ else 
  if s.den=1462719378319569861483850946552179183160669494083001731490214346678162981702227695 then some ⟨38273023,670076445,670076445,4398638298935342077390617255304,[(73,6189613276966254070161968965595),(191,8322346494399173690541024017841),(3967,1651797722109354406933638960982),(16381,2561160699567933109476662790075),(52813,8544553333227268984350583678870),(16777183,3043127422278791840470498966442),(33554167,1690214165756555139517569141596)]⟩ else 
  if s.den=2124610145445335797045825529612447399850837784825733954039596822279016462216500055 then some ⟨33554167,1565667733,1565667733,434680181176012603516271874822,[(73,17781839485836183171706410193153),(191,8606705493675187492369821727303),(52813,8260194333951255182521785969408),(524287,434680181176012603516271874822),(4194271,434680181176012603516271874822),(24373247,6980653293785431158368143682291),(33548287,434680181176012603516271874822)]⟩ else 
  if s.den=2924908758778306669815217335362806003373731293247581784709068774768476230063299855 then some ⟨33554167,536242133,536242133,2924301768710743314609278514025,[(73,17781839485836183171706410193153),(191,8476340527199173605487774102056),(3967,2542960020021653703271058415837),(52813,8390559300427269069403833594654),(524287,1269137003529480080832718183418),(33548287,1269137003529480080832718183418),(33554167,1690214165756555139517569141596)]⟩ else 
  if s.den=54219565575609268817322283087412045042148041090337296883268049357001768014205635311883665 then some ⟨40349131,779122441,779122441,4552974995154053699902155919852,[(191,2872572817955104278200055045679),(16381,1637712062845285993077382624930),(52813,6292144076096811723235651516529),(16777183,2972052056480237954338121967344),(33554167,1690214165756555139517569141596),(37067647,9180037138612429380149325032180)]⟩ else none
private def state339 : State := ⟨131071,[73,191,3967,16381,52813,131071],1,2362111386839222859053639087168066839820900976600023040,1181598510180481875901122693734989436774207258981282935⟩
private def pick339 (s : State) : Option Offer :=
  if s.den=619496738106994301270571913730236406838038801189519886142345 then some ⟨12123151,178884073,178884073,19459522826261077407498701671981,[(73,17781839485836183171706410193153),(191,8266534178063085881036420815971),(3967,13961306873977247981798345917150),(16381,20286125313283573620623992977273),(52813,14098581601847186219555542635570),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=5815854581747343817151468513828785024724120244770049566220805272695 then some ⟨9388031,211330577,211330577,3220379859379634055164431860060,[(73,17781839485836183171706410193153),(3967,3220379859379634055164431860060),(16381,20286125313283573620623992977273),(52813,6292144076096811723235651516529),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(9388031,3220379859379634055164431860060)]⟩ else 
  if s.den=7916240765775426439295715886416966521125148081045517413904820144631451305 then some ⟨16248823,102203825,102203825,6658896903730138543510961697017,[(73,17781839485836183171706410193153),(191,8433449913813221337445803848355),(16381,20286125313283573620623992977273),(52813,8433449913813221337445803848355),(786431,6658896903730138543510961697017),(2031103,6658896903730138543510961697017),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=72236092275744341246017626322074561640601556793230281821304903230125182015 then some ⟨40349131,625321761,625321761,1088343275873741625516130430753,[(191,2108362400073830978638131327758),(16381,1088343275873741625516130430753),(52813,6292144076096811723235651516529),(131071,10141282475904666512092000695347),(3145721,3380409156411872865108343529792),(37067647,9180037138612429380149325032180)]⟩ else 
  if s.den=128629595028469361961636332096677393198688292017698267401957161376950852488064015 then some ⟨16248823,123841391,123841391,5495454535405508542186426304462,[(73,17781839485836183171706410193153),(191,8266534178063085881036420815971),(16381,20286125313283573620623992977273),(52813,8600365649563356793855186880739),(786431,5495454535405508542186426304462),(4194271,20282570392060316055143472046468),(16248823,5495454535405508542186426304462)]⟩ else none
private def state340 : State := ⟨524287,[191,3967,16381,52813,149503,524287],1,1412580403112044697279821032351898659282335918422439378288640,706614131556255533434965116756655045978952742362817034568585⟩
private def state341 : State := ⟨52813,[73,191,3967,16381,52813],1,18021479696954520103863823602051291197364051640320,9014949990314271470432991994682190849037599918985⟩
private def state342 : State := ⟨131071,[73,191,16381,26407,126943,131071],1,5677582987293488594306531606798634394558724080234659840,2840127613993541566896715166924824646818552100370382285⟩
private def pick342 (s : State) : Option Offer :=
  if s.den=1489041986357831927483578104721515539606558225046886617055795 then some ⟨524287,3476999,3476999,871746965822247825728499615282352,[(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(16381,195733370599726064611105500710106),(26407,202095325878280329658108714706219),(126943,195733370599726064611105500710106),(131071,195733370599726064611105500710106),(524287,649039583206376793321535588270083)]⟩ else none
private def state343 : State := ⟨26407,[73,191,3967,16381,26407],1,341225426912457304954440557466794622588026880,170695661869506967421524851735030974363084845⟩
private def state344 : State := ⟨16381,[73,191,3301,3967,16381],1,12921290022434766167617409779869532815360,6464030820218387829799858057902487005835⟩
private def state345 : State := ⟨1048447,[191,52813,131071,149503,524287,761623,1048447],0,20450896210300525682954119175791225207009054410132894174698019584427062790759383040,10230123849896583935127538295154619982256193164601892473121269019589824355613580105⟩
private def state346 : State := ⟨67108351,[191,8191,52813,149503,761623,1048573,67108351],0,1372590876498799220506531607205535507405137402936487807225605704541951994924143249236951040,686609247330558507125720657850713861663439536127552811242703790512930791906342904759297445⟩
private def state347 : State := ⟨149503,[191,8191,52813,95203,131071,149503],0,48848913722666927392421987507432637457694813513640200247485399040,24435727320665485705891875846166133685991954732691919698508285215⟩
private def pick347 (s : State) : Option Offer :=
  if s.den=997431539409825817194285167018055998908138064576226641023502689771805527126602129875726885 then some ⟨161396527,4506681751,2147483646,151012379272369198835568989541,[(191,405967285786524567688107606692),(8191,158476879433362409020044907229),(52813,648213904452957082446448749957),(131071,158476879433362409020044907229),(149503,151012379272369198835568989541),(1048573,316913557049165736464488099147),(97487743,151012379272369198835568989541)]⟩ else none
private def state348 : State := ⟨131071,[73,191,8191,52813,95203,131071],0,326739844570492611518233542296076609707397885766536014069760,163446401213791600876851139081932360460940280346828623495905⟩
private def pick348 (s : State) : Option Offer :=
  if s.den=85692823353175157048921653155849071468984996762197738526797544735 then some ⟨761623,4011737,4011737,169643407292620858976236282404240,[(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(8191,649117583396643152748686355676436),(52813,169643407292620858976236282404240),(95203,169643407292620858976236282404240),(131071,169643407292620858976236282404240),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=65265625200715322637070856241517237359422760189015328209995126413704905 then some ⟨761623,9398621,9398621,72411126466518537871326997318388,[(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(8191,649117583396643152748686355676436),(52813,72411126466518537871326997318388),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(761623,72411126466518537871326997318388)]⟩ else none
private def state349 : State := ⟨95203,[73,191,8191,52813,95203],0,2492827183307591335435741747254002454432662092335022080,1247006593478279717686224558307576507854065966894497055⟩
private def state350 : State := ⟨26407,[73,191,8191,23801,26407],0,495778757866579707760077777366905482043719680,248014617432155261070735180767076016166032745⟩
private def pick350 (s : State) : Option Offer :=
  if s.den=1716819860863540023705672500676789181653312189183414635 then some ⟨223087,2992805,524286,227400292983297250214013012830284,[(73,381332848009120259386310984963040),(191,381332848009120259386310984963040),(8191,2596485192636209709384415760037910),(23801,227400292983297250214013012830284),(52813,227400292983297250214013012830284),(131071,227400292983297250214013012830284)]⟩ else 
  if s.den=462683947525523748052408987297940538995928175500197294198555 then some ⟨149503,2767385,524286,245923401999315934330333226082940,[(191,245923401999315934330333226082940),(8191,2596485192636209709384415760037910),(26407,245923401999315934330333226082940),(95203,893572840387852408316394766516115),(131071,245923401999315934330333226082940),(149503,245923401999315934330333226082940)]⟩ else none
private def state351 : State := ⟨126943,[73,8191,36671,52813,126943],0,5121183057644972309460360004778442250827252874535239680,2561854274883649105653944785317129622978250148695299805⟩
private def state352 : State := ⟨36671,[73,3967,8191,26407,36671],0,763851718699403875429693817813593724792340480,382124450059012880917815630179801041503490895⟩
private def state353 : State := ⟨3967,[73,191,3301,3967],1,96282866007919907028780649021440,48175483521051403374432509319385⟩
private def pick353 (s : State) : Option Offer :=
  if s.den=10420344415451252513370664290033024501745 then some ⟨52813,355719,131070,1913208835743597971788825491085763,[(73,4552211568018333714109170545300641),(191,1913208835743597971788825491085763),(3967,5361225865685722037834201563419014),(8191,2596485192636209709384415760037910),(26407,1913208835743597971788825491085763)]⟩ else 
  if s.den=550329649613226998988644893149514123010658685 then some ⟨126943,450541,131070,1510550058356236007215212854908958,[(73,4552211568018333714109170545300641),(191,1525341648157833586434714000124474),(3967,1510550058356236007215212854908958),(8191,2596485192636209709384415760037910),(52813,1510550058356236007215212854908958)]⟩ else 
  if s.den=69860496710851874932615548671078771317342045449955 then some ⟨126943,1013481,131070,865444440095649442427159967548951,[(73,4552211568018333714109170545300641),(191,1525341648157833586434714000124474),(8191,2596544622188165591130079326300622),(52813,671512079498162202277841631824905),(126943,671512079498162202277841631824905)]⟩ else none
private def state354 : State := ⟨4194271,[9343,26407,253951,293311,2096893,4194271],0,20241915064244483760065933210203184103339597971293004117213868366044818739036160,10125586985170681483360033277138267461216798457479015921701653668245129401261765⟩
private def state355 : State := ⟨4194271,[4583,9343,26407,507901,524287,1048447,4194271],0,8763853932851965208701340748262285877592357931681167548600818300213915256094720,4383931358696401367137395516463328757043044971226628874551551609806196188465285⟩
private def state356 : State := ⟨13520383,[4583,8191,9343,507901,1048573,4194271,13520383],0,118504910420498235418452229512978421123115928519811356406436715085831208546687244042240,59279554242599960544472085857927134265266405760762238313258445840122601278700971868145⟩
private def state357 : State := ⟨253951,[4583,8191,9343,26407,131071,253951],0,7484138281529224527363502541268812839738020405046149120,3743799822833311322012344398568778820567395845378001015⟩
private def pick357 (s : State) : Option Offer :=
  if s.den=18978400982363015845312485819926147229878967311244860848373713759401163717607786602865 then some ⟨4194271,100921401,100921401,6743512546381286630441735691557,[(4583,36254313151956322898025130391966),(9343,6743512546381286630441735691557),(26407,50336206021536738157749478887767),(253951,83747073910914993044516376177921),(1048573,6743512546381286630441735691557),(2096893,6743512546381286630441735691557),(4194271,20282570392060316055143472046468)]⟩ else none
private def state358 : State := ⟨293311,[31,9343,26407,131071,262111,293311],0,2265723458476926930233521622686185750660144963759922363760640,1133381945092312188696267368948461284113585535149347406457065⟩
private def state359 : State := ⟨26407,[31,4583,8191,9343,26407],0,224843449455872914945030841533840088346132480,112475020038953945646884436537517288912644215⟩
private def pick359 (s : State) : Option Offer :=
  if s.den=1113602286542480211918894330072553722309097157602447448988072090859916465 then some ⟨4194271,120495429,120495429,5648054365961690770251120603617,[(31,39627077483832713677535777643613),(4583,36254313151956322898025130391966),(9343,5648054365961690770251120603617),(26407,50336206021536738157749478887767),(131071,44120305593775689419376657735343),(524221,5648054365961690770251120603617),(1048573,5648054365961690770251120603617)]⟩ else none
private def state360 : State := ⟨52813,[31,73,4583,16381,52813],0,20819169085393024232891070411240705355019358044160,10414801060148804171664835470539067471928238071265⟩
private def state361 : State := ⟨8191,[31,73,3301,4583,8191],0,911196196707726149821791989913354240,455880131545861245883088767838715215⟩
private def pick361 (s : State) : Option Offer :=
  if s.den=40936201705128465750932530804967338418756333097665 then some ⟨131071,957761,524286,710578874940488208359652580198543,[(31,2679916258483468899101197932126547),(3301,710578874940488208359652580198543),(8191,2596485192636209709384415760037910),(9343,710578874940488208359652580198543),(73327,710578874940488208359652580198543),(131071,710578874940488208359652580198543)]⟩ else none
private def state362 : State := ⟨1048573,[31,191,6143,9343,16381,26407,131071,1048573],0,355739989517622016917032978991081729993101795396752756945075568640,177951445649415762567967956247342860651749814816915800389659803015⟩
private def pick362 (s : State) : Option Offer :=
  if s.den=177951445649415762567967956247342860651749814816915800389659803015 then some ⟨4194271,118335353,118335353,5751153113489904635064968411119,[(31,43639566141575067372943762731402),(191,5751153113489904635064968411119),(6143,27047617235871534684335614133289),(9343,5751153113489904635064968411119),(16381,28208003881240067146626115345350),(26407,50336206021536738157749478887767),(131071,40107816936033335723968672647553),(1048573,5751153113489904635064968411119)]⟩ else 
  if s.den=746376587895420699881713527817498987488675347541960251016138811651527065 then some ⟨4194271,548415349,548415349,1240965875741521098321318528347,[(31,12105997689839645841020346536934),(191,2265768833186430018542011518052),(6143,27047617235871534684335614133289),(9343,2222967737324038713518532064384),(16381,29775037872846819466672859587611),(26407,50336206021536738157749478887767),(1048573,1240965875741521098321318528347),(4194271,20282570392060316055143472046468)]⟩ else none
private def state363 : State := ⟨131071,[31,191,6143,9343,16381,26407,131071],0,647088505573444921715445546735484356214048779109662720,323693337470298976215608981810337919520960986276478765⟩
private def pick363 (s : State) : Option Offer :=
  if s.den=266884317151396015465517788241987075826829720992039186688367651885 then some ⟨1572607,241488889,241488889,2818203092738883431306643739057,[(31,44818868126077423363040211064159),(191,2818203092738883431306643739057),(9343,2818203092738883431306643739057),(16381,25849399912235355166433218679836),(26407,50336206021536738157749478887767),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1572607,2818203092738883431306643739057)]⟩ else none
private def state364 : State := ⟨16381,[31,191,3301,6143,9343,16381],0,186946891307814898173239345006091738776862720,93520771775428369499505095429367324536112245⟩
private def state365 : State := ⟨1048447,[191,9343,24571,52813,131071,253951,1048447],0,13648498130394478923570123534611586949795895648246633753467340225249280,6827369830330142784717051912803885470218795250926964019759570846240015⟩
private def state366 : State := ⟨260046847,[191,9343,52813,786271,2096893,16777183,33554167,260046847],0,28525033263305241480415768644626858445493090002871728199253097274256666633899938470352364140507464836099835166720,14269038242581385524350988790491824247537494849120911163347826894180013750610491647889701026612958336652195484405⟩
private def pick366 (s : State) : Option Offer :=
  if s.den=14269038242581385524350988790491824247537494849120911163347826894180013750610491647889701026612958336652195484405 then some ⟨645586111,10129084389,2147483646,67189166138348867391073052582,[(191,131772648473765402349185530548),(9343,67189166138348867391073052582),(52813,393258997938801713593910132806),(786271,422636723672830542761592812130),(2096893,67189166138348867391073052582),(16777183,67189166138348867391073052582),(33554167,633830307042730286126058675436),(260046847,67189166138348867391073052582)]⟩ else none
private def state367 : State := ⟨33554167,[31,191,9343,52813,786271,2096893,16777183,33554167],0,109691901604226487222855201246764807722234302962486698547690519495382103742706923601521077234927549808640,54871029613296505472919611251782738390738861175736197883406088342920818996165301123184550769088764751115⟩
private def pick367 (s : State) : Option Offer :=
  if s.den=16798843797585864871461626949340096645161432370351090054614362033048920712001438482086448509572269741866098086645 then some ⟨645586111,4718565873,2147483646,144231266905930281356644147218,[(31,144231266905930281356644147218),(191,144231266905930281356644147218),(52813,393258997938801713593910132806),(786271,422636723672830542761592812130),(2096893,144231266905930281356644147218),(16777183,144231266905930281356644147218),(33554167,633830307042730286126058675436),(306151423,144231266905930281356644147218)]⟩ else 
  if s.den=28534552064059679400858946481433335238005414150449643614969404731899673354096040602322958786345467332855662101245 then some ⟨520029463,3665785641,2147483646,185653172468705440850066665113,[(191,423287682384692688695356444478),(9343,185653172468705440850066665113),(52813,630893507854788961439199912171),(786271,422636723672830542761592812130),(16777183,185653172468705440850066665113),(33554167,633830307042730286126058675436),(520029463,185653172468705440850066665113)]⟩ else none
private def state368 : State := ⟨4194271,[31,191,9343,52813,524287,786271,2096893,4194271],0,194853864366603384377478026477956356919678869897904062700317573989120937194940166538526720,97471490251211663414595628031314101090726868725419429623963584285062614554182746835485715⟩
private def pick368 (s : State) : Option Offer :=
  if s.den=79718769453692541355437881021171457155982712562126484591758293472684533160995533805360155467924599176845 then some ⟨161396527,1711617079,1711617079,397615063668032566369799126586,[(191,527090595119740825067278178324),(9343,2222967737324038713518532064384),(52813,527090595119740825067278178324),(2096893,397615063668032566369799126586),(4194271,397615063668032566369799126586),(16777183,397615063668032566369799126586),(48748801,1745080708067154162060974430391)]⟩ else none
private def state369 : State := ⟨524287,[31,191,8191,9343,24571,52813,131071,524287],0,26875481213437405578054047389959056064279629586065417498882211840,13443925875766730770158306750473412114331028943579772061331774065⟩
private def state370 : State := ⟨253951,[191,8191,9343,24571,52813,253951],0,99318017675466486563643869052974073647578777929309361274880,49682144595389209796698055460443749045973674969175493150095⟩
private def state371 : State := ⟨131071,[191,8191,9343,24571,26407,63487,131071],0,61621024788686443589152162326804529959553553890779133378560,30824851113147408575289788662360559381944213606320734478005⟩
private def state372 : State := ⟨26407,[31,191,8191,9343,24571,26407],0,7405038897631442785882200243829302484897061928960,3704329150304986916631376256180096240448454096565⟩
private def pick372 (s : State) : Option Offer :=
  if s.den=3704329150304986916631376256180096240448454096565 then some ⟨131071,2030917,524286,335102189721134308751538942686253,[(31,2679916258483468899101197932126547),(191,335102189721134308751538942686253),(8191,2596485192636209709384415760037910),(9343,335102189721134308751538942686253),(24571,865561109850149346823291254738877),(26407,335102189721134308751538942686253)]⟩ else 
  if s.den=485530126059624940149791117273781394331819326890871115 then some ⟨253951,3014613,524286,225755257421724422646206731963120,[(31,225755257421724422646206731963120),(191,225755257421724422646206731963120),(8191,2596485192636209709384415760037910),(9343,225755257421724422646206731963120),(24571,865561109850149346823291254738877),(26407,225755257421724422646206731963120),(131071,225755257421724422646206731963120)]⟩ else 
  if s.den=123300861042967813175979604022794058871959849883263610525365 then some ⟨262111,3609745,524286,188535404534635251777272138298838,[(191,188535404534635251777272138298838),(8191,649117583396643152748686355676436),(9343,188535404534635251777272138298838),(24571,865561109850149346823291254738877),(26407,188535404534635251777272138298838),(131071,188535404534635251777272138298838),(253951,1339958129241734449550598966063274)]⟩ else none
private def state373 : State := ⟨8191,[31,73,191,3301,6143,8191],0,1221289143231297876200935860826275840,611056436414188442823437552003759015⟩
private def state374 : State := ⟨3301,[31,73,191,3301],1,24264835183447557214914478080,12144059370065894473010463655⟩
private def pick374 (s : State) : Option Offer :=
  if s.den=99471990300209741628428707798105 then some ⟨13577,84255,84255,12741006739933152567245594663068755,[(31,10719918310208186480905226583239399),(73,11538862465984682856470039117292873),(191,9279584590153762297883136281204479),(3301,25773109666056082970792593155477408),(8191,41548518549565135954013993581412481)]⟩ else none
private def state375 : State := ⟨16381,[127,3967,4583,7591,16381],0,136185106229524115659910206912040992285655040,68125035690282058460883714419229215547200255⟩
private def pick375 (s : State) : Option Offer :=
  if s.den=2274344923301979593867100299987560376179970450880606177228635 then some ⟨2217240,70951725,70951725,9591940630645370876137954572120,[(127,27818396118361156872972186056972),(3967,21106858522690115999044690393653),(4583,36254313151956322898025130391966),(16381,20286125313283573620623992977273),(60727,16303478226316411750065450235439),(1048573,9591940630645370876137954572120)]⟩ else none
private def state376 : State := ⟨7591,[127,3967,4583,7591],0,1014781984817708797759210272231260160,507726003409949837449015034198648405⟩
private def state377 : State := ⟨13631383,[73,127,4583,16381,63463,524287,13631383],0,8460827641807528442398032234016264257619736827599670447551943802880,4232348548766862509848005007011034553770555134260818955357199200645⟩
private def state378 : State := ⟨67108351,[13,73,127,63463,16777183,18771967,33548287,67108351],0,440097300928159338145933910580545965944959752763629076903211956782588446196233800609955840,220149268472867976758731688755704670622046557267104381523882141540085683871041280926785955⟩
private def state379 : State := ⟨18771967,[13,73,127,16381,63463,131071,16777183,18771967],0,195479747156097528770050307629512210127523722063521398849790474031296675840,97784569846164230761310495623826018429620635089679219540215244572100727715⟩
private def pick379 (s : State) : Option Offer :=
  if s.den=251153747900608187549200451712360939320836625528889243658381611330943806483087854198348195 then some ⟨536866807,8184001217,2147483646,83157946314596317456382071169,[(13,523603890876991003407892078416),(127,262631250027282739341013868675),(16381,83157946314596317456382071169),(63463,83157946314596317456382071169),(16777183,149452739571546722653570729615),(18771967,1132947229417559481382978169040),(38273023,263240233254697717600250671875),(67108351,83157946314596317456382071169)]⟩ else none
private def state380 : State := ⟨16777183,[13,73,127,4583,16381,63463,131071,16777183],0,10413385914364307928185809161272393503308961642355313989976462458880,5209074245984143843919526154282394510368606288817747204659759127645⟩
private def state381 : State := ⟨524287,[13,73,127,4583,16381,63463,131071,524287],0,620687352201913499201404071223895112750087359258580819640320,310485630751249708840842121963049131094809318633393174805315⟩
private def pick381 (s : State) : Option Offer :=
  if s.den=310485630751249708840842121963049131094809318633393174805315 then some ⟨33548287,488758029,488758029,1392436939060241866485530849180,[(13,6240741530962723849848572240983),(73,17781839485836183171706410193153),(127,4696114505660771117823712957445),(4583,1392436939060241866485530849180),(16381,5526814483749235676386372763442),(63463,1392436939060241866485530849180),(131071,10141282475904666512092000695347),(524287,1392436939060241866485530849180)]⟩ else none
private def state382 : State := ⟨4194271,[13,73,127,16381,73327,1015423,1048573,4194271],0,3202715742437107399177407983913474361703082721823476658580110902719510824878080,1602090258377645962800464632640829777360509313234971573836056188869853596077215⟩
private def state383 : State := ⟨524287,[13,73,127,7933,16381,73327,131071,524287],0,717158738217917450356746466259702836690697180759378771312640,358744147709640064292145506471243143812758345924882550918635⟩
private def pick383 (s : State) : Option Offer :=
  if s.den=3102897444960179443395986284361635602302318144553521479270906346230407600000695 then some ⟨13631383,360796445,360796445,1886284477780475156640607184651,[(13,6240741530962723849848572240983),(73,17781839485836183171706410193153),(127,7622013302796292766505973652638),(16381,20286125313283573620623992977273),(73327,1886284477780475156640607184651),(131071,12820257503680071515696723222805),(1048573,1886284477780475156640607184651),(8123383,1886284477780475156640607184651)]⟩ else none
private def state384 : State := ⟨1015423,[13,4583,16381,74167,131071,524287,1015423],0,736562232609784326540315794472541643559175668183846755697332060160,368450047221153644333698958299449944615800591932717563374054204205⟩
private def pick384 (s : State) : Option Offer :=
  if s.den=1620443059079123216864484574700620809490322721980963856651694183041859501415015 then some ⟨8123383,828009685,828009685,821928470367924412534799293880,[(13,6240741530962723849848572240983),(4583,36254313151956322898025130391966),(16381,20286125313283573620623992977273),(74167,1120130920895097619772171364552),(1015423,821928470367924412534799293880),(1048573,821928470367924412534799293880),(4194271,20282570392060316055143472046468)]⟩ else none
private def state385 : State := ⟨16381,[13,73,127,4583,7933,16381],0,142319893680854100849015751006339993782190080,71194296947833957287602490645204237509674565⟩
private def state386 : State := ⟨524221,[13,18541,63463,131071,293311,524221],0,54003836263446393565068684852202148340712027941941532333446028979077120,27014266047342077961807082756726255714589607031138786549744461292270745⟩
private def state387 : State := ⟨293311,[13,18541,63463,131071,262111,293311],0,103017111573811083024117043642201487806143252175493459514186792960,51532208834331470814421937993186567715886252231670968064508024845⟩
private def pick387 (s : State) : Option Offer :=
  if s.den=1813111091855259919665102495820711681396889525148524893064661533189077331210765 then some ⟨109051903,6056218285,2147483646,112374538336488795652244099201,[(13,390047083381711723019417842744),(18541,4480704969013502703848234983239),(63463,112374538336488795652244099201),(262111,112374538336488795652244099201),(293311,4531804171978807203603078982224),(524287,390047083381711723019417842744),(67108351,1267660295320767004035539524237)]⟩ else none
private def state388 : State := ⟨262111,[13,4583,18541,63463,131071,262111],0,351220241837398684759290597187300512103641351787494066094080,175691361163854989463136186481879533041332415871450331097395⟩
private def state389 : State := ⟨63463,[13,4583,8191,18541,63463],0,10223102308702203551262339781506902236425061662720,5113974372355922399336592990172975775071299587795⟩
private def pick389 (s : State) : Option Offer :=
  if s.den=351426291420482318028084596991447038619672765812938334293715 then some ⟨524287,4948417,4948417,137531807412729551071938604782810,[(13,143664262251789795985260243027504),(4583,137531807412729551071938604782810),(8191,655250038235703397662007993921130),(18541,286765355905741304073302647455653),(63463,137531807412729551071938604782810),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=108070977924091463854790887825098908587202455819660147410814185359163155 then some ⟨1048573,24725769,24725769,27524512335364652437169869817337,[(13,27524512335364652437169869817337),(18541,286765355905741304073302647455653),(63463,27524512335364652437169869817337),(131071,162260592151167408613834878265715),(293311,27524512335364652437169869817337),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else none
private def state390 : State := ⟨73327,[13,7933,8191,18541,73327],0,11812045350001814918803807694099617534233217597440,5908835050371755539072441488590419530413834594555⟩
private def pick390 (s : State) : Option Offer :=
  if s.den=406048180372653466335429450917729023224000518392848261802235 then some ⟨524287,3831959,3831959,177602300505270783671419557167375,[(13,177602300505270783671419557167375),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(73327,177602300505270783671419557167375),(131071,177602300505270783671419557167375),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=58502698826969999722265926311929754255347631768338733722502567366268963057805 then some ⟨1048573,13243665,13243665,51387945394411360218394924279914,[(13,103111931762889799802605902753946),(7933,103111931762889799802605902753946),(18541,286765355905741304073302647455653),(73327,51387945394411360218394924279914),(131071,162260592151167408613834878265715),(524221,51387945394411360218394924279914),(1048573,51387945394411360218394924279914)]⟩ else 
  if s.den=59404985950978358027982433693438646855227858293101822012704724462758929275045526515 then some ⟨1048573,124605385,124605385,5461760210779629844462574509630,[(13,23012889309929555883461121719443),(18541,286765355905741304073302647455653),(73327,5461760210779629844462574509630),(131071,162260592151167408613834878265715),(524221,5461760210779629844462574509630),(1015423,83778496916909352154896718492808),(1048573,5461760210779629844462574509630)]⟩ else none
private def state391 : State := ⟨63463,[127,4583,8191,60733,63463],0,1016890537702973882994742711908097336132474461141073920,508688614299548368623118428133636183667302457163220445⟩
private def state392 : State := ⟨30367,[127,4583,7933,8191,30367],0,263824351806872014075382146658560183810129920,131979562628342212377304488945907885993302455⟩
private def state393 : State := ⟨8191,[13,73,127,4583,7933,8191],0,8687577443587724383409580698714442301440,4346150842307182546096238974739285605865⟩
private def state394 : State := ⟨16381,[13,127,3967,4583,9343,16381],0,167612438436337373119889485430204298197729280,83848268799144417362671129471592485951454615⟩
private def state395 : State := ⟨4583,[13,73,127,3967,4583],0,133664644997063856396102512148480,66885259308384908108156373889955⟩
private def state396 : State := ⟨524287,[127,191,6143,7591,7933,8191,131071,524287],0,6074930733028731622595246233336181507550527959313940480,3038856181969100988899089743296261127838961940422365655⟩
private def state397 : State := ⟨1048447,[127,191,6143,7591,131071,1015423,1048447],0,12335754916012898654285496619716784544499118407044883724369920,6170701455155420157509675439901105835168967774512924747956265⟩
private def pick397 (s : State) : Option Offer :=
  if s.den=12939300686405214440340935862200549518024962343601730313516256384645 then some ⟨25161727,549445389,549445389,1238639448918693040350092399927,[(127,7642107991227127061660111308556),(191,4630803707140546888483930812045),(6143,8647067110642151126563962913470),(7591,2703470068069544462837875054126),(131071,12800162815249237220542585566887),(1015423,1319346093544269295877683213015),(2096893,1238639448918693040350092399927)]⟩ else none
private def state398 : State := ⟨524287,[6143,7933,8191,242911,388111,524287],0,4369557359605752597968368405908333651969945752260207139880960,2185781107384814272647939054432082868945378237416130656830905⟩
private def state399 : State := ⟨388111,[6143,7933,8191,242911,388111],0,8334269255839829631745087444130580238284961227913297920,4169054558638330289799173075876538744896169917270751815⟩
private def state400 : State := ⟨242911,[127,191,6143,7933,8191,242911],0,21473876756812027537785709908816476270470795100160,10741912902850808891783982097586872685639340078665⟩
private def pick400 (s : State) : Option Offer :=
  if s.den=10741912902850808891783982097586872685639340078665 then some ⟨524287,31687261,31687261,21477550042645747353384352622448,[(127,106257390020366709718499399841415),(191,21477550042645747353384352622448),(6143,432762391750938840960004740452178),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(242911,21477550042645747353384352622448)]⟩ else none
private def state401 : State := ⟨388111,[6143,7591,7933,262111,388111],0,8993017978472407392125413154376706986140444923967569920,4498582029711504998083870446752413217036198414998719815⟩
private def state402 : State := ⟨524287,[6143,7591,7933,8191,388111,524287],0,17988231786020256710118760727787567728107074793588654080,8998279647215705639711413046062479134108287551474122855⟩
private def state403 : State := ⟨8191,[127,191,6143,7591,7933,8191],0,88401877045234601574997159089779328606535680,44221599280604043834095541567021965599085015⟩
private def pick403 (s : State) : Option Offer :=
  if s.den=17162889118394516056494654733118462090626484256665 then some ⟨776221,3684525,3684525,184708947243369749676484544103660,[(6143,432762391750938840960004740452178),(7591,184708947243369749676484544103660),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(388111,219191536772002877698810589137101)]⟩ else 
  if s.den=23184809622030052329646449201549245278047485259305 then some ⟨524287,26122993,26122993,26052326157338744719134948084377,[(127,108544778077713208401374697572379),(191,26052326157338744719134948084377),(6143,432762391750938840960004740452178),(7591,26052326157338744719134948084377),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13322194954369309647888337391595945762448180236192762965 then some ⟨776221,8873297,8873297,76698067679001044023067098381080,[(6143,432762391750938840960004740452178),(7591,76698067679001044023067098381080),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(776221,76698067679001044023067098381080)]⟩ else none
private def state404 : State := ⟨4194271,[127,191,3967,16381,24571,121453,524287,4194271],0,9534851964485024563614239003041118815729962685128677534655140521195151032320,4769605903405254910120904776899307742957523444640550473988750130899935164785⟩
private def state405 : State := ⟨524287,[127,191,3967,16381,24571,121453,131071,524287],0,2273303201243272864424204964065544346129665096857971427378849183170560,1137171609418002534915103191209940355059919457908311235489731143004335⟩
private def state406 : State := ⟨121453,[127,191,3967,16381,24571,121453],0,33080915472867096314791778627339871980506942736362855464960,16548182675883476902303553767918989537880174081093236551855⟩
private def state407 : State := ⟨131071,[127,191,16381,24571,60727,126943,131071],0,4531978095698895371903729999163142055377928577513651731504824320,2267030850545690393093556939085295584360579900503975734197909355⟩
private def pick407 (s : State) : Option Offer :=
  if s.den=1188574803540048379123841686922212366037655354295527925755419302004885 then some ⟨6241033,66621233,66621233,10215432876210455710520236316604,[(127,22063788435852647526809374206764),(191,10215432876210455710520236316604),(16381,20286125313283573620623992977273),(24571,10215432876210455710520236316604),(60727,22058085908824921096228262085646),(126943,41884252283159413405867694223424),(131071,10221135403238182141101348437722),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=76895074574697162964049857589888062660648047979859510723817640748729645797867129595 then some ⟨16248703,242295629,242295629,2808819691261854859654728706904,[(191,2808819691261854859654728706904),(16381,20286125313283573620623992977273),(24571,2808819691261854859654728706904),(126943,2808819691261854859654728706904),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(15424657,2808819691261854859654728706904)]⟩ else none
private def state408 : State := ⟨60727,[127,191,3967,16381,24571,60727],0,272374030273742291853638238570486537952697669375754240,136251740804125685675146383933859102186690934609217035⟩
private def pick408 (s : State) : Option Offer :=
  if s.den=136251740804125685675146383933859102186690934609217035 then some ⟨131071,3552689,524286,191563273295770310017777862026070,[(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(3967,335071667420876414343912425305838),(16381,191563273295770310017777862026070),(24571,865561109850149346823291254738877),(60727,191563273295770310017777862026070)]⟩ else 
  if s.den=2857235066921944679428469442183411115845641819806870854047108044427685812795 then some ⟨786271,46657165,46657165,14586499926471677542489973723512,[(3967,335071667420876414343912425305838),(16381,20286125313283573620623992977273),(60727,14586499926471677542489973723512),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(524287,649039583206376793321535588270083),(786271,14586499926471677542489973723512)]⟩ else none
private def state409 : State := ⟨8191,[127,191,3967,6143,7591,8191],0,11142157429447265134232059376075035115520,5574385387697471805634128522251602873955⟩
private def pick409 (s : State) : Option Offer :=
  if s.den=294080918190221116589443109137531022160023836022933555 then some ⟨131071,2681377,524286,253811654922779201479966903148471,[(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(3967,335071667420876414343912425305838),(7591,2801715589485311131393311164067089),(16381,253811654922779201479966903148471),(24571,865561109850149346823291254738877),(131071,253811654922779201479966903148471)]⟩ else 
  if s.den=37331513997821239203213676603245600546059905816259254272365 then some ⟨242911,3794553,524286,179353071057876099484379112602601,[(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(7591,179353071057876099484379112602601),(16381,179353071057876099484379112602601),(24571,865561109850149346823291254738877),(126943,179353071057876099484379112602601),(131071,179353071057876099484379112602601)]⟩ else none
private def state410 : State := ⟨1015423,[127,6143,8191,9343,39727,131071,1015423],0,575297079467333327546949054905605139299067663471022534819840,287780380023307672064021978925312254791011816774804871738145⟩
private def state411 : State := ⟨131071,[127,6143,7933,8191,9343,39727,131071],0,566558481449456904255708999300395833956128339955548160,283409357502545906547342318349409314926894325591211615⟩
private def state412 : State := ⟨262111,[127,6143,7933,9343,39727,262111],0,1132978642957153687196902444645884344710607234515599360,566751684997824157220364858777929709430790934493809215⟩
private def state413 : State := ⟨33554167,[13,9343,63463,388111,524221,1048573,25161727,33554167],0,93960914328551869137926875127832089936439820853486619544917851995781615230787678230117962203229994352640,47001939847261536132941218196175849738883194305391177085494822314198414753158488272814989194670542761815⟩
private def pick413 (s : State) : Option Offer :=
  if s.den=1569225342869939370676245572255346150583600590052601768889410215933014675488407948569195127128350126204074143664273403735 then some ⟨306151423,9217498857,2147483646,73833991671725457847458370981,[(63463,73833991671725457847458370981),(388111,856216391141652227584947395387),(524221,73833991671725457847458370981),(1048573,316913557049165736464488099147),(25161727,73833991671725457847458370981),(33554167,633830307042730286126058675436),(109051903,73833991671725457847458370981),(306151423,73833991671725457847458370981)]⟩ else none
private def state414 : State := ⟨1048573,[13,6143,9343,63463,131071,388111,524221,1048573],0,26534059893433693763059037980617822930524703961131483441300165082226973159488225280,13273100629207564005771549147969560959554757352544036258418741370573151608731859585⟩
private def pick414 (s : State) : Option Offer :=
  if s.den=188007764993026330064522954089045290453185113114469949551119315952277118577839642648080314079473471422295 then some ⟨100646911,1571011073,1571011073,433201742201773091466140935892,[(13,6240741530962723849848572240983),(9343,2222967737324038713518532064384),(63463,433201742201773091466140935892),(388111,3424865590419485882852904942593),(524221,433201742201773091466140935892),(1048573,780094912509686902330477697412),(33554167,633830307042730286126058675436),(100646911,433201742201773091466140935892)]⟩ else none
private def state415 : State := ⟨524287,[13,6143,9343,63463,131071,388111,524221,524287],0,25304899695618710518341135657204758968393936871533609875221171879358989598720,12658251384698598958557534046718312372676730520949935062622002827245362610645⟩
private def state416 : State := ⟨524287,[13,6143,9343,63463,131071,262111,388111,524287],0,48271342476314825624146135906552489152294136590096580981380353894645760,24146784246908458376443397053376939063251435026353265250003343679946745⟩
private def pick416 (s : State) : Option Offer :=
  if s.den=24146784246908458376443397053376939063251435026353265250003343679946745 then some ⟨1048573,75227017,75227017,9046812714132702177021710363227,[(13,62142162735810448517124602737498),(6143,470488629585234744430081652409111),(9343,9046812714132702177021710363227),(63463,9046812714132702177021710363227),(131071,162260592151167408613834878265715),(262111,9046812714132702177021710363227),(388111,219191536772002877698810589137101),(524287,40564901414425672137713545389419)]⟩ else none
private def state417 : State := ⟨131071,[13,127,191,6143,8191,9343,63463,131071],0,905056067929629806979568967267426530562619033601966080,452740152923303316817629963234288100113411397412214935⟩
private def pick417 (s : State) : Option Offer :=
  if s.den=175713433491216173593407182660822788823116210861052150637785 then some ⟨524287,4039123,4039123,168493193656612320775264634145466,[(13,168493193656612320775264634145466),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9343,168493193656612320775264634145466),(63463,168493193656612320775264634145466),(131071,168493193656612320775264634145466),(388111,876767841387592340994497970760270)]⟩ else 
  if s.den=237365776555699926064364760534215205144160121315057931626345 then some ⟨524287,4591921,4591921,148209155567327253000813649638907,[(13,179849171990773181932638215638740),(127,179849171990773181932638215638740),(191,179849171990773181932638215638740),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9343,148209155567327253000813649638907),(63463,148209155567327253000813649638907),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=62216181058791063320656711748383681635540953558011149516512914295 then some ⟨524287,45778417,45778417,14866497761202116860588456233940,[(13,195191204481515620482895765664335),(127,159261769030486715186117495300237),(191,185094542460317210128901385951650),(6143,432762391750938840960004740452178),(9343,14866497761202116860588456233940),(63463,14866497761202116860588456233940),(131071,162260592151167408613834878265715),(262111,14866497761202116860588456233940),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=92124268904809254004766671575694797483705128843708448901432384295 then some ⟨776221,34258837,34258837,19865377620433435230937618076864,[(13,106106248633551740249737028296363),(6143,470215012144791753346314079826081),(8191,692808051853941453397531208652271),(9343,19865377620433435230937618076864),(63463,19865377620433435230937618076864),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=24143744522939914509719932111073347942399354782685695168146459529313835 then some ⟨776221,22569805,22569805,30153771104441395347755517376581,[(13,65011085837273873667478516035506),(6143,467619706483771319279727739111103),(9343,30153771104441395347755517376581),(63463,30153771104441395347755517376581),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(524221,30153771104441395347755517376581)]⟩ else 
  if s.den=32615028650820510005017982089449441970664914215134162810695916444639195 then some ⟨1261363,22801889,22801889,29846857593328207453634618380238,[(13,133832968320074594591882532154917),(127,109042423616979603383975030596835),(191,133832968320074594591882532154917),(6143,432762391750938840960004740452178),(9343,29846857593328207453634618380238),(63463,29846857593328207453634618380238),(131071,162260592151167408613834878265715),(524221,29846857593328207453634618380238),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=71508792133559943952833990577157391397599078816192215914718746769849195 then some ⟨1048447,6996421,6996421,97273267838209982922232555025425,[(13,98570834204158167454717034859928),(6143,434059958116887025492489220286681),(8191,97273267838209982922232555025425),(9343,97273267838209982922232555025425),(63463,97273267838209982922232555025425),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(776221,97273267838209982922232555025425)]⟩ else 
  if s.den=74973178586054522557516938918648935538638561387600280199139125894608078950165 then some ⟨1048573,8397323,8397323,81045439581385273250385773521340,[(13,90456920075745812618793644107885),(6143,442173872245299380328412611038723),(9343,81045439581385273250385773521340),(63463,81045439581385273250385773521340),(131071,162260592151167408613834878265715),(524287,81045439581385273250385773521340),(776221,81045439581385273250385773521340),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=78614850789514948881703209192744470284556852229880188609251910656686877169011364545 then some ⟨1048573,20998749,20998749,32409775165267079811599691717995,[(13,66139087867686715899400603206213),(6143,466491704453358477047805651940396),(9343,32409775165267079811599691717995),(63463,32409775165267079811599691717995),(131071,162260592151167408613834878265715),(776221,32409775165267079811599691717995),(1048447,324558791698321576374343177838218),(1048573,32409775165267079811599691717995)]⟩ else none
private def state418 : State := ⟨1048447,[6143,9931,63463,74167,131071,524287,1048447],0,39220465762005795819618735424073897436238985979453472047371537539399680,19619228681406849260954855987794649982265461018432903688244736310502885⟩
private def state419 : State := ⟨131071,[6143,8191,9931,63463,74167,131071],0,71350321379249348240686064426769387393536712168769396408320,35691628071606320135324960579003942146008471121053012996965⟩
private def state420 : State := ⟨131071,[73,127,6143,8191,9931,63463,131071],0,962009510560475518292067528135710648710181104637706240,481233271827178126866732651704989309881867557283603395⟩
private def pick420 (s : State) : Option Offer :=
  if s.den=37720256996820292288002311669771126042541117156917528332297030595 then some ⟨524287,8667581,8667581,78518416365751520167708754595260,[(127,122498370287270775129812662775634),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9931,535386199632366604304039924654638),(63463,78518416365751520167708754595260),(131071,162260592151167408613834878265715),(149503,78518416365751520167708754595260),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=5182917607243681620678550757810509578799131419118973395871698643057856795945 then some ⟨1271167,22811037,22811037,29834887990487978557342623873853,[(127,122498370287270775129812662775634),(6143,432762391750938840960004740452178),(9931,147302338637100606168671211322291),(63463,29834887990487978557342623873853),(131071,162260592151167408613834878265715),(149503,29834887990487978557342623873853),(524221,29834887990487978557342623873853),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=10367130397638265098192880490803763032328238719051391093888597864730917063785 then some ⟨1048573,17933261,17933261,37949859417195619186423998115209,[(127,122498370287270775129812662775634),(6143,432762391750938840960004740452178),(9931,535386199632366604304039924654638),(63463,37949859417195619186423998115209),(131071,162260592151167408613834878265715),(149503,37949859417195619186423998115209),(262111,37949859417195619186423998115209),(1048573,37949859417195619186423998115209)]⟩ else 
  if s.den=5434667464180328968039770003769639460570141629539839290629374661247106074094436485 then some ⟨1572607,15665383,15665383,43443861783773618999723735759512,[(127,122498370287270775129812662775634),(6143,109042423616979603383975030596835),(9931,147302338637100606168671211322291),(63463,43443861783773618999723735759512),(131071,162260592151167408613834878265715),(149503,43443861783773618999723735759512),(524221,43443861783773618999723735759512),(1048573,43443861783773618999723735759512)]⟩ else none
private def state421 : State := ⟨9931,[73,127,6143,7933,8191,9931],0,115649030929039786991948338261286655916769280,57853339804463016640284919418007527383021115⟩
private def pick421 (s : State) : Option Offer :=
  if s.den=142767329209193969411915050675467798490164439873377948021605 then some ⟨524287,3179327,3179327,214059369747709791074258550587448,[(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9931,535386199632366604304039924654638),(63463,214059369747709791074258550587448),(74167,214059369747709791074258550587448),(524287,649039583206376793321535588270083)]⟩ else none
private def state422 : State := ⟨303775741,[13,191,63463,131071,1048573,1572607,33548287,303775741],0,39373333615731167699997022875547632487449698758964800951863952385321003207675848842012276606275420160,19695668515747710693078387762200293462068303236836546794845165295205329577555779196267747302632403305⟩
private def state423 : State := ⟨33548287,[13,191,18541,63463,131071,1048573,1572607,33548287],0,853347653868916376949429959599732322113822599120740087630482968078392133406257315840,426868927312812912104593162023167625956000409366421365490745913483698505645255678755⟩
private def pick423 (s : State) : Option Offer :=
  if s.den=64836212565596904240876784700856983382581241853794200093302267000989159228339366296756880605 then some ⟨436206367,16399376737,2147483646,41499426762140181628217766022,[(13,152379154695007685338274687726),(191,106190930078094317522431633276),(63463,41499426762140181628217766022),(131071,97512328648854066503663857965),(1048573,316913557049165736464488099147),(1572607,107694232861368455200901804511),(33548287,41499426762140181628217766022),(151887871,41499426762140181628217766022)]⟩ else none
private def state424 : State := ⟨33548287,[13,191,6143,63463,131071,1048573,4746493,33548287],0,6112538083333269840669316395498124272685725917936586016593381905479791112024683246790901760,3057666559442617578159509006769113604076173329378018651192051608128873745031957890474613015⟩
private def pick424 (s : State) : Option Offer :=
  if s.den=307744694075897340996055646807989374458343854302483128542866462110753632346468157958346123880146665 then some ⟨607551103,7452267695,2147483646,91323173253490718428459408001,[(13,97512328648854066503663857965),(191,107447749152860552913518285874),(63463,91323173253490718428459408001),(131071,97512328648854066503663857965),(1048573,316913557049165736464488099147),(4746493,93836811403023189210632713197),(33548287,91323173253490718428459408001),(100646911,91323173253490718428459408001)]⟩ else none
private def state425 : State := ⟨4746493,[13,191,6143,16381,63463,131071,1048573,4746493],0,182201192601341381136030440524956870308426048981592921122931277610344561010823659520,91142255920328140097272597160299528976730565390060561100841053617100442267945242345⟩
private def pick425 (s : State) : Option Offer :=
  if s.den=2293296561631430411545326534328431986341083838900352351886182061505843859925299038833729815 then some ⟨607551103,7451426077,2147483646,91333487953741787744873472341,[(13,97512328648854066503663857965),(191,107442591802735018255311253704),(16381,91333487953741787744873472341),(63463,91333487953741787744873472341),(131071,97512328648854066503663857965),(1048573,316913557049165736464488099147),(4746493,93836811403023189210632713197),(25161727,91333487953741787744873472341)]⟩ else none
private def state426 : State := ⟨4194271,[6143,16381,18541,63463,1048573,2542591,4194271],0,172491787585409310474695244278371616228424007949162914413170378913526829422781399040,86285333421385715465103151653079239698585437529480180815317688693094825170425483395⟩
private def pick426 (s : State) : Option Offer :=
  if s.den=133585594304789870169531684990410686838721864096680818253058444766475743246320289412217788155277892671117615 then some ⟨303775741,37511771689,2147483646,18142697697252369490095965776,[(6143,18142697697252369490095965776),(16381,18142697697252369490095965776),(63463,18142697697252369490095965776),(1048573,316913557049165736464488099147),(2542591,18142697697252369490095965776),(33554167,633830307042730286126058675436),(303775741,280044059871935694936968569825)]⟩ else none
private def state427 : State := ⟨1048573,[13,191,6143,16381,18541,63463,131071,1048573],0,16174659821917738019218535997345568195883121823878721005415167908904960,8091033300190765386337493738227280552060172746840116894742425662812195⟩
private def pick427 (s : State) : Option Offer :=
  if s.den=8091033300190765386337493738227280552060172746840116894742425662812195 then some ⟨4194271,59070571,59070571,11521214749081686156830094208224,[(13,24963159782400527214582835946625),(191,11521214749081686156830094208224),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(18541,71691293664259303646875137850513),(63463,11521214749081686156830094208224),(131071,24963159782400527214582835946625),(1048573,11521214749081686156830094208224)]⟩ else 
  if s.den=19202020506577833380829298001766678888335148790920066900096777476992053347165 then some ⟨13631383,312753125,312753125,2176044552206718723999158169447,[(13,8587639999919869854725169680530),(191,4612667302143576023418608957599),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63463,2176044552206718723999158169447),(131071,10141282475904666512092000695347),(1048573,2176044552206718723999158169447),(2373247,2176044552206718723999158169447)]⟩ else 
  if s.den=33935986331024421727719146198928274228369972807061843928228208427188967934845 then some ⟨9492991,91171029,91171029,7464703879144294038040847546687,[(13,7464703879144294038040847546687),(191,7464703879144294038040847546687),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(18541,7464703879144294038040847546687),(63463,7464703879144294038040847546687),(1048573,7464703879144294038040847546687),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=322154012816537856241442305394110316895448096527682820854075028545429027904772171395 then some ⟨9492991,119977791,119977791,5672422605629377914840499229258,[(13,7452088742438887222625673776795),(191,6883769817105541287617600765070),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63463,5672422605629377914840499229258),(1048573,5672422605629377914840499229258),(4194271,20282570392060316055143472046468),(9492991,5672422605629377914840499229258)]⟩ else 
  if s.den=346831001055907565126275885035314880740677397522650093919356859176092199402126949795 then some ⟨607551487,15709138117,2147483646,43322856338336497861396275536,[(191,106190930078094317522431633276),(18541,280044057106302832863506574356),(63463,43322856338336497861396275536),(131071,43322856338336497861396275536),(1048573,316913557049165736464488099147),(1572607,52827406815214836366290974750),(27257983,43322856338336497861396275536)]⟩ else 
  if s.den=2306623679832817316052532170687765416811217787480653103597314470292027785374956405297839891810648628285909988418918065 then some ⟨536866807,7325694577,2147483646,92901052137581755877610513555,[(191,106190930078094317522431633276),(16381,92901052137581755877610513555),(63463,92901052137581755877610513555),(1048573,316913557049165736464488099147),(1572607,92901052137581755877610513555),(109051903,92901052137581755877610513555),(303775741,280044059871935694936968569825),(536866807,92901052137581755877610513555)]⟩ else none
private def state428 : State := ⟨2373247,[13,191,16381,63463,131071,524287,1572607,2373247],0,57570456717509409386335853470114585712381230973547774754923292236721799823360,28798406847008121341600269931291661702664548233306058469520474909958621896735⟩
private def pick428 (s : State) : Option Offer :=
  if s.den=120788322684607600107555105764988609221296537383056835163014111821067059021440605185 then some ⟨4746493,238690281,238690281,2851246104326622862900518412242,[(13,6240741530962723849848572240983),(191,2851246104326622862900518412242),(16381,20286125313283573620623992977273),(63463,2851246104326622862900518412242),(524287,40564901414425672137713545389419),(1572607,2851246104326622862900518412242),(2373247,2851246104326622862900518412242),(4194271,20282570392060316055143472046468)]⟩ else none
private def state429 : State := ⟨524287,[13,191,6143,16381,18541,63463,131071,524287],0,15425387070361975424928079465393542273490589909609356140258263040,7716232727898549158081977829132812452790766829624753731731053215⟩
private def pick429 (s : State) : Option Offer :=
  if s.den=926945277433882250556712746983689436091490827455437842826456562611527504636247029833351165 then some ⟨4746493,588447505,588447505,1156542814880108850026901235419,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63463,1156542814880108850026901235419),(524287,40564901414425672137713545389419),(2542591,1156542814880108850026901235419),(4194271,20282570392060316055143472046468),(4746493,1156542814880108850026901235419)]⟩ else none
private def state430 : State := ⟨524287,[7933,16381,24571,30367,388111,524287],0,28963823650999368999148670422790234972283602556909142418946785280,14488573432065706032931428219414665237298781006889671326121162385⟩
private def state431 : State := ⟨39727,[73,127,7933,16381,24571,39727],0,186212751596901624048870176515937166351596217937428480,93150344638710681878357797701443596863841640141042705⟩
private def pick431 (s : State) : Option Offer :=
  if s.den=93150344638710681878357797701443596863841640141042705 then some ⟨149503,4269909,524286,159386238405051940668231855728902,[(73,293798710189583344957568024817278),(127,159386238405051940668231855728902),(7933,670228470371802981348394278303540),(16381,159386238405051940668231855728902),(24571,865561109850149346823291254738877),(39727,159386238405051940668231855728902)]⟩ else none
private def state432 : State := ⟨67108351,[13,191,63463,74167,786271,16777183,33548287,67108351],0,45027245778376294994515752368221848777150415930381598881190726508893161450553329910204672728104960,22523917346509852204713925457756934856746635403155441661884996350137698853561538582409984866220255⟩
private def state433 : State := ⟨786271,[13,191,16381,63463,74167,131071,524287,786271],0,1192090916757055055376983994605018510951168378737529641658368795463846461440,596318065102261016155105548483434291936626189226549219271765687413437467905⟩
private def pick433 (s : State) : Option Offer :=
  if s.den=272701945466685458975335706274195321590335188433951872042140356510122273052654672864390505 then some ⟨607576063,4307175021,2147483646,158007215988141970357779249126,[(191,375331826489263833374245417292),(63463,158007215988141970357779249126),(74167,375331826489263833374245417292),(524287,158007215988141970357779249126),(786271,422636723672830542761592812130),(13631383,390049343433031298640522556104),(33548287,158007215988141970357779249126)]⟩ else none
private def state434 : State := ⟨131071,[13,73,127,191,16381,24571,63463,131071],0,38989716997058600147192257132775561166800828778688051937280,19504099624424175944479629008457775824049118025677432176295⟩
private def pick434 (s : State) : Option Offer :=
  if s.den=19504099624424175944479629008457775824049118025677432176295 then some ⟨388111,2384709,524286,285386910454012177975069165614562,[(13,285386910454012177975069165614562),(73,381332848009120259386310984963040),(127,285386910454012177975069165614562),(191,381332848009120259386310984963040),(16381,285386910454012177975069165614562),(24571,865561109850149346823291254738877),(63463,285386910454012177975069165614562),(131071,285386910454012177975069165614562)]⟩ else none
private def state435 : State := ⟨24571,[13,73,127,191,7933,16381,24571],0,4687191693437918446659035856724153401922981724160,2344761613983202403361889840698859638629688628415⟩
private def pick435 (s : State) : Option Offer :=
  if s.den=22246884559897212779543438103405504337517950516840896480935 then some ⟨149503,4064549,524286,167439175623636700388345475688333,[(13,179849171990773181932638215638740),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(16381,167439175623636700388345475688333),(24571,865561109850149346823291254738877),(63463,167439175623636700388345475688333),(149503,167439175623636700388345475688333)]⟩ else 
  if s.den=3335499399028843766904678113660294809092471714731626818218675130910803869548669565 then some ⟨5228638,1254873529,1254873529,542337309787874987461584437378,[(13,6240741530962723849848572240983),(191,5716412616990497760587124628904),(16381,20286125313283573620623992977273),(24571,542337309787874987461584437378),(63463,542337309787874987461584437378),(74167,6294206228097720392897711556078),(1048573,780094912509686902330477697412),(4194271,20282570392060316055143472046468)]⟩ else none
private def state436 : State := ⟨30367,[127,191,6143,7933,16381,30367],0,5792798199020132972006413840835059844929070039040,2897862355289890821818017532558799830949808903955⟩
private def pick436 (s : State) : Option Offer :=
  if s.den=312358558765144023533365572122776532936707606938367392538957806607416976449065795 then some ⟨1048573,81870169,81870169,8312731513255785839733019420829,[(6143,432762391750938840960004740452178),(16381,20286125313283573620623992977273),(60733,8312731513255785839733019420829),(63463,8312731513255785839733019420829),(131071,162260592151167408613834878265715),(388111,219191536772002877698810589137101),(1048573,8312731513255785839733019420829)]⟩ else none
private def state437 : State := ⟨16381,[13,73,127,191,6143,7933,16381],0,190753365352348951923288127003261981194977280,95428009197151210913755640417519011787460365⟩
private def pick437 (s : State) : Option Offer :=
  if s.den=14717574015565041967628374972358293172996406223356203246945 then some ⟨524287,61048393,61048393,11147954932112249489134778942724,[(13,140740570745218733454606560656867),(191,126925365894930455729158503652966),(6143,432762391750938840960004740452178),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(63463,11147954932112249489134778942724),(131071,162260592151167408613834878265715)]⟩ else none
private def state438 : State := ⟨63463,[8191,18541,24571,39727,63463],0,13376007819602317695389846611744517418166992884910595768320,6691104423821149039193027409485429618963630817126700731815⟩
private def state439 : State := ⟨8191,[13,73,127,191,6143,7933,8191],0,11644082856327002314936401355345011671040,5825530138401270429995460620079299907665⟩
private def pick439 (s : State) : Option Offer :=
  if s.den=3454159599936700847766706313633741255605064410985 then some ⟨262111,3765953,524286,180715142712051086916578410528102,[(13,180715142712051086916578410528102),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9343,180715142712051086916578410528102),(63463,180715142712051086916578410528102)]⟩ else 
  if s.den=7133922961777781019139182881904229237719795745745 then some ⟨131071,2936197,524286,231784425173745810286826536115778,[(13,231784425173745810286826536115778),(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(6143,432762391750938840960004740452178),(7933,670228470371802981348394278303540),(8191,2596485192636209709384415760037910),(9343,231784425173745810286826536115778),(131071,231784425173745810286826536115778)]⟩ else 
  if s.den=105433156702663741695051091336454778673615032650941505 then some ⟨131071,2533953,524286,268578278224527813628251674306326,[(7933,670228470371802981348394278303540),(8191,2596485192636209709384415760037910),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(39727,268578278224527813628251674306326)]⟩ else 
  if s.den=905373226899008595908979158572853554247899037827689335 then some ⟨388111,4704785,524286,144653737384785261585120088349104,[(13,179849171990773181932638215638740),(127,179849171990773181932638215638740),(191,179849171990773181932638215638740),(6143,432762391750938840960004740452178),(9343,144653737384785261585120088349104),(63463,144653737384785261585120088349104),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=1133643916785080496112690542228691026200125468496002655 then some ⟨524287,27702613,27702613,24566806526224689596131210253110,[(127,107802018262156180839872828656746),(6143,432762391750938840960004740452178),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(9343,24566806526224689596131210253110),(39727,24566806526224689596131210253110),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=22075911796376817421805555304670998202411006490085176117495 then some ⟨131071,3014469,524286,225766041661691305144205899899298,[(13,225766041661691305144205899899298),(191,225766041661691305144205899899298),(8191,2596485192636209709384415760037910),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(63463,225766041661691305144205899899298),(131071,225766041661691305144205899899298)]⟩ else 
  if s.den=2195897781928972019740851052888432783837190489458436433619249145 then some ⟨131071,1266607,524286,537313258052321617460466596871435,[(127,876767841387592340994497970760270),(191,876767841387592340994497970760270),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(60733,537313258052321617460466596871435),(63463,537313258052321617460466596871435),(131071,537313258052321617460466596871435)]⟩ else 
  if s.den=7245242262663599965636683150438748144110220411602072072970552385 then some ⟨524287,2865497,2865497,237503209335719746671083311154588,[(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(39727,237503209335719746671083311154588),(131071,237503209335719746671083311154588),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1899057694709018850592996657244650714800873982305430713118384456184735 then some ⟨524287,8230317,8230317,82689978264734751641613465783097,[(7933,670228470371802981348394278303540),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(39727,82689978264734751641613465783097),(131071,162260592151167408613834878265715),(262111,82689978264734751641613465783097),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=96575530702433024532944236686363210570429236985679021771574206554045995 then some ⟨524287,4039435,4039435,168480179490913191306890497028307,[(13,168480179490913191306890497028307),(6143,432762391750938840960004740452178),(9343,168480179490913191306890497028307),(63463,168480179490913191306890497028307),(388111,876767841387592340994497970760270),(524221,168480179490913191306890497028307),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=782753163614896318039802671079232329717292905912341237012779740191895244086813885 then some ⟨786271,38787853,38787853,17545821209590459335987202355943,[(7933,670228470371802981348394278303540),(18541,286765355905741304073302647455653),(39727,17545821209590459335987202355943),(131071,162260592151167408613834878265715),(524221,17545821209590459335987202355943),(524287,649039583206376793321535588270083),(786271,17545821209590459335987202355943)]⟩ else none
private def state440 : State := ⟨24571,[127,7933,9343,9931,24571],0,3241345986299229564930145053847070418291256197120,1621439281461385677572560367983222999832924307545⟩
private def state441 : State := ⟨9931,[73,127,6143,7933,9931],0,14117313345830052123040568635410968739840,7063037456288977736574889441827313805765⟩
private def state442 : State := ⟨524287,[127,6143,8191,9343,19861,126943,524287],0,180047752936785808517230274305671392864585937411153560862720,90065048698327410562045164361832431001336355831707247503165⟩
private def state443 : State := ⟨16121887,[6143,8191,9343,19861,524287,4194271,16121887],0,12570656059991152106664089098416267521583014056745230826131147608513576960,6288202282311704281825823780918876924695691724127681599821508647088041885⟩
private def state444 : State := ⟨100646911,[127,3967,8191,9343,19861,16777183,33554167,100646911],0,44178202455397461378703495915795986705545399877704902374442317450232187122015984397844480,22099201649968257527018578418254806362882999265768934145076690150496104646055062890091205⟩
private def pick444 (s : State) : Option Offer :=
  if s.den=3777299600206399542539290380123732722104517665466696034246549899243921124699551363530081326188732227544703369588635 then some ⟨1073733343,17074553853,2147483646,39858419710468842955761487496,[(127,323413108860354398862148008149),(8191,39858419710468842955761487496),(19861,203567515868691183784348039974),(16777183,39858419710468842955761487496),(100646911,52827373747864862006799361284),(306151423,39858419710468842955761487496),(519962623,163609051897441633684896732047),(1073733343,39858419710468842955761487496)]⟩ else none
private def state445 : State := ⟨16777183,[127,3967,6143,8191,9343,19861,4194271,16777183],0,13081607422107547035774659208432897487119510947142244053083253745416929280,6543794807106706912042952521514876411185417647901615336091750172190047965⟩
private def state446 : State := ⟨524287,[127,3967,6143,8191,9343,19861,131071,524287],0,185902595419479372746804941657683394296280312487039320719360,92993831861059467869656631228738398838661111642372565935005⟩
private def state447 : State := ⟨2096893,[127,6143,9343,19861,131071,2031103,2096893],0,1583328647099768002909150167404557378919423279350361986493464862848450560,792026573637940033928101737848359538832901272914199896367386203700273495⟩
private def state448 : State := ⟨1048447,[127,3967,6143,9343,19861,131071,1048447],0,371759804463123911662372870390157393232625009663412860354560,185965137478579892138347672251795463261911370142899956773405⟩
private def pick448 (s : State) : Option Offer :=
  if s.den=1584236338734964723542714484767213592348399109943670999682260039010168765 then some ⟨4194271,126013985,126013985,5400707975720924363488300245910,[(127,6134549416192135153951344502697),(6143,27047617235871534684335614133289),(9343,5400707975720924363488300245910),(19861,66926552400018185664107789673300),(1048447,5400707975720924363488300245910),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1635551761303575635525944870401440405188812017335956922685227337057820215 then some ⟨4194271,122696793,122696793,5546719822105512789782119365284,[(127,21437276281329574287702757742203),(3967,20776440764050657710386623045103),(6143,27047617235871534684335614133289),(9343,5546719822105512789782119365284),(19861,66926552400018185664107789673300),(2096893,5546719822105512789782119365284),(4194271,20282570392060316055143472046468)]⟩ else none
private def state449 : State := ⟨19861,[127,3967,6143,8191,9343,19861],0,2705238809277643635094936204516611095405537525760,1353251263593182739485980681224488441340240241565⟩
private def pick449 (s : State) : Option Offer :=
  if s.den=709492045235478998936886353417143371444950535529389155 then some ⟨524287,9024865,9024865,75409962790787111710452091512011,[(127,109042423616979603383975030596835),(3967,335071667420876414343912425305838),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(9343,75409962790787111710452091512011),(19861,75409962790787111710452091512011),(524287,649039583206376793321535588270083)]⟩ else none
private def state450 : State := ⟨262111,[127,9343,9931,24571,126943,131071,262111],0,14595942627275272566500117378413976678946067430253426100886568960,7301309856780989569061780539173517084993139383119573098532528845⟩
private def pick450 (s : State) : Option Offer :=
  if s.den=5350200650850872697897140549859220769859273639456771983979000645659588734736699870814515 then some ⟨2147483647,34759912249,34759912249,19579011850395449107531756326,[(127,159704012702132058033561455671),(9343,35007365720620634906153048877),(24571,19579011850395449107531756326),(126943,163610340421490694294788690209),(262111,19579011850395449107531756326),(5084671,261418683097900061529050586681),(67108351,19579011850395449107531756326),(2147483647,19579011850395449107531756326)]⟩ else none
private def state451 : State := ⟨16248703,[127,8191,9343,131071,524287,786271,1271167,16248703],0,474143334927750918456359739800100098287054931085636903110856254674968271723545231360,237180068361139267572577475162809853204439264680485013553002367213495104907821012915⟩
private def state452 : State := ⟨306151423,[127,8191,126943,131071,786271,1271167,16777183,306151423],0,149880893743185883401244904051796899457867199833176000499227841327262439142114107793541693440,74974713252596091697634808277631466481444302646790236752026443383713349231009993864340155245⟩
private def pick452 (s : State) : Option Offer :=
  if s.den=669735579487910599285998269827278573912211956493234897240953881561139473836084018854258013702285627467500628845 then some ⟨20824257793,1144366065961,1144366065961,594708943305096723932084847,[(127,2257132814689205616609302725),(8191,2734226876820671013106537312),(131071,9903595873011468038156846017),(786271,6603698799314221274269961059),(1271167,594708943305096723932084847),(16777183,594708943305096723932084847),(306151423,594708943305096723932084847),(2147483647,594708943305096723932084847),(4159668223,594708943305096723932084847)]⟩ else none
private def state453 : State := ⟨16777183,[127,8191,9343,126943,131071,786271,1271167,16777183],0,489564581424863414652106612614667764726344045465475282255188338850458651278767554560,244894217762940437803010990014674752896524353724105462518220741321569324311159559315⟩
private def state454 : State := ⟨2147477503,[127,9343,24571,126943,1048447,5084671,536866807,2147477503],0,12626873674974234712166678354621372577693703333643226118932687046668921247683238371848651002845712031038832640,6316323644877271192548961714220182513516524826464189252984144235389163981091580039122198833364692230764740415⟩
private def state455 : State := ⟨2147483647,[127,9343,24571,126943,1048447,1048573,5084671,536866807,2147483647],0,12626909800852952667620553764378312594380889710853015928205247753516360583584261047156059782161037275095367680,6316341716075884408453839587495287164892871769051244515829787342730336547043950729297368676245058923327510335⟩
private def state456 : State := ⟨6241033,[9343,126943,524287,2096893,4194271,5084671,6241033],0,8543082811330955834521185489240441499541699529779477675470208041196675933812297589627808519290880,4273494967642568672739974682786920263445888414579873472966577904780856521077221779117619097502495⟩
private def state457 : State := ⟨2096893,[127,9343,9931,24571,126943,131071,524287,2096893],0,64185737191311813678063832803766692141799959676780706886618848706555260436480,32107565176874695753389068707734932384438236582395203106923522441501468305415⟩
private def pick457 (s : State) : Option Offer :=
  if s.den=163256405535464636131080549375227286382113952841643999776883933776151712349962793465 then some ⟨6241033,80840585,80840585,8418602287970540130637961302031,[(127,9359795309271118950374328741064),(9343,8418602287970540130637961302031),(24571,8418602287970540130637961302031),(126943,41884252283159413405867694223424),(131071,11082475497205245331828368134380),(524287,40564901414425672137713545389419),(2096893,8418602287970540130637961302031),(5084671,16730796528021920763668650887168)]⟩ else 
  if s.den=684741607301638794850143346908583925681195471099075020588190753803233618709790795709239015 then some ⟨16248703,936108109,936108109,727015103596198980182906646378,[(127,727015103596198980182906646378),(9343,2222967737324038713518532064384),(24571,727015103596198980182906646378),(126943,2617765465623473178898204637813),(524287,40564901414425672137713545389419),(2096893,727015103596198980182906646378),(4194271,20282570392060316055143472046468),(5084671,16730796528021920763668650887168)]⟩ else none
private def state458 : State := ⟨1048447,[127,9343,9931,24571,126943,131071,524287,1048447],0,30609910272675592413380854160375628020205103203490833054326469867601920,15311971176819559106444186092344689206572885017211275495184314336259155⟩
private def pick458 (s : State) : Option Offer :=
  if s.den=15311971176819559106444186092344689206572885017211275495184314336259155 then some ⟨4194271,68471705,68471705,9939357196405097944132532041718,[(127,54613821046114003929903843763978),(9343,9939357196405097944132532041718),(9931,133846391966809434422833579143492),(24571,54433005479030704016914761694789),(126943,41884252283159413405867694223424),(131071,10322098042987966425081082764536),(524287,40564901414425672137713545389419),(1048447,9939357196405097944132532041718)]⟩ else 
  if s.den=100204275567715218363414259059895182859992050583093489890005814402652769881362296895 then some ⟨18362058,3966204841,2147483646,171590919058604650350874102739,[(9343,2222967737324038713518532064384),(9931,2091349064725116046008539571483),(126943,2617765465623473178898204637813),(131071,10141282475904666512092000695347),(1048447,171590919058604650350874102739),(1048573,316913557049165736464488099147),(6241033,171590919058604650350874102739)]⟩ else 
  if s.den=5478595021340385303208026486473304390689439715213858961963792031019821104964843477244964615 then some ⟨2147483647,12823875673,12823875673,53070128812521974527937956161,[(127,159704012702132058033561455671),(9343,53070128812521974527937956161),(24571,53070128812521974527937956161),(126943,163610340421490694294788690209),(1048447,79237910696394224121581550991),(1048573,53070128812521974527937956161),(5084671,261418683097900061529050586681),(67108351,53070128812521974527937956161)]⟩ else 
  if s.den=11765159556376282343991070608729554989076694448096488954632176087185743969996602973299853930743556345 then some ⟨2147483647,30148641705,30148641705,22573644958904025919424060994,[(127,159704012702132058033561455671),(9343,35007365720620634906153048877),(24571,22573644958904025919424060994),(126943,163610340421490694294788690209),(1048447,79237910696394224121581550991),(5084671,261418683097900061529050586681),(67108351,22573644958904025919424060994),(2147477503,22573644958904025919424060994)]⟩ else 
  if s.den=11765193216864093459318373518844287881058870844014099228581638392723982555777471877298178123806150905 then some ⟨2147483647,33163489225,33163489225,20521505720478871804441416248,[(127,159704012702132058033561455671),(9343,35007365720620634906153048877),(24571,20521505720478871804441416248),(126943,163610340421490694294788690209),(1048447,79237910696394224121581550991),(1048573,20521505720478871804441416248),(5084671,261418683097900061529050586681),(67108351,20521505720478871804441416248),(2147483647,20521505720478871804441416248)]⟩ else 
  if s.den=25265487751663840912375652846269054784629464956102900308188723047255831427096563530713013943760457801510590215 then some ⟨2147483647,120665970493,120665970493,5640071770535815060804569755,[(127,159704012702132058033561455671),(9343,35007365720620634906153048877),(24571,5640071770535815060804569755),(126943,163610340421490694294788690209),(1048447,79237910696394224121581550991),(5084671,261418683097900061529050586681),(67108351,5640071770535815060804569755),(2147477503,5640071770535815060804569755),(2147483647,5640071770535815060804569755)]⟩ else none
private def state459 : State := ⟨524287,[127,8191,9343,9931,24571,126943,131071,524287],0,29195449152152126203093385804899840545458719176812615460496343040,14604430340131221803719392675399604564248726943003581006178008365⟩
private def pick459 (s : State) : Option Offer :=
  if s.den=14604430340131221803719392675399604564248726943003581006178008365 then some ⟨1271167,18848761,18848761,36106603178950432175714319623637,[(127,95238865110067150424529798841908),(8191,36106603178950432175714319623637),(9343,36106603178950432175714319623637),(9931,174561843814304230873954075256016),(24571,54523413262572353973409302729384),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=244892917162590736320866629029148270175793017675705232950357984006440758061739850515 then some ⟨5084671,192658549,192658549,3532491744458622113502729717245,[(127,3532491744458622113502729717245),(8191,3532491744458622113502729717245),(9343,3532491744458622113502729717245),(126943,41884252283159413405867694223424),(524287,40564901414425672137713545389419),(786271,3532491744458622113502729717245),(4194271,20282570392060316055143472046468),(5084671,16730796528021920763668650887168)]⟩ else none
private def state460 : State := ⟨126943,[127,8191,9343,9931,24571,126943],0,424849701116212617534523972497843213866271532268912640,212524459056267870770169432840614776894047062506323245⟩
private def pick460 (s : State) : Option Offer :=
  if s.den=111423811065233513162479821435707399533449252260252695151315 then some ⟨524287,7383457,7383457,92174266585676184872038831520728,[(127,114064291771619065873844563237580),(8191,649117583396643152748686355676436),(9343,92174266585676184872038831520728),(9931,535386199632366604304039924654638),(24571,865561109850149346823291254738877),(126943,92174266585676184872038831520728),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=29205322994504077168505391307327263896630824371405881693012251565 then some ⟨1271167,23409213,23409213,29072516613090620642682400936057,[(127,95238865110067150424529798841908),(9343,29072516613090620642682400936057),(9931,174561843814304230873954075256016),(24571,54523413262572353973409302729384),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218)]⟩ else none
private def state461 : State := ⟨262111,[127,3967,9343,9931,24571,131071,262111],0,114979381674401882456044534427889279358977717972124922019840,57516443260211193756739485746937736503731118558089639432915⟩
private def pick461 (s : State) : Option Offer :=
  if s.den=30155123487566346141139674763804745058331676955465142789364706605 then some ⟨786271,12935593,12935593,52611792427442400740866631693154,[(127,95238865110067150424529798841908),(3967,335071667420876414343912425305838),(9343,52611792427442400740866631693154),(9931,535386199632366604304039924654638),(24571,54523413262572353973409302729384),(131071,162260592151167408613834878265715),(262111,52611792427442400740866631693154),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=15807948989775517540454381444356487259223690025270892618183555861179705 then some ⟨1048573,18705105,18705105,36383903423256748728582342353253,[(127,95238865110067150424529798841908),(3967,335071667420876414343912425305838),(9343,36383903423256748728582342353253),(9931,535386199632366604304039924654638),(24571,54523413262572353973409302729384),(131071,162260592151167408613834878265715),(524221,36383903423256748728582342353253),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=23710099099692278546740033216211520701759505971450533286136577227019955 then some ⟨1048573,8142213,8142213,83584737201283843462059911090945,[(127,109769527079422895168855103022689),(3967,335071667420876414343912425305838),(9343,83584737201283843462059911090945),(9931,535386199632366604304039924654638),(131071,162260592151167408613834878265715),(262111,83584737201283843462059911090945),(524287,83584737201283843462059911090945),(786271,83584737201283843462059911090945)]⟩ else 
  if s.den=12429331860139785952050606952635619593797069979859770009791802650525627830055 then some ⟨1271167,26621525,26621525,25564453345248888894484790591957,[(127,80759385151405417885067542773195),(3967,335071667420876414343912425305838),(9343,25564453345248888894484790591957),(9931,189041323772965963413416331324730),(131071,162260592151167408613834878265715),(524221,25564453345248888894484790591957),(524287,40564901414425672137713545389419),(786271,25564453345248888894484790591957)]⟩ else 
  if s.den=16575788496055883753946872114253214914865962320868375685326585720024786810965 then some ⟨1271167,12036465,12036465,56541911087838242118990020314398,[(127,96248114022700094497320157634415),(3967,335071667420876414343912425305838),(9343,56541911087838242118990020314398),(9931,173552594901671286801163716463509),(24571,56541911087838242118990020314398),(131071,162260592151167408613834878265715),(524221,56541911087838242118990020314398),(1048573,56541911087838242118990020314398)]⟩ else 
  if s.den=24861769743261631592590836849622562896806070455001800039444089192667995274215 then some ⟨1048573,20207137,20207137,33679423950155676527889587469197,[(127,84816870453858811701769941211815),(3967,335071667420876414343912425305838),(9343,33679423950155676527889587469197),(9931,535386199632366604304039924654638),(131071,162260592151167408613834878265715),(262111,33679423950155676527889587469197),(786271,33679423950155676527889587469197),(1048573,33679423950155676527889587469197)]⟩ else none
private def state462 : State := ⟨9343,[13,127,191,3967,6143,8191,9343],0,13713424528550480165208688462861581680640,6860951479022194583064110497088226274715⟩
private def pick462 (s : State) : Option Offer :=
  if s.den=115047149824182678869409047173925341013279400542003741885555 then some ⟨524287,24000901,24000901,28355799386109585091274249031882,[(127,95238865110067150424529798841908),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(9343,28355799386109585091274249031882),(9931,535386199632366604304039924654638),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state463 : State := ⟨19861,[3967,6143,16381,18541,19861],0,87941987750710429216029782853182384633539945310453760,43991184579035037612307987831014027353843430197708555⟩
private def state464 : State := ⟨786271,[9931,16381,18541,126943,524287,786271],0,5693360887429643965424655847667030908031843187406516307007531688919040,2847983585997068169119849494122785021475231196835197540576743978984155⟩
private def state465 : State := ⟨524287,[9931,16381,18541,24571,126943,524287],0,7240955912749842249787167605697558743070900639227285604736696320,3622139931393969978696720970406876282446168301813493745256716805⟩
private def state466 : State := ⟨4194271,[9931,16381,18541,524287,786271,2031103,4194271],0,50078949899850340429515146409292266074417471137943186757963153831511121700071669760,25050925331951959939129657878917739396551023803957191549502516561627925199455348955⟩
private def pick466 (s : State) : Option Offer :=
  if s.den=38783448074667881415460342022076609342107295675670928471406149874346224899990573234056770559332132215439335 then some ⟨325419007,35145071401,2147483646,19364443055947596790792168318,[(9931,39333834210295196453738703091),(16381,19364443055947596790792168318),(524287,26020948327607181914283010361),(786271,422636723672830542761592812130),(2031103,19364443055947596790792168318),(33554167,633830307042730286126058675436),(303775741,280044059871935694936968569825)]⟩ else none
private def state467 : State := ⟨16248823,[16381,18541,131071,524287,786271,5084671,16248823],0,986469131546225976338587806371061942589222838122610781076188502763854260900148147377930240,493460108827360234520864861979505180221395881146474708905973423463367841073141959520545965⟩
private def state468 : State := ⟨16777183,[16381,18541,131071,786271,2031103,5084671,16777183],0,1018545965558568282271512937037392889861864955407557841385870911615123130406593800007843840,509505860762748050211357900058355036424628369294234788340499857656238612852082827159529765⟩
private def state469 : State := ⟨33548287,[18541,131071,524287,786271,2031103,5084671,33548287],0,2036722813184675664361194954257897120174525459166443417409710501696035278288773962404986880,1018827108522968992898333736413020678731875691015886047415191391076239695570082488420094085⟩
private def state470 : State := ⟨786271,[3967,9931,16381,18541,131071,524287,786271],0,5878499166854505087567277628445716813536281748327978521175409578475520,2940595831201576471287962258999452947777979315128728459552195946759035⟩
private def pick470 (s : State) : Option Offer :=
  if s.den=12333655817529667347805432752015894514729693080044287044774448445808964488485 then some ⟨5084671,133787401,133787401,5086911986890880157891319040300,[(3967,5086911986890880157891319040300),(9931,5086911986890880157891319040300),(16381,20286125313283573620623992977273),(18541,71691293664259303646875137850513),(524287,40564901414425672137713545389419),(786271,5086911986890880157891319040300),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=35484699780883041605901222644332849571142851018931406013019718831732065948832268795 then some ⟨16777183,1362305533,1362305533,499568354789818597122844699526,[(3967,1308872417067465528179349043408),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,499568354789818597122844699526),(786271,499568354789818597122844699526),(2373247,499568354789818597122844699526),(5084671,16730796528021920763668650887168)]⟩ else 
  if s.den=62712582059374391203033197556625410378105143243001865052240339553399913274629513435 then some ⟨9492991,210835901,210835901,3227935710255896726652588521267,[(3967,3227935710255896726652588521267),(16381,20286125313283573620623992977273),(18541,4480704969013502703848234983239),(524287,40564901414425672137713545389419),(786271,3227935710255896726652588521267),(4194271,20282570392060316055143472046468),(5084671,16730796528021920763668650887168)]⟩ else 
  if s.den=595329977076402561320873317106267011090658721859527517924132073217369396116838499372834085 then some ⟨16777183,304881949,304881949,2232223770787679289359138854310,[(3967,2232223770787679289359138854310),(16381,20286125313283573620623992977273),(524287,2232223770787679289359138854310),(786271,2232223770787679289359138854310),(4194271,20282570392060316055143472046468),(5084671,16730796528021920763668650887168),(9492991,2232223770787679289359138854310)]⟩ else none
private def state471 : State := ⟨33554167,[3967,18541,24571,1048573,1271167,33548287,33554167],0,47051027897767929184546168284120972540340263299110519613566168207256045292130359387807641512181760,23536271164292542897655303514482781101850021721929137346398124037381988181963863796308010086383865⟩
private def pick471 (s : State) : Option Offer :=
  if s.den=12237981290224814544404872165251585350052767447141250874760428176756488628048931910743050640426611030277895 then some ⟨607551487,8884276601,2147483646,76603280650365348403986416459,[(18541,475188447153129770908450963132),(24571,271747670697192286448930805235),(1048573,316913557049165736464488099147),(1271167,76603280650365348403986416459),(33548287,76603280650365348403986416459),(33554167,633830307042730286126058675436),(519962623,163609051897441633684896732047)]⟩ else none
private def state472 : State := ⟨5084671,[16381,18541,24571,1048573,2031103,4194271,5084671],0,339581819654590531840405030753805612986560634412071175950021077327707978474427821315850240,169868574693992962444364035747583131655756175916186824864251636877109940785950193536627215⟩
private def pick472 (s : State) : Option Offer :=
  if s.den=10282232502178795833377136969197493557696381559935928413471870990622185529045778328778877553457261067179141408252710687400814955 then some ⟨151887871,23289394777,2147483646,29222087579278141708093955029,[(18541,1120176231190844173043055012565),(24571,248057074161648683100984574520),(1048573,316913557049165736464488099147),(16248823,29222087579278141708093955029),(33548287,29222087579278141708093955029),(33554167,633830307042730286126058675436),(81354733,65354673146807946128150926381)]⟩ else none
private def state473 : State := ⟨2373247,[3967,9931,16381,24571,131071,1048573,2373247],0,18605264958923734443987558857985883529238189577873943120623431675170594488320,9306892350712972145984040716247126806968465380671375903997433720354891241135⟩
private def state474 : State := ⟨1048573,[3967,9931,16381,18541,24571,131071,1048573],0,7839578905754364669848055853406758808703595063758167338863629791395840,3921586059400042282149325677540992069922964352497391086556702155466705⟩
private def pick474 (s : State) : Option Offer :=
  if s.den=384467491669685374776137686877048464574632510909947946318899520467245147939071679844116015 then some ⟨9492991,719082181,719082181,946435264040949621204351905452,[(16381,20286125313283573620623992977273),(24571,946435264040949621204351905452),(131071,10141282475904666512092000695347),(1048573,946435264040949621204351905452),(2031103,41883942961642199473090985602744),(5084671,16730796528021920763668650887168),(9492991,946435264040949621204351905452)]⟩ else none
private def state475 : State := ⟨1271167,[3967,16381,18541,24571,131071,524287,1271167],0,9503784986534058853873368463325776512999684838654536599046517036154880,4754071281989306941598641080347052867609374671168388977519947022151195⟩
private def pick475 (s : State) : Option Offer :=
  if s.den=40499916188491470574323140262034624239601327374155795279752738521571932313433991035 then some ⟨9492991,67800315,67800315,10037781297061480126261201218071,[(16381,20286125313283573620623992977273),(18541,10037781297061480126261201218071),(24571,10037781297061480126261201218071),(524287,40564901414425672137713545389419),(1271167,10037781297061480126261201218071),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=384465339878103833738814401599232329594917244350914597188535229010635659304038055989335685 then some ⟨9492991,169160937,169160937,4023179026502300155305649642173,[(16381,20286125313283573620623992977273),(24571,4023179026502300155305649642173),(524287,40564901414425672137713545389419),(1271167,4023179026502300155305649642173),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468),(9492991,4023179026502300155305649642173)]⟩ else none
private def state476 : State := ⟨131071,[3967,9931,16381,18541,24571,131071],0,14260138156883827218669585812833924295498213068808462008320,7133357501602097198785850507419288419660263246330750476955⟩
private def pick476 (s : State) : Option Offer :=
  if s.den=7133357501602097198785850507419288419660263246330750476955 then some ⟨1271167,8089481,8089481,84129591730529675133268650345250,[(3967,335071667420876414343912425305838),(9931,133846391966809434422833579143492),(16381,84129591730529675133268650345250),(18541,286765355905741304073302647455653),(24571,84129591730529675133268650345250),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=3739926604442458734059837204983336467678420436629010175311306085 then some ⟨2031103,105447589,105447589,6454056847538514388667048754084,[(3967,6454056847538514388667048754084),(9931,133846391966809434422833579143492),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(24571,6454056847538514388667048754084),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=5608752136142182566586549464319071325014694842955725508265884805 then some ⟨2031103,11922795,11922795,57080972527152981069182957088799,[(3967,57080972527152981069182957088799),(9931,133846391966809434422833579143492),(16381,57080972527152981069182957088799),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(786271,57080972527152981069182957088799)]⟩ else 
  if s.den=11391953289974795437541640376626858725451321739611902947015363425089915 then some ⟨2031103,29202509,29202509,23305008958027439591808676948393,[(9931,133846391966809434422833579143492),(16381,23305008958027439591808676948393),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(786271,23305008958027439591808676948393),(2031103,41883942961642199473090985602744)]⟩ else 
  if s.den=1824862544461066718870252691986010835443435434726762913216385882349322251844716780078364755976305 then some ⟨5084671,147258997,147258997,4621549431318460813139649558143,[(16381,20286125313283573620623992977273),(24571,4621549431318460813139649558143),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468),(4746493,4621549431318460813139649558143),(5084671,16730796528021920763668650887168)]⟩ else none
private def state477 : State := ⟨149503,[127,3967,16381,19861,24571,131071,149503],0,2283720478816970189341956542806736866628015434362345201158062080,1142383324581643180048957386766896575979793194736183263627353165⟩
private def pick477 (s : State) : Option Offer :=
  if s.den=4791465249176373122427120547552178068631343182679326113317562186717715 then some ⟨6241033,58733229,58733229,11587388356289366057615344371132,[(127,21106858522690115999044690393653),(3967,21106858522690115999044690393653),(16381,20286125313283573620623992977273),(19861,66926552400018185664107789673300),(24571,11587388356289366057615344371132),(149503,11587388356289366057615344371132),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=23594720242094689085793294488825075912569073862394025739419371730213590176845 then some ⟨10168831,828606541,828606541,821336424668504912184550586192,[(127,8060953967272423993539679172003),(16381,20286125313283573620623992977273),(24571,821336424668504912184550586192),(131071,12381316839203940288663017703441),(149503,2240246643204798551911789193124),(2031103,41883942961642199473090985602744),(10168831,821336424668504912184550586192)]⟩ else none
private def state478 : State := ⟨19861,[73,127,3967,6143,16381,19861],0,4742853400426622220689773641094940385801960161280,2372643577964243439529043084570089388589797216855⟩
private def state479 : State := ⟨524287,[18541,19861,24571,126943,131071,262111,524287],0,301612120332644891786525221552106843416557998039540373507340264659411271680,150875174490374995692780439235420169827687297853521426996448295148352036605⟩
private def pick479 (s : State) : Option Offer :=
  if s.den=150875174490374995692780439235420169827687297853521426996448295148352036605 then some ⟨4194271,34235881,34235881,19878697844576481818205560851890,[(18541,71691293664259303646875137850513),(19861,66926552400018185664107789673300),(24571,19878697844576481818205560851890),(126943,41884252283159413405867694223424),(131071,19878697844576481818205560851890),(262111,19878697844576481818205560851890),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=632811368984919623559353905652384991123343830455387169129820187340173644923289955 then some ⟨4194271,88549101,88549101,7685732843768531618708915123414,[(18541,71691293664259303646875137850513),(19861,66926552400018185664107789673300),(24571,7685732843768531618708915123414),(126943,41884252283159413405867694223424),(262111,7685732843768531618708915123414),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state480 : State := ⟨1048447,[18541,19861,126943,131071,524287,786271,1048447],0,948596660312757457419099036000872607947295560938181954233453778297138477625507840,474516455056392469015386255971426142045981801708180629342521514774432821441836035⟩
private def pick480 (s : State) : Option Offer :=
  if s.den=1043340865039711783417405497430430540113417272077565133473839959805447776268484598972701433115 then some ⟨2373247,59479093,59479093,11442083251704543089228835666064,[(18541,71691293664259303646875137850513),(19861,66926552400018185664107789673300),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(786271,11442083251704543089228835666064),(1048573,11442083251704543089228835666064),(2096893,11442083251704543089228835666064)]⟩ else none
private def state481 : State := ⟨131071,[8191,18541,19861,24571,126943,131071],0,2194784921545558643103295125509170305134816086197233956190945280,1097901677805579870928232939414726340375345967081222947090428765⟩
private def pick481 (s : State) : Option Offer :=
  if s.den=1097901677805579870928232939414726340375345967081222947090428765 then some ⟨524287,9447853,9447853,72033797926563519450053807448480,[(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(19861,72033797926563519450053807448480),(24571,865561109850149346823291254738877),(126943,72033797926563519450053807448480),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=150856181531334690001974213811197296227524357781274103652207897069666524215 then some ⟨2373247,182633065,182633065,3726404820736469198098105700978,[(18541,71691293664259303646875137850513),(19861,66926552400018185664107789673300),(24571,3726404820736469198098105700978),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(524221,3726404820736469198098105700978)]⟩ else 
  if s.den=603502424808230837733283124993070000096635640521118837325198964192285893085 then some ⟨1048573,9200339,9200339,73971701895101574727490934286611,[(18541,286765355905741304073302647455653),(19861,73971701895101574727490934286611),(24571,73971701895101574727490934286611),(126943,73971701895101574727490934286611),(131071,162260592151167408613834878265715),(524287,73971701895101574727490934286611),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=632816348088441034214501886223358389211329523488151142610595853479997795769817705 then some ⟨1048573,24330681,24330681,27971462608953564716365695430537,[(18541,286765355905741304073302647455653),(19861,66926552400018185664107789673300),(24571,27971462608953564716365695430537),(126943,41884252283159413405867694223424),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,27971462608953564716365695430537)]⟩ else none
private def state482 : State := ⟨24571,[3967,8191,18541,19861,24571],0,131907613417803483499956282765742739300167472602152960,65985434118275435515049115987781311648329584481283005⟩
private def state483 : State := ⟨9931,[73,127,3967,6143,8191,9931],0,14576384034413887949577557128974874705920,7292744208302409761790611296862161525655⟩
private def pick483 (s : State) : Option Offer :=
  if s.den=28533593277250182985251025817940936345022319480503011156635 then some ⟨524287,3306543,3306543,205823645372788718285759240047245,[(3967,335071667420876414343912425305838),(9931,535386199632366604304039924654638),(16381,205823645372788718285759240047245),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(524287,649039583206376793321535588270083)]⟩ else none
private def state484 : State := ⟨6143,[13,73,127,191,3967,6143],0,179152613189781922708912267591680,89652225165046583135152652150555⟩
private def state485 : State := ⟨7591,[127,191,3967,7591],1,221374778537894589389007476490240,110784639626871009698672274536035⟩
private def pick485 (s : State) : Option Offer :=
  if s.den=117921865182414918125723435847206058681200005 then some ⟨48767,1715845,131070,2380170905745602719219953960474546,[(127,1632835229426753572348942179405779),(191,876767841387592340994497970760270),(7591,11207139179953840643657563726633344),(7933,10723972358921510934523797152052196),(16381,631170853959306170337646634719086)]⟩ else none
private def state486 : State := ⟨16381,[127,7933,9343,9931,16381],1,2881313687533451556388606884373688620785032232960,1441367346717359230992357378604551610374480740815⟩
private def pick486 (s : State) : Option Offer :=
  if s.den=6285950827180830111488234843283466577349451713048765141662309065 then some ⟨524287,3765945,3765945,865385010543693560681496401286239,[(127,180715526605374461636255764453155),(9343,379387337328763424701006111353410),(9931,535386199632366604304039924654638),(16381,180715526605374461636255764453155),(63463,180715526605374461636255764453155),(131071,180715526605374461636255764453155),(524287,649039583206376793321535588270083)]⟩ else none
private def state487 : State := ⟨48767,[7933,8191,9343,19861,48767],0,170365457407920045269193089282663664920646056914452480,85223903089742711296453882487083122657798098756398505⟩
private def state488 : State := ⟨9343,[13,127,191,7933,8191,9343],1,17708709343997316020632443727920538583040,8860154335517348140557966559238303603665⟩
private def pick488 (s : State) : Option Offer :=
  if s.den=110906239091687856275900767819996231329215263218514945 then some ⟨195071,1037155,524286,1598813735004311832616697424064590,[(127,656184209536546540224700468940069),(8191,2596485192636209709384415760037910),(9343,656184209536546540224700468940069),(19861,1256742568616201434394376359611559),(63463,789054574917509917990225601046930)]⟩ else 
  if s.den=229056169169226462819888589239946520595489872292737065 then some ⟨131071,923527,524286,2479810371744162053257592037028085,[(127,1366865615636014539118114870561292),(7933,1094771979439602466553055659087974),(8191,2596485192636209709384415760037910),(9343,736919152165423346503945434040950),(19861,1363545222621121526416761408215430),(131071,736919152165423346503945434040950)]⟩ else 
  if s.den=14536591663986619009938589538934726036551573765313972356095 then some ⟨238331,9300553,524286,1289760154442443977959602635056540,[(127,73174652500972461199538265613189),(8191,2596485192636209709384415760037910),(9343,371356947353590259203503502886443),(19861,89235432451318792194543482547123),(63463,497549796399722878477644499383490),(131071,162260592151167408613834878265715)]⟩ else none
private def state489 : State := ⟨16381,[73,127,7933,9931,16381],1,308359769641850551839534127180403319861411840,154272433556390798564953160505678220097878705⟩
private def state490 : State := ⟨7933,[13,73,127,191,7933],1,231347140795528934696046538260480,115775859064677607685359920154705⟩
private def pick490 (s : State) : Option Offer :=
  if s.den=15534430929049521555226378059176137357555 then some ⟨18541,147785,131070,11769901096378606126472886638578944,[(13,13186349098310430056578331405158681),(73,12509968109539229297242747141782684),(127,6977860946580372871742086852146336),(191,10073521343880371706841355899884976),(7933,10723972358921510934523797152052196),(16381,4605100205310937692774971850076371)]⟩ else none
private def state491 : State := ⟨8191,[13,73,127,191,3967,8191],1,238870150919709230278549690122240,119541164956356269324440073867035⟩
private def pick491 (s : State) : Option Offer :=
  if s.den=119541164956356269324440073867035 then some ⟨14897,83601,83601,15815619344878898043978147838170735,[(13,11418584648257935320432419315439050),(73,20835221818071919647028153358132736),(127,15872692628631258720110423495348194),(191,9492137264462594560179001311200328),(3967,12779537539233577877313835979624915),(8191,41548518549565135954013993581412481)]⟩ else none
private def state492 : State := ⟨8191,[13,73,191,6143,7873,8191],0,2912304880013094935556077821970350080,1457390888787914453301703679771461595⟩
private def state493 : State := ⟨6143,[13,31,73,127,191,6143],0,45149348082102299069786357760,22599502184281972053227288165⟩
private def pick493 (s : State) : Option Offer :=
  if s.den=185112522391453633087984717359515 then some ⟨9931,69251,69251,9827507672696089975982284946983242,[(13,11206031973949103058136554285443201),(31,10719918310208186480905226583239399),(73,19043219373978095724646423095970444),(127,17664695072725082642492153757510485),(191,9827507672696089975982284946983242),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else none
private def state494 : State := ⟨191,[13,31,73,127,191],1,7348526706071337739223040,3678903171786093448352155⟩
private def pick494 (s : State) : Option Offer :=
  if s.den=3678903171786093448352155 then some ⟨8191,39777,39777,28590351782972480546410234198602606,[(13,34268113486499341738507009811859841),(31,28590351782972480546410234198602606),(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(191,34268113486499341738507009811859841)]⟩ else 
  if s.den=30133895880099891435452501605 then some ⟨9343,52747,52747,29753759441463737059758831456657792,[(13,34268113486499341738507009811859841),(31,27426944124481224033061636940547421),(73,19568739519098504454013736149445304),(127,18353957223351589183569288426740465),(191,34268113486499341738507009811859841),(8191,41548518549565135954013993581412481)]⟩ else none
private def state495 : State := ⟨4194271,[73,127,311,383,16381,63487,524287,4194271],0,11260814722966621125311114334587967237357320590110794711040,5632983572495891924525361606446237268546641083312650041735⟩
private def pick495 (s : State) : Option Offer :=
  if s.den=5632983572495891924525361606446237268546641083312650041735 then some ⟨16777183,785062093,785062093,866892873710407167661767634046,[(73,17781839485836183171706410193153),(127,4784235307255990201086493673401),(311,3965507920926979215794727555762),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(63487,5766699525824515726281132050442),(524287,866892873710407167661767634046),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=40318096819090063937466049274223762588334389193733542611668387705 then some ⟨33548287,1301245441,1301245441,523010273387675928024057695710,[(127,5676909123400170937132438627606),(311,4308581080985167450207791329073),(16381,5111464494705003397105042860443),(63487,4874025709680334990235187096236),(524287,523010273387675928024057695710),(4194271,20282570392060316055143472046468),(7157503,11885512964732652860782156438284)]⟩ else 
  if s.den=94505596231757345565984179812522502315827141490054575965145732505 then some ⟨25100287,325066409,325066409,2093617534753881404358668184825,[(73,17781839485836183171706410193153),(127,5302639032182312263721278370234),(311,4240536217656042756397730833938),(383,3325088790572241689693665753694),(16381,20286125313283573620623992977273),(63487,5248295800898193663646347353608),(4194271,20282570392060316055143472046468),(16777183,2093617534753881404358668184825)]⟩ else 
  if s.den=2372117588523227888064380350753921002085425893789977502388459882700728935 then some ⟨33554167,193926807,193926807,3509389673197047620789988126106,[(73,17781839485836183171706410193153),(127,5676909123400170937132438627606),(311,4308581080985167450207791329073),(16381,5111464494705003397105042860443),(63487,4874025709680334990235187096236),(4194271,3509389673197047620789988126106),(16777183,3509389673197047620789988126106),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=79594429708945671935169525040715641208781728706353168041385281776940669706722145 then some ⟨33554167,453358389,453358389,1501162767370511648184697459880,[(73,17781839485836183171706410193153),(127,5388336308368138676489788740597),(311,4092422525810200317354238152702),(16381,5472451569594100785536789458092),(63487,5162598524712367250877836983245),(16777183,1501162767370511648184697459880),(25100287,13556911938012916006748871603765),(33554167,1501162767370511648184697459880)]⟩ else 
  if s.den=2670256771477035869488912619719615016661236354996874804811621310628675569293320349715615 then some ⟨33554167,1636515457,1636515457,415862087297032433056175658758,[(73,17781839485836183171706410193153),(127,3299615287535442039775765621035),(311,3545342081995865736367945666176),(63487,7251319545545063887591860102808),(16777183,415862087297032433056175658758),(25100287,13556911938012916006748871603765),(33548287,415862087297032433056175658758),(33554167,633830307042730286126058675436)]⟩ else none
private def state496 : State := ⟨260045791,[311,16381,74167,1568767,67108351,260045791],0,337990812777886713600929093740615241002901267066052285513443537262358209201438720,169072679535800479446013631976762434163036673594323914147259937190260193812890785⟩
private def state497 : State := ⟨1568767,[311,16381,74167,131071,253951,1568767],0,2383299300367669140521098035693358224659590058186574397440,1192194701022816238706688812509613551762957350741746130335⟩
private def state498 : State := ⟨253951,[73,127,311,16381,98047,131071,253951],0,2008362181439155987522497940228061819669188580474880,1004644334470773877734065871980414334645547886447705⟩
private def pick498 (s : State) : Option Offer :=
  if s.den=267522612332378259826285058002893232502765102562830560174957835 then some ⟨33292033,1266642961,1266642961,537298003302034634625620609172,[(73,17781839485836183171706410193153),(127,6451371205148571707849414211525),(311,538567321244474723525480667171),(16381,20286125313283573620623992977273),(98047,2220357481275932130787854863093),(131071,10141282475904666512092000695347),(507901,2346933450010166616865676309882),(524287,537298003302034634625620609172)]⟩ else 
  if s.den=802496272254609315450256166542682404326813240923730186129480999140405 then some ⟨4194271,69706525,69706525,9763285916804444446581567720720,[(127,10032137123688071108346131950408),(16381,20286125313283573620623992977273),(98047,9763285916804444446581567720720),(131071,10410133682788293173856564925035),(253951,83747073910914993044516376177921),(1048573,9763285916804444446581567720720),(1452991,9763285916804444446581567720720)]⟩ else 
  if s.den=3365886842325612468122861381901143070678227298822414731507484399745625619755 then some ⟨8126431,129482143,129482143,5256050896855151114750620206090,[(127,5256050896855151114750620206090),(16381,20286125313283573620623992977273),(98047,5256050896855151114750620206090),(253951,20936764613160060689822747378833),(1048573,5256050896855151114750620206090),(1452991,5256050896855151114750620206090),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=27352647177966969254940132542584287984994737346196734568979097958109244150771244405 then some ⟨33548287,464589853,464589853,1464872143563318260691219217962,[(127,6087003150418436475889890068943),(16381,4135925838991570318320195651944),(98047,3415949454990184418260913634961),(1048573,1464872143563318260691219217962),(1452991,1464872143563318260691219217962),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else none
private def state499 : State := ⟨16381,[31,73,127,311,383,16381],0,615377668073791886316551773869834240,307837475913029260812747710396034215⟩
private def pick499 (s : State) : Option Offer :=
  if s.den=1343018506075523475837722838234877352595156842109785 then some ⟨7157503,73512031,73512031,9257868740449803746093604934729,[(73,17781839485836183171706410193153),(127,9779428535510750758102150557413),(311,9257868740449803746093604934729),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(63487,9257868740449803746093604934729),(131071,10662842270965613524100546318031),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=3187463569066450587204181623104966729518386663190221545855 then some ⟨4194271,117769069,117769069,5778807114811079358424317805073,[(311,5778807114811079358424317805073),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(74167,5778807114811079358424317805073),(253951,83747073910914993044516376177921),(4194271,20282570392060316055143472046468)]⟩ else none
private def state500 : State := ⟨1048447,[311,18541,47491,131071,524287,1048447],0,2383299300367669140521098035693358224659590058186574397440,1192196193720726506840743067550848130204384369686425783835⟩
private def state501 : State := ⟨131071,[311,8191,18541,47491,131071],0,4335725436205955387153452800893326264432066560,2168863201792988382203150109568396715786895515⟩
private def pick501 (s : State) : Option Offer :=
  if s.den=2273938117330253290355746122926656831476623242015205 then some ⟨1519711,8475047,8475047,80302178128555148653069323965229,[(311,80302178128555148653069323965229),(18541,286765355905741304073302647455653),(47491,80302178128555148653069323965229),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218)]⟩ else none
private def state502 : State := ⟨1048573,[311,383,18541,63487,131071,524221,1048573],0,437828581667079090996721200522004562744150112918870966092782758789120,219014603253058764361384500487811552503840199137988143706606940962255⟩
private def state503 : State := ⟨262111,[311,383,18541,63487,131071,262111],0,1519217182124870688668495300575584295867578927022080,759960288112966214390384448169503925762510234980905⟩
private def state504 : State := ⟨262111,[311,18541,98047,131071,253951,262111],0,595824825091917285130274508923339556164897514546643599360,298050826439040836885506445826736893627468694553537572055⟩
private def state505 : State := ⟨18541,[31,311,383,8191,18541],0,696516464499099570020846233127485440,348428950668669527179607795522426615⟩
private def pick505 (s : State) : Option Offer :=
  if s.den=348428950668669527179607795522426615 then some ⟨131071,849957,524286,800704899002981241317795153006019,[(31,2730886050548380355761639207021117),(311,800704899002981241317795153006019),(383,851674691067892697978236427900589),(8191,2596485192636209709384415760037910),(18541,800704899002981241317795153006019)]⟩ else 
  if s.den=1137109892098467446019022431650455861209831479015945 then some ⟨524287,37752157,37752157,18027174813928563788467748077641,[(311,18027174813928563788467748077641),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(63487,18027174813928563788467748077641),(98047,18027174813928563788467748077641),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1520109036148359731732325202595254318690360967557385 then some ⟨524287,9405005,9405005,72361974697714347512494593555617,[(311,72361974697714347512494593555617),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(63487,72361974697714347512494593555617),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=302798165878433875553333206790284074466379816044041353775953435 then some ⟨524287,4930933,4930933,138019464844052216269567892093350,[(311,138019464844052216269567892093350),(8191,649117583396643152748686355676436),(18541,286765355905741304073302647455653),(98047,138019464844052216269567892093350),(131071,162260592151167408613834878265715),(507901,138019464844052216269567892093350),(524287,649039583206376793321535588270083)]⟩ else none
private def state506 : State := ⟨383,[31,73,127,311,383],0,4585480664588514749275176960,2294268028800821722060577165⟩
private def state507 : State := ⟨67108351,[1663,74167,524287,760567,50145301,67108351],0,2577229812930253518774204151885497051756235862929955579506835369880697258543225881231360,1289204134778674038258349898546239257570335830334171117703412051399115724712960604799005⟩
private def state508 : State := ⟨760567,[1663,3061,8191,74167,131071,524287,760567],0,765854593425451297617893133532069898586897702081321055203540254683299840,383102406286016544978126086717979772529767707693638684411458866738143255⟩
private def state509 : State := ⟨524287,[1663,3061,8191,74167,95071,131071,524287],0,1006950849135713437349314109365723904485723435749756833318704250880,503706322107081355065531487321931890983657860114412910909175479265⟩
private def pick509 (s : State) : Option Offer :=
  if s.den=98573364547383650500976630965394027362242116483174288240006705967397288903241392944749549144411700095 then some ⟨67108351,4255655665,2147483646,159920065770141891150103004131,[(3061,159920065770141891150103004131),(74167,1120130920895097619772171364552),(1048447,159920065770141891150103004131),(3405823,159920065770141891150103004131),(16777183,159920065770141891150103004131),(48676351,1747678090478765314300880532996),(67108351,1267660295320767004035539524237)]⟩ else none
private def state510 : State := ⟨95071,[1663,3061,8191,74167,95071],0,14653063395754920745811455844751965261613418053453742080,7329961603149242485959808159617351624934256330070014945⟩
private def pick510 (s : State) : Option Offer :=
  if s.den=3843003579030306895236409940581302431381906448523417925469215 then some ⟨524287,7120009,7120009,95584813704853031355262221559487,[(1663,199823929096082216547649646653154),(3061,95584813704853031355262221559487),(8191,649117583396643152748686355676436),(74167,95584813704853031355262221559487),(95071,894813512360369681167379576346480),(524287,649039583206376793321535588270083)]⟩ else none
private def state511 : State := ⟨760567,[127,1663,3061,131071,149503,524221,524287,760567],0,212121511519451554293549601332581137759493334391429999077176431171781571189701345280,106109370178790137752645354602628456928269785437153905707033505441352313473526795645⟩
private def state512 : State := ⟨262111,[127,1663,3061,95071,131071,149503,262111],0,1014755709309870665025619078471289923922559136592797517435224719360,507613022255393241014586078192564062575347688061994391213713318905⟩
private def pick512 (s : State) : Option Offer :=
  if s.den=507613022255393241014586078192564062575347688061994391213713318905 then some ⟨524287,5763947,5763947,118072691133675748046737628722738,[(127,160521847008464453638539773147171),(1663,242273084970870922139451791077587),(3061,118072691133675748046737628722738),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715),(149503,118072691133675748046737628722738),(262111,118072691133675748046737628722738)]⟩ else 
  if s.den=266134908599213356151814291177344834675441313330958853386264114828745735 then some ⟨760567,18440053,18440053,36906875150623315829230491629473,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(3061,36906875150623315829230491629473),(95071,36906875150623315829230491629473),(131071,162260592151167408613834878265715),(149503,36906875150623315829230491629473),(262111,36906875150623315829230491629473),(524287,649039583206376793321535588270083)]⟩ else none
private def state513 : State := ⟨262111,[127,3061,95071,131071,242797,262111],0,1647987055256166910095316921384526507307827972806467062006619832320,824377564092645048852654836537861960636955061894330228848357241595⟩
private def state514 : State := ⟨95071,[73,127,1663,3061,8191,95071],0,197565842354585815254711679494552438539712787906560,98830498781793014224113260070076336172883578007335⟩
private def pick514 (s : State) : Option Offer :=
  if s.den=98830498781793014224113260070076336172883578007335 then some ⟨242797,1312615,524286,518480082767511362377200637554452,[(73,518480082767511362377200637554452),(127,518480082767511362377200637554452),(1663,518480082767511362377200637554452),(3061,518480082767511362377200637554452),(8191,2596485192636209709384415760037910),(95071,894813512360369681167379576346480)]⟩ else 
  if s.den=12953812305828392167368749110644975458516023452999405785 then some ⟨262111,4298617,524286,158321789040958272608783060892268,[(73,158321789040958272608783060892268),(127,180646395962105715919562489231936),(1663,222148536017229659858429074992822),(3061,158321789040958272608783060892268),(8191,649117583396643152748686355676436),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=1936633801158262114198130098288755765974521054293770163074855 then some ⟨524287,3578225,3578225,190196182141111005296410710579558,[(127,196583592512182082263376314075581),(1663,206211339467153293514615250149177),(3061,190196182141111005296410710579558),(8191,649117583396643152748686355676436),(95071,894813512360369681167379576346480),(131071,190196182141111005296410710579558),(149503,190196182141111005296410710579558)]⟩ else 
  if s.den=6289549664629437853168548622791173948752623096599020598365445 then some ⟨485593,3405257,524286,199857083868229894814620222457083,[(127,199857083868229894814620222457083),(3061,199857083868229894814620222457083),(95071,894813512360369681167379576346480),(242797,199857083868229894814620222457083),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=1015351925707861769066595034841516894275483719992517877488026503385 then some ⟨760567,4905853,4905853,138725056344304838919296851100826,[(127,170848029613778999074819384336215),(1663,231946902365556376703172179888543),(3061,138725056344304838919296851100826),(8191,649117583396643152748686355676436),(95071,138725056344304838919296851100826),(131071,162260592151167408613834878265715),(149503,138725056344304838919296851100826),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1648959562725107281753958614037282043700826209260171120983929225115 then some ⟨524287,3357067,3357067,202725990825287945378137884904751,[(127,202725990825287945378137884904751),(3061,202725990825287945378137884904751),(8191,649117583396643152748686355676436),(95071,894813512360369681167379576346480),(131071,202725990825287945378137884904751),(242797,202725990825287945378137884904751),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1780130891013647593371466065412365201202927789615986658369826122745 then some ⟨524287,3627417,3627417,187616900356886712205061953137326,[(73,187616900356886712205061953137326),(127,195293951620069935717701935354465),(1663,207500980359265440060289628870293),(3061,187616900356886712205061953137326),(95071,894813512360369681167379576346480),(131071,187616900356886712205061953137326),(262111,187616900356886712205061953137326),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=772243168079851302113672985864307979728421826463549344527435853600019295 then some ⟨1048447,5849041,5849041,116354926190785280343692105229479,[(127,159662964537019219787017011400542),(1663,243131967442316155990974552824217),(3061,116354926190785280343692105229479),(8191,116354926190785280343692105229479),(131071,162260592151167408613834878265715),(149503,116354926190785280343692105229479),(524287,649039583206376793321535588270083),(760567,447406756180184840583689788173240)]⟩ else 
  if s.den=800723220942373020268750025266205899446815301433274275151949144211268195 then some ⟨524287,8309929,8309929,81897779613024001399620768704948,[(127,81897779613024001399620768704948),(3061,81897779613024001399620768704948),(8191,649117583396643152748686355676436),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715),(485593,81897779613024001399620768704948),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=933181995818065355044783312276535498139800008800282142037288619891506645 then some ⟨524287,4386175,4386175,155161327088380405917855355717348,[(73,155161327088380405917855355717348),(127,179066164985816782574098636644476),(1663,223728766993518593203892927580282),(3061,155161327088380405917855355717348),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715),(524221,155161327088380405917855355717348),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1064411715183284058069750284466273138820902569719225313616290106428118485 then some ⟨524287,3578469,3578469,190183213503282249176044060983493,[(127,196577108193267704203192989277549),(1663,206217823786067671574798574947210),(3061,190183213503282249176044060983493),(95071,894813512360369681167379576346480),(149503,190183213503282249176044060983493),(524221,190183213503282249176044060983493),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=809656032843815858147174101010476108422324678690228919621756538399379429784865 then some ⟨1048573,6797005,6797005,100127149213790033540765265710933,[(127,151549076048521596385553591641269),(1663,251245855930813779392437972583490),(3061,100127149213790033540765265710933),(131071,162260592151167408613834878265715),(149503,100127149213790033540765265710933),(524287,100127149213790033540765265710933),(760567,447406756180184840583689788173240),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=848983455327138525824956788618857964436722255308249408934544118739052486827805247645 then some ⟨1048573,16222989,16222989,41950637693329936112682392551924,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(3061,41950637693329936112682392551924),(131071,162260592151167408613834878265715),(149503,41950637693329936112682392551924),(760567,447406756180184840583689788173240),(1048447,324558791698321576374343177838218),(1048573,41950637693329936112682392551924)]⟩ else none
private def state515 : State := ⟨8191,[73,127,1663,2971,3061,8191],0,2078065490939349285328084814609479536979476480,1039544117362739575939174512417838627687555385⟩
private def pick515 (s : State) : Option Offer :=
  if s.den=1039544117362739575939174512417838627687555385 then some ⟨149503,916989,524286,742173279986866720240645432893456,[(73,1401515539469095304137525360515694),(127,742173279986866720240645432893456),(1663,1401515539469095304137525360515694),(2971,1789612906711992886739846365271234),(3061,742173279986866720240645432893456),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=136254087006851638957923542517118526769635571867335 then some ⟨242797,2640485,524286,257742321521189072055606911178642,[(73,257742321521189072055606911178642),(127,257742321521189072055606911178642),(1663,257742321521189072055606911178642),(2971,1789612906711992886739846365271234),(3061,257742321521189072055606911178642),(8191,2596485192636209709384415760037910),(131071,257742321521189072055606911178642)]⟩ else 
  if s.den=155414964178081654821634407130004128355172592723655 then some ⟨149503,1134419,524286,599923603044269292851009384419282,[(127,599923603044269292851009384419282),(1663,599923603044269292851009384419282),(2971,1789612906711992886739846365271234),(3061,599923603044269292851009384419282),(8191,2596485192636209709384415760037910),(149503,599923603044269292851009384419282)]⟩ else none
private def state516 : State := ⟨2971,[73,127,1531,1663,2971],0,82844579972054959440447739498982277120,41461276566356687848411981342453122635⟩
private def state517 : State := ⟨1554733,[1663,9343,131071,380383,524221,1554733],0,5064490810297712367471681671739147516976117356316257728769249007340872082003066880,2533404019373425893015685298957526649996310616297320673925902021785346733068813365⟩
private def state518 : State := ⟨524221,[127,1663,6121,9343,131071,380383,524221],0,3257464498941756189465002805456848256342317950412261987432737051702009528320,1629478514557435838189377403681227998631476025978300244431617532904586660905⟩
private def state519 : State := ⟨4194271,[1663,9343,262111,380383,524287,1554733,4194271],0,21244526367298220061178233330876498807246644748850029937704652096257148553400323344957440,10627120807499677692520501288333030242819846201879198997776018406756043076050822972128505⟩
private def state520 : State := ⟨524287,[127,1663,6121,9343,131071,262111,380383,524287],0,3257874616519671950170399927640122044899300665721286044590144716098796257280,1629683667693156823738068697827481126697520074991435101326195366980618912035⟩
private def state521 : State := ⟨524287,[127,1663,6121,9343,11887,131071,524221,524287],0,4489803848797992210666661560074451235123457331501177791040461332134745866240,2245932131461643562663931119013783433325097786263016749571667139367287777545⟩
private def state522 : State := ⟨262111,[127,1663,6121,9343,11887,131071,262111],0,16335867690789686267478437390612475056414893539162704060444835840,8171713363261125755759173280340813833810126027477444965072048835⟩
private def pick522 (s : State) : Option Offer :=
  if s.den=3108380844257356798352941609895879788546197168709952948149001152003805 then some ⟨1554733,25285453,25285453,26915267598404384011896057977033,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(6121,54289667041901966808257021117234),(9343,26915267598404384011896057977033),(131071,162260592151167408613834878265715),(262111,26915267598404384011896057977033),(380383,223644715040928159507347932728133)]⟩ else none
private def state523 : State := ⟨1048447,[127,1663,9343,131071,380383,524287,783487,1048447],0,10210022670191058947580425194027615762856253119938555842015373213307254728095170560,5107358485067349980330594501514752333804538669124074502616617385793896921208795965⟩
private def pick523 (s : State) : Option Offer :=
  if s.den=5107358485067349980330594501514752333804538669124074502616617385793896921208795965 then some ⟨2096893,31681009,31681009,21481788469612092434516502137402,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,21481788469612092434516502137402),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,40564901414425672137713545389419),(783487,21481788469612092434516502137402),(1048447,21481788469612092434516502137402)]⟩ else none
private def state524 : State := ⟨11887,[127,1663,6121,8191,9343,11887],0,475494367382395305834922532944826399720115156874690560,237859917762156131098237725138541906723000953409128035⟩
private def pick524 (s : State) : Option Offer :=
  if s.den=31176537281003566259177116871633826256090457964287820675485 then some ⟨524287,3874493,3874493,175652590891731363800824834336657,[(127,225698428570994312509362125366158),(1663,213483135091843114262408188270628),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,175652590891731363800824834336657),(11887,175652590891731363800824834336657),(131071,175652590891731363800824834336657)]⟩ else 
  if s.den=11859024780559979544364569246982689732770456671829694092003010755 then some ⟨783487,5403265,5403265,125954350534700209396864528181301,[(127,238122988660252101110352201904997),(1663,238332255270358691464388341348306),(6121,199614662485975626193613507209845),(8191,649117583396643152748686355676436),(9343,125954350534700209396864528181301),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133)]⟩ else 
  if s.den=16345453201445516743325193073278283866326897934722568638488004195 then some ⟨783487,10833933,10833933,62817882835520297838905706253079,[(127,253907105585047078999841907387053),(1663,269900489119948647243367752312417),(6121,183830545561180648304123801727790),(8191,649117583396643152748686355676436),(9343,62817882835520297838905706253079),(11887,62817882835520297838905706253079),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=47436370555847212544165123610812563053040141733133758241060055235 then some ⟨524287,2906825,2906825,234126489844375539265951412576794,[(127,234126489844375539265951412576794),(1663,234126489844375539265951412576794),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,234126489844375539265951412576794),(380383,234126489844375539265951412576794),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=6217532525125449995376266916792813451925024417103574826413982499706685 then some ⟨1048573,8411669,8411669,80907217561922244791937154786231,[(127,249384771903446592261584045253765),(1663,260855821756747673766852028045841),(6121,188352879242781135042381663861078),(8191,80907217561922244791937154786231),(9343,80907217561922244791937154786231),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,80907217561922244791937154786231)]⟩ else 
  if s.den=9291391748246596693275563265610726630659126786441831535061162887402685 then some ⟨783487,13367241,13367241,50912879766428758703965105055227,[(127,126941941324840958967153511313416),(1663,275852990654494416810838052911343),(8191,649117583396643152748686355676436),(9343,50912879766428758703965105055227),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(783487,50912879766428758703965105055227)]⟩ else 
  if s.den=12806450092440943576677625545403582791576862282181981134863050942727965 then some ⟨783487,39293545,39293545,17320013601263946201004496154866,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(8191,649117583396643152748686355676436),(9343,17320013601263946201004496154866),(11887,17320013601263946201004496154866),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(783487,17320013601263946201004496154866)]⟩ else 
  if s.den=4871355905512963440527365237837251033008381605483228530022611906747691510595 then some ⟨1048573,11497689,11497689,59191436978498629326880316110789,[(127,131081219930875894278611116841197),(1663,271713712048459481499380447383562),(8191,59191436978498629326880316110789),(9343,59191436978498629326880316110789),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,59191436978498629326880316110789),(783487,59191436978498629326880316110789)]⟩ else 
  if s.den=6518753323370202671302260920110674885230436075038991716029260709869974768195 then some ⟨1554733,63132769,63132769,10779896789286668654225339219060,[(127,126232889364830498194117468361906),(1663,276562042614504877583874095862852),(6121,54289667041901966808257021117234),(9343,10779896789286668654225339219060),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=6519536732468368478001678329742190779725378628115546766457388871664937810505 then some ⟨1048573,21043621,21043621,32340666743707127538875045072497,[(127,255054073222538363621969868366343),(1663,276134769638584409029760515489680),(6121,182683577923689363681995840748499),(8191,32340666743707127538875045072497),(9343,32340666743707127538875045072497),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(1048573,32340666743707127538875045072497)]⟩ else 
  if s.den=5107972275911444613724100949534719827434697725206365389411400234894147130339130935 then some ⟨1048573,95038705,95038705,7160921793303864219601363621943,[(127,125720653932993276279275141032396),(1663,277074278046342099498716423192362),(8191,7160921793303864219601363621943),(9343,7160921793303864219601363621943),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(783487,7160921793303864219601363621943),(1048573,7160921793303864219601363621943)]⟩ else 
  if s.den=6835388728546263525655425639783210696430734046511860660651949990330489052610535735 then some ⟨2096893,14045737,14045737,48453472668744753438480957949273,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(6121,54289667041901966808257021117234),(9343,48453472668744753438480957949273),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(1048447,48453472668744753438480957949273),(1048573,48453472668744753438480957949273)]⟩ else 
  if s.den=10134920910703325309761778027106429896338971570253596707637320591238275481280116935 then some ⟨1554733,22796945,22796945,29853330516079103008177157722824,[(1663,199823929096082216547649646653154),(9343,29853330516079103008177157722824),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218),(1554733,29853330516079103008177157722824)]⟩ else 
  if s.den=10627204424098917930032836871217070515693844436335524660517388164316492236232336054883755 then some ⟨2096893,32658337,32658337,20838928015283721486698762856895,[(1663,199823929096082216547649646653154),(9343,20838928015283721486698762856895),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(1048447,20838928015283721486698762856895),(1048573,20838928015283721486698762856895),(1554733,20838928015283721486698762856895)]⟩ else 
  if s.den=14333078777167560163102182436081936026870731206992395036296449371074070180995664108971355 then some ⟨2096893,33741825,33741825,20169766568402181178011243163746,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(6121,54289667041901966808257021117234),(9343,20169766568402181178011243163746),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(1048573,20169766568402181178011243163746),(2096893,20169766568402181178011243163746)]⟩ else none
private def state525 : State := ⟨1048447,[127,743,1663,9343,97927,131071,1048447],0,6589503033876161723299305208047595193326959951583869353067585176862720,3296259875361753822165084045851799195775743199354399636961349325929995⟩
private def state526 : State := ⟨1048447,[127,1663,9343,97927,190207,524287,1048447],0,5013504772270067876261256980049267946129337593883458487633116965282816983040,2507901158804642987775280977331285787903384191460049337637047074820672335605⟩
private def state527 : State := ⟨97927,[127,743,1663,8191,9343,97927],0,47950798141929854166806837211958023915046330144939699077120,23986581043872244913952155784615768484998622960864106346635⟩
private def pick527 (s : State) : Option Offer :=
  if s.den=12575852615748647669201233899848847411694473036282559724158224245 then some ⟨524287,4976061,4976061,136767763466299333333483897175605,[(127,169869383174776246281912907373605),(743,136767763466299333333483897175605),(1663,232925548804559129496078656851154),(8191,649117583396643152748686355676436),(9343,136767763466299333333483897175605),(97927,136767763466299333333483897175605),(524287,649039583206376793321535588270083)]⟩ else none
private def state528 : State := ⟨524221,[127,1663,9343,12241,131071,190207,524221],0,1677373618072052631926918665113263916637614888068768875668863758178514370560,839070920686520931151236080983470163655103743095009087747140085045279492535⟩
private def state529 : State := ⟨524287,[127,1663,9343,12241,131071,190207,262111,524287],0,1677584800851090435517205178521509803720755394538570865562065769936967434240,839176560637544088143145946443543127215894395981948509479179265554288075645⟩
private def state530 : State := ⟨33554167,[127,8191,9343,190207,524287,3405823,6267367,33554167],0,5900253634979265279097827759853009295861619080333419432335320019702816877266673820067959926532548031844188160,2951475780947509839778572726304847902616377914167750771654953635614854625729613181804875350573649714173718665⟩
private def state531 : State := ⟨3405823,[127,8191,9343,131071,190207,524287,783421,3405823],0,6689326892009198476965829215633721893144851812089367794578230857288017785437121381662720,3346194245172525037554745076922493335542057298353640947734782055124190345371758982812535⟩
private def state532 : State := ⟨783421,[127,1663,8191,9343,131071,190207,524287,783421],0,1964084724286750717877914189234006775789016640933109812655683575336840008596193280,982492115759546235243212896537046504043826499014670153949510017145397851083793545⟩
private def state533 : State := ⟨4194271,[127,9343,190207,391711,524287,2096893,3405823,4194271],0,78734780308103578587475100465007326585125318063048355950575185954984124046852910609045400402410864640,39385392516381649146625234281659774936127917242242965804178794610394322291524290545213953994931635735⟩
private def state534 : State := ⟨1048447,[127,1663,9343,131071,190207,391711,524287,1048447],0,2628520390043929346709261899556070592940258148421970683564191627494197550404075520,1314862521290275562822595809578217581639039241241214977512604243371113284907157315⟩
private def state535 : State := ⟨1048447,[127,1663,9343,131071,190207,783421,1048447],0,3927689935701361115756346465824157592892537916475366815298511759175795046487162880,1964746238780951981838269557962674634361023182746155977351912080494158620708219145⟩
private def pick535 (s : State) : Option Offer :=
  if s.den=1964746238780951981838269557962674634361023182746155977351912080494158620708219145 then some ⟨3405823,42763757,42763757,15914521585226408590029852027818,[(127,50349321798248774266120179898552),(1663,50349321798248774266120179898552),(9343,15914521585226408590029852027818),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(783421,108588637370448275547773851864330),(1048447,15914521585226408590029852027818)]⟩ else none
private def state536 : State := ⟨190207,[127,1663,8191,9343,12241,131071,190207],0,12207526081714524434530034826997797560775920321476609883284439040,6106593460528866379526315653740704163309766342308465199117035485⟩
private def pick536 (s : State) : Option Offer :=
  if s.den=6106593460528866379526315653740704163309766342308465199117035485 then some ⟨524287,5566905,5566905,122251903677515051348415181301556,[(127,162611453280384105289378549436580),(1663,240183478698951270488613014788178),(8191,649117583396643152748686355676436),(9343,122251903677515051348415181301556),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(190207,122251903677515051348415181301556)]⟩ else 
  if s.den=1600605318532681695604022122317629708949286165748814121805765288008835 then some ⟨1566847,27153021,27153021,25064052130401141255212420557681,[(127,162528460052713954941769768315298),(1663,240266471926621420836221795909461),(9343,25064052130401141255212420557681),(12241,96800647554327117642289859718120),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(262111,25064052130401141255212420557681)]⟩ else 
  if s.den=3201607565640297767522713455152752563669187466309878293849473183324195 then some ⟨1048573,8772987,8772987,77575030470451731767840213927542,[(127,156207142635752046689042828480080),(1663,246587789343583329088948735744678),(8191,77575030470451731767840213927542),(9343,77575030470451731767840213927542),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(524287,77575030470451731767840213927542)]⟩ else 
  if s.den=1254104901144526678814089610231339859467421091615708736362070990113103747645 then some ⟨1689607,39869209,39869209,17069933186832899717843642567967,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(8191,17069933186832899717843642567967),(9343,17069933186832899717843642567967),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(391711,17069933186832899717843642567967),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=1873958568035343686269567806443887611258388056569531866991762178244735900535 then some ⟨1048447,27299017,27299017,24930008792693045574745391559833,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(8191,24930008792693045574745391559833),(9343,24930008792693045574745391559833),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=2507903641526976716712075250287011156578062180945032160308997924220779093245 then some ⟨1689607,35760117,35760117,19031390021511309007371234687615,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,19031390021511309007371234687615),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(262111,19031390021511309007371234687615),(1566847,19031390021511309007371234687615)]⟩ else 
  if s.den=2507906015770514170335323610118537330963840875782186049840267340924175661245 then some ⟨1689607,24323357,24323357,27979885089129634816721606925539,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,27979885089129634816721606925539),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(391711,27979885089129634816721606925539),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=3356715847372873273465886353914537967121268591490192967551598610636702275165 then some ⟨1566847,66561937,66561937,10224533186915472831368312116031,[(127,165955282850328738292816876851246),(1663,236839649129006637485174687373513),(9343,10224533186915472831368312116031),(12241,89947001959097550940195642646225),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=3357119249926143950984594215809887213944290909110948012216623644257801123735 then some ⟨1048573,66559825,66559825,10224857620071521025284384609839,[(127,165955242296184232268577367789520),(1663,236839689683151143509414196435239),(8191,10224857620071521025284384609839),(9343,10224857620071521025284384609839),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(1048573,10224857620071521025284384609839)]⟩ else 
  if s.den=3519761606227315846977944851783228819798249970784646110564482409951158814776589545 then some ⟨2096893,30166017,30166017,22560642786943895408092795772924,[(127,123337621893903373576757431451370),(1663,199823929096082216547649646653154),(9343,22560642786943895408092795772924),(12241,95548942882598494718730047325742),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(1048447,22560642786943895408092795772924),(1048573,22560642786943895408092795772924)]⟩ else 
  if s.den=5259460155308644369910203635971932070170058328770634380629319628280285049735454755 then some ⟨1689607,26959245,26959245,25244205979873580544512623215656,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,25244205979873580544512623215656),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218),(1566847,25244205979873580544512623215656)]⟩ else 
  if s.den=5514927913432451152889851957181996726614428571974010404399627570584743335456254998814615 then some ⟨2096893,39726521,39726521,17131244234597762208443805458413,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,17131244234597762208443805458413),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(1048447,17131244234597762208443805458413),(1048573,17131244234597762208443805458413),(1566847,17131244234597762208443805458413)]⟩ else 
  if s.den=7380563473766815008317123714090290029633211775988528936719889214049715260593327180783685 then some ⟨2096893,110339953,110339953,6167890372781624503018858589360,[(127,130160925043896092632375962285946),(1663,199823929096082216547649646653154),(9343,6167890372781624503018858589360),(12241,88725639732605775663111516491166),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(1048573,6167890372781624503018858589360),(2096893,6167890372781624503018858589360)]⟩ else none
private def state537 : State := ⟨306151423,[127,743,524221,16777183,54493183,67108351,200555743,306151423],0,33498703297524371683973292069545145396390416465578091775896525915900136137994671997892501801698439877202706878806028450547842982871040,16757010314475613841015427181571215316703050121611714236530756151668435130386880603484644474182565742957464833337428628289075921771645⟩
private def pick537 (s : State) : Option Offer :=
  if s.den=16757010314475613841015427181571215316703050121611714236530756151668435130386880603484644474182565742957464833337428628289075921771645 then some ⟨1604445943,19510712173,2147483646,34881593650060603911649392301,[(127,212274947676411470897510461175),(743,218383952803966281081812467430),(524221,107173900999558033409630526648),(16777183,34881593650060603911649392301),(54493183,34881593650060603911649392301),(67108351,34881593650060603911649392301),(200555743,34881593650060603911649392301),(306151423,34881593650060603911649392301)]⟩ else 
  if s.den=14434049155588816540066998960448878302040057903644328603868871097858601899458582256312160949523896001133539489636778619205485129343026185052150737301645 then some ⟨2147483647,49554500985,49554500985,13733661328723335280030349697,[(127,159704012702132058033561455671),(743,218383952803966281081812467430),(524221,54602966025278620545681521144),(16777183,13733661328723335280030349697),(54493183,13733661328723335280030349697),(306151423,13733661328723335280030349697),(536866807,13733661328723335280030349697),(1604445943,13733661328723335280030349697)]⟩ else none
private def state538 : State := ⟨783421,[127,743,1663,9343,131071,524221,524287,783421],0,1418840530845623594258277267816585503809679340464443429658817244799933592193959450378240,709744833890542528586427669008412278396667808557353410391742583600696128535387365996485⟩
private def pick538 (s : State) : Option Offer :=
  if s.den=29385075314180684641766169509887097961285191498034104241164052379537169393256203366668768194438828414294703055777246742570084552904805 then some ⟨536866807,14534858005,2147483646,46822936530082526040250037852,[(127,212274947676411470897510461175),(743,218383952803966281081812467430),(9343,46822936530082526040250037852),(524221,107173900999558033409630526648),(16777183,46822936530082526040250037852),(54493183,46822936530082526040250037852),(200555743,424174299692221682172916247037),(536866807,46822936530082526040250037852)]⟩ else none
private def state539 : State := ⟨391711,[127,743,1663,9343,131071,262111,391711],0,6589503033876161723299305208047595193326959951583869353067585176862720,3296275688737823947944855392047406514598483932093107658848823264817955⟩
private def pick539 (s : State) : Option Offer :=
  if s.den=1353733420608450197289705197741718330602642843628305508989813944653779568319236155 then some ⟨1689607,16573715,16573715,41062895907277090678025368172648,[(127,50349321798248774266120179898552),(743,41062895907277090678025368172648),(1663,199823929096082216547649646653154),(9343,41062895907277090678025368172648),(131071,162260592151167408613834878265715),(524221,41062895907277090678025368172648),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=1353903857133809077824863309574420479905741678714422753746497342915862066829423785 then some ⟨1689607,36826401,36826401,18480348754196124865059423397458,[(127,50349321798248774266120179898552),(743,18480348754196124865059423397458),(1663,199823929096082216547649646653154),(9343,18480348754196124865059423397458),(131071,162260592151167408613834878265715),(262111,18480348754196124865059423397458),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330)]⟩ else none
private def state540 : State := ⟨190207,[127,1663,8191,9343,12241,190207],0,93136032727924533344497946372969036565978396007359389368320,46589966205559325705352943471406368787220409871813484288035⟩
private def pick540 (s : State) : Option Offer :=
  if s.den=9568134073475648151109624632690220258237299567529878740240564198892995 then some ⟨524287,7472029,7472029,91081650491704050790856033195741,[(127,147026326687478605010598975383673),(1663,255768605291856770767392588841086),(8191,649117583396643152748686355676436),(9343,91081650491704050790856033195741),(190207,111813208351344461168567592149396),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1029964184448264091483536767393878693509586360539467312604482926039609131847093748610245 then some ⟨1048573,13653069,13653069,49847014897667105244011380508188,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(9343,49847014897667105244011380508188),(190207,111813208351344461168567592149396),(524221,49847014897667105244011380508188),(524287,49847014897667105244011380508188),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=1079992634779469623199166598796501563289427498829950858379620475206131066208302633261490430385 then some ⟨1689607,42778317,42778317,15909104929066679433105075519066,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,15909104929066679433105075519066),(190207,111813208351344461168567592149396),(524221,15909104929066679433105075519066),(783421,108588637370448275547773851864330),(1048573,15909104929066679433105075519066)]⟩ else none
private def state541 : State := ⟨12241,[127,743,1663,8191,9343,12241],0,489653604096171209121056666244159218150542542939095040,244943488964966198433038444807006938689009394353591005⟩
private def pick541 (s : State) : Option Offer :=
  if s.den=12575876970969642433720276493727491462008400761864659090419033405 then some ⟨524287,3925295,3925295,173379257824412414080151737605336,[(127,188175130353832786655246827588470),(743,173379257824412414080151737605336),(1663,214619801625502589122744736636288),(8191,649117583396643152748686355676436),(9343,173379257824412414080151737605336),(131071,173379257824412414080151737605336),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=16832227865642682800962706184066583057769627123659372651108913885 then some ⟨524287,4074637,4074637,167024629149020373330617970352583,[(127,184997816016136766280479943962094),(743,167024629149020373330617970352583),(1663,217797115963198609497511620262665),(8191,649117583396643152748686355676436),(9343,167024629149020373330617970352583),(12241,434353302010457266972471586144099),(131071,167024629149020373330617970352583),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4411912078091469231643135880611876151855054735009481824954808527311235 then some ⟨524287,13329581,13329581,51056723676601457084566215161868,[(127,156207142635752046689042828480080),(743,51056723676601457084566215161868),(1663,246587789343583329088948735744678),(9343,51056723676601457084566215161868),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(262111,51056723676601457084566215161868),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=6593368809478760922647902602066905316141998410235736520538523766807235 then some ⟨783421,11013289,11013289,61794867440768777331344815782419,[(127,132382935162010968280843366677012),(743,61794867440768777331344815782419),(1663,270411996817324407497148197547747),(8191,649117583396643152748686355676436),(9343,61794867440768777331344815782419),(131071,162260592151167408613834878265715),(391711,61794867440768777331344815782419),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2312816961489188092081196334470238328201608648241405571759634680995622922935 then some ⟨1048573,19540273,19540273,34828824236072695961143900848445,[(127,160087267026296066265286898242607),(743,34828824236072695961143900848445),(1663,242707664953039309512704665982152),(9343,34828824236072695961143900848445),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(524221,34828824236072695961143900848445),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=2425157419759602425277856284024461214517345385112435364596715416355623315170721755 then some ⟨1048573,76422517,76422517,8905290751440140697364746765192,[(127,166207419253458877126613944358532),(743,8905290751440140697364746765192),(1663,236587512725876498651377619866226),(9343,8905290751440140697364746765192),(12241,434353302010457266972471586144099),(131071,162260592151167408613834878265715),(524221,8905290751440140697364746765192),(1048573,8905290751440140697364746765192)]⟩ else 
  if s.den=5415630924685994583280535583525195161194055746699300650858811342095932014990247945 then some ⟨1048447,47678437,47678437,14274057134924052290697977680425,[(127,126660162340750966748231048735078),(743,14274057134924052290697977680425),(1663,276134769638584409029760515489680),(9343,14274057134924052290697977680425),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(783421,108588637370448275547773851864330),(1048447,324558791698321576374343177838218)]⟩ else none
private def state542 : State := ⟨524287,[1663,74167,97927,131071,380383,524221,524287],0,16251468384529100856418855903234334328174582840339283537523999270203454955401915053658603520,8129455149096797120188114088294569260796672481747254892050173027644698354141860859393360505⟩
private def pick542 (s : State) : Option Offer :=
  if s.den=3182999351835174541456975462072217032761346098165416051909385331933738939005256013115570322008380823049119292610514959885381495 then some ⟨15515139171,1117090021341,1117090021341,609229982221933663651507846,[(74167,4375511395399565030567387893),(97927,3733148759776203735566940416),(524221,2895462960309538945161970511),(3043063,6825092820804525282868130817),(16777183,609229982221933663651507846),(33554167,609229982221933663651507846),(54493183,609229982221933663651507846)]⟩ else none
private def state543 : State := ⟨97927,[1663,8191,11887,74167,97927],0,4524685263470642969034059966157571094647686758806654944616120320,2263419098138792126436137786484898199131336351862170392926159405⟩
private def pick543 (s : State) : Option Offer :=
  if s.den=59164578854096743034816092714614419624164139956213068878088224690981549699362355 then some ⟨524287,11254225,11254225,60471932437984572631767111006181,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(74167,60471932437984572631767111006181),(97927,60471932437984572631767111006181),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(524287,649039583206376793321535588270083)]⟩ else none
private def state544 : State := ⟨12241,[73,127,1663,8191,11887,12241],0,622966828499067137631755313389401197064816968157102080,311639008169383838250404366201529645745077027794192045⟩
private def pick544 (s : State) : Option Offer :=
  if s.den=23113330318898691131517740628068849235975127920411841401515 then some ⟨131071,1946169,524286,349694571150746377589381608104711,[(1663,349694571150746377589381608104711),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(12241,1737419861228656217422963965340524),(74167,349694571150746377589381608104711)]⟩ else 
  if s.den=30517873153003251128347348369017193618878158100801844390715 then some ⟨149503,1997145,524286,340768814403499458941012903351303,[(73,1401515539469095304137525360515694),(127,340768814403499458941012903351303),(1663,1401515539469095304137525360515694),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(97927,340768814403499458941012903351303)]⟩ else 
  if s.den=40846836439769309063318750682400692197452991110012545530195 then some ⟨242797,1039625,524286,654625209899605075798243804125081,[(73,654625209899605075798243804125081),(127,654625209899605075798243804125081),(1663,654625209899605075798243804125081),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(12241,1737419861228656217422963965340524),(131071,654625209899605075798243804125081)]⟩ else 
  if s.den=46590966638347391969950203960227286627826250886315093303635 then some ⟨149503,899675,524286,756456202341820020481561913872828,[(127,756456202341820020481561913872828),(1663,756456202341820020481561913872828),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(12241,1737419861228656217422963965340524),(149503,756456202341820020481561913872828)]⟩ else 
  if s.den=3029487318228370345299161781861612138208495991656300464337972565 then some ⟨380383,1513341,524286,449710100923636461925467700183592,[(1663,449710100923636461925467700183592),(8191,649117583396643152748686355676436),(11887,449710100923636461925467700183592),(12241,1737419861228656217422963965340524),(74167,449710100923636461925467700183592),(131071,449710100923636461925467700183592)]⟩ else 
  if s.den=4000008152037289128643615298075452584819979060430198546135405765 then some ⟨242797,2948817,524286,230792461465691810284174709676300,[(73,230792461465691810284174709676300),(127,230792461465691810284174709676300),(1663,230792461465691810284174709676300),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(97927,230792461465691810284174709676300),(131071,230792461465691810284174709676300)]⟩ else 
  if s.den=4562513589993445053441313623213177497603141270544178141945064645 then some ⟨149503,2523941,524286,269643677820470814066869714808523,[(127,269643677820470814066869714808523),(1663,269643677820470814066869714808523),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(97927,269643677820470814066869714808523),(149503,269643677820470814066869714808523)]⟩ else 
  if s.den=6106724588254831012893343183270950685595814529920205594400743085 then some ⟨149503,7731049,524286,88030063428892628532913090431006,[(127,156207142635752046689042828480080),(1663,246587789343583329088948735744678),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(12241,1737419861228656217422963965340524),(131071,162260592151167408613834878265715),(149503,88030063428892628532913090431006)]⟩ else 
  if s.den=9917489347066668932646602709434840863464993882537716017094755415 then some ⟨262111,1048859,524286,648861986064739804803838471008531,[(127,648861986064739804803838471008531),(8191,649117583396643152748686355676436),(11887,1789161248013515168769156308299385),(12241,1737419861228656217422963965340524),(131071,648861986064739804803838471008531),(242797,1401515539469095304137525360515694)]⟩ else 
  if s.den=971189979290197688567283863526825661236536455935270916406038113524705 then some ⟨262111,9459049,524286,71948536670216733936651476788369,[(127,71948536670216733936651476788369),(8191,649117583396643152748686355676436),(11887,1789161248013515168769156308299385),(97927,71948536670216733936651476788369),(131071,162260592151167408613834878265715),(242797,1401515539469095304137525360515694)]⟩ else 
  if s.den=1152365474569662197055931056069865609968162330794198539526271018192395 then some ⟨380383,3456393,524286,196900275472689861056526041704036,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(74167,196900275472689861056526041704036),(131071,196900275472689861056526041704036),(380383,223644715040928159507347932728133)]⟩ else 
  if s.den=2599483050248991660604933682772675573563673011545843282956723436581065 then some ⟨380383,1198757,524286,567725347040206586428066084171802,[(127,567725347040206586428066084171802),(11887,567725347040206586428066084171802),(12241,1737419861228656217422963965340524),(131071,567725347040206586428066084171802),(242797,1401515539469095304137525360515694),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=988799161102862194835886489054118652698870631150842505500927330977015247895 then some ⟨380383,2659413,524286,255907876603550079256869547852679,[(127,255907876603550079256869547852679),(12241,1737419861228656217422963965340524),(131071,255907876603550079256869547852679),(242797,1401515539469095304137525360515694),(262111,1298242596318104854692207880018955),(380383,255907876603550079256869547852679)]⟩ else none
private def state545 : State := ⟨783487,[1663,11887,16381,18541,131071,783487],0,1587370557398263255586363804878530987147509568232286720919477587804160,794048240007804716552242779264141570709699184239325513132063764226165⟩
private def state546 : State := ⟨18541,[1663,6121,11887,16381,18541],0,15457385754065887301934969042299571127926494773281093058560,7732296157954844199726921199383783546342776736865645862645⟩
private def pick546 (s : State) : Option Offer :=
  if s.den=1542050755113213384504607640699555662933691669168846704715777281841045 then some ⟨783487,43307041,43307041,15714874951670720863306020258081,[(1663,199823929096082216547649646653154),(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(380383,223644715040928159507347932728133),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1208176719971386214985361526588772767684929284802092198137650195217794823915 then some ⟨1048573,10135821,10135821,67144509935788815422721969425421,[(1663,199823929096082216547649646653154),(16381,67144509935788815422721969425421),(18541,286765355905741304073302647455653),(380383,223644715040928159507347932728133),(524287,67144509935788815422721969425421),(783487,67144509935788815422721969425421)]⟩ else none
private def state547 : State := ⟨131071,[73,127,1663,6121,16381,23773,131071],0,2597715903794105852171395885892156611135539376873221628404695040,1299469016827404361052075317948941232787209244048776650562212635⟩
private def pick547 (s : State) : Option Offer :=
  if s.den=101855603391732984029365685855350399030745325076441647889991340909380926235 then some ⟨1048573,8670055,8670055,78496011137400734704306860206024,[(127,249987573509576969783491618898816),(1663,262061424969008428810667175335944),(6121,187750077636650757520474090216026),(16381,78496011137400734704306860206024),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(149503,78496011137400734704306860206024),(524287,78496011137400734704306860206024)]⟩ else 
  if s.den=79802541134578700458215633113750918085401562508166037380385645715068133753081445 then some ⟨1048573,11985947,11985947,56780222192028458571254254241533,[(127,129875612537640808900798085906569),(1663,272919319441694566877193478318190),(16381,56780222192028458571254254241533),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(149503,56780222192028458571254254241533),(524287,56780222192028458571254254241533),(783487,56780222192028458571254254241533)]⟩ else 
  if s.den=106803035615279630262624065314402333962865717751379648052951890311372285965012655 then some ⟨1048573,65575405,65575405,10378353497654752218865430032244,[(127,254790243823124139790493089531405),(1663,276662428437412856692714073159556),(6121,182947407323103587513472619583437),(16381,20286125313283573620623992977273),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(149503,10378353497654752218865430032244),(1048573,10378353497654752218865430032244)]⟩ else 
  if s.den=83678789965108591675572541060985141429563772603875186314063117684386138213869870027985 then some ⟨1689607,33563125,33563125,20277156368540680491663074128632,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(149503,20277156368540680491663074128632),(783487,20277156368540680491663074128632),(1048573,20277156368540680491663074128632)]⟩ else none
private def state548 : State := ⟨11887,[73,127,1663,6121,8191,11887],0,50887667742122785299114140940156934901553420042240,25458623328926054917931898227393974817831633673245⟩
private def state549 : State := ⟨4194271,[743,1663,16381,18541,1048573,1566847,4194271],0,7537754899403664687107240181092007498165671846931098469808262802669620498812949086863360,3770600892080321014443846955444890376331586415071165540077352131015812782691850376804095⟩
private def pick549 (s : State) : Option Offer :=
  if s.den=126497200889966636444693323045341395028710068218108586963025011491380088772014829002081921835265 then some ⟨607551487,6563782251,2147483646,103684843253018042101218572991,[(743,218383952803966281081812467430),(1663,103684843253018042101218572991),(18541,280044057106302832863506574356),(1048573,316913557049165736464488099147),(1566847,103684843253018042101218572991),(4194271,103684843253018042101218572991),(33548287,103684843253018042101218572991)]⟩ else 
  if s.den=126519372023212068732258252865439410984122897946229205416400666321910461751177057082297529913865 then some ⟨1073733343,6557536957,2147483646,103783591050202437605072458133,[(743,218383952803966281081812467430),(1663,103783591050202437605072458133),(16381,103783591050202437605072458133),(18541,280044057106302832863506574356),(1048573,316913557049165736464488099147),(1566847,103783591050202437605072458133),(33554167,103783591050202437605072458133)]⟩ else 
  if s.den=135848068276744168157833425788547587919933199134652518975985594477252434242764975685877152915056768500695 then some ⟨2147477503,15794543873,2147483646,43088596879664821639939814859,[(743,218383952803966281081812467430),(1663,86219216592354763622080349667),(16381,43088596879664821639939814859),(18541,280044057106302832863506574356),(1048573,43088596879664821639939814859),(1566847,43088596879664821639939814859),(1073733343,43088596879664821639939814859)]⟩ else 
  if s.den=291730670450316079205396235102325980102971110404485352223209661391980647788324625801763180706775280323121552364585 then some ⟨2147477503,17591552381,2147483646,38687019718449083639558826203,[(743,218383952803966281081812467430),(1663,86219216592354763622080349667),(16381,38687019718449083639558826203),(18541,280044057106302832863506574356),(1566847,38687019718449083639558826203),(1073733343,38687019718449083639558826203),(2147477503,38687019718449083639558826203)]⟩ else none
private def state550 : State := ⟨4746493,[743,1663,12241,16381,1048573,4194271,4746493],0,54191503938331011134948802411240498930767733287879340129553580440586882045820602384272683171840,27108142554722037335454834993568031860726019307280040340972817605982040876502227915160910840835⟩
private def state551 : State := ⟨2373247,[743,1663,16381,131071,524287,1566847,2373247],0,4067517771386568086122643342891713491079881264126806786769869678590003727050997760,2034690456609182905535215763863777693914120684279709899873801779451750765218737355⟩
private def pick551 (s : State) : Option Offer :=
  if s.den=40506776197211410205055253039289672742749413892550932904177616958933848955890420888375084680065 then some ⟨4746493,201723873,201723873,3373744137075322398389352830161,[(743,3373744137075322398389352830161),(1663,12488988692968542870679660711749),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(1566847,3373744137075322398389352830161),(4194271,20282570392060316055143472046468),(4746493,3373744137075322398389352830161)]⟩ else none
private def state552 : State := ⟨524287,[743,1663,12241,16381,18541,131071,524287],0,1093854273738776294562877884384667382798822205834361778076409858621440,547178238686992118492241468341234173002498248969571510690237622747595⟩
private def state553 : State := ⟨783421,[1663,16381,18541,190207,524287,783421],0,487125607259836779004937501132488295212258120500362876506749017007154268460810240,243674271566310462034475032741659851399882434227486222092835034188699980494152065⟩
private def state554 : State := ⟨391711,[1663,16381,18541,190207,391711],0,1185974303778817169899455525849493274760294471724329940843220529315840,593260424736011324163039646065934076459366768947958723784906364255595⟩
private def pick554 (s : State) : Option Offer :=
  if s.den=464772675207110727587132682560620140113873573495978771346295128791482490495 then some ⟨783421,72550849,72550849,9380520603444308789918491716941,[(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(190207,111813208351344461168567592149396),(783421,108588637370448275547773851864330)]⟩ else none
private def state555 : State := ⟨18541,[743,1663,12241,16381,18541],0,15917674663633461671457595139285947993613404190318568407040,7962567281023407743657545419505080709243873983004321612235⟩
private def pick555 (s : State) : Option Offer :=
  if s.den=1043661656091019076368938135679950433641303806826359438037253685 then some ⟨524287,16962825,16962825,40120954725517531833686264809284,[(743,40120954725517531833686264809284),(1663,199823929096082216547649646653154),(12241,434353302010457266972471586144099),(16381,40120954725517531833686264809284),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=832621020225264121668063651633036553405049151060453250178136380131323412895 then some ⟨1048573,58466377,58466377,11640275467075323085724111395915,[(1663,199823929096082216547649646653154),(12241,434353302010457266972471586144099),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(190207,111813208351344461168567592149396),(1048573,11640275467075323085724111395915)]⟩ else none
private def state556 : State := ⟨24481,[73,127,743,1663,16381,24481],0,21016962092281005751301091802394487044528279656314269859840,10513543476982581574482518171344796981985830266864181942135⟩
private def pick556 (s : State) : Option Offer :=
  if s.den=20544767009141939281908006627179407865831468991282904497166672243678785323122295 then some ⟨1048573,13309887,13309887,51132269856376461116968852918401,[(127,127051636369814810173655385245003),(1663,275743295609520565604336178979756),(16381,51132269856376461116968852918401),(24481,54296319916666620946153961488267),(131071,162260592151167408613834878265715),(149503,51132269856376461116968852918401),(190207,111813208351344461168567592149396),(524287,51132269856376461116968852918401)]⟩ else 
  if s.den=21542687977076990698648124233081393244098500934596489017307549014570994962622314235035 then some ⟨1689607,38993753,38993753,17453173431187219320149799760581,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(16381,20286125313283573620623992977273),(24481,54296319916666620946153961488267),(131071,162260592151167408613834878265715),(149503,17453173431187219320149799760581),(190207,111813208351344461168567592149396),(1048573,17453173431187219320149799760581)]⟩ else none
private def state557 : State := ⟨12241,[73,127,743,1663,8191,12241],0,52402997013716953030935002808664299887686487900160,26216792140101273513115535139356410006315893648035⟩
private def state558 : State := ⟨1048573,[127,1663,9343,23773,131071,783421,1048573],0,373552489385356801036657025291844527228252842546299888069531919055622355084080568074240,186861820672552396457821609611262912552036636192446667392364017805267109265057847861055⟩
private def state559 : State := ⟨23773,[127,1663,9343,12241,23773],0,16893127762402937742096665779655196192318499654227921469440,8450554884792107098277265411743969375986517187901679001305⟩
private def pick559 (s : State) : Option Offer :=
  if s.den=580712171664563621465969186249654189605375627795755824729070044896985 then some ⟨524287,37834957,37834957,17987723201109411249674453571166,[(127,164297542285036887443154260061927),(1663,238497389694298488334837304162832),(9343,17987723201109411249674453571166),(12241,434353302010457266972471586144099),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=227471345474897880728056255915038292264511292539503309860448756356642891335 then some ⟨1048573,22812833,22812833,29832539160825703976649862595476,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(9343,29832539160825703976649862595476),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(391711,29832539160825703976649862595476),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=178205828943289972617854560065215213964155701312590222514182625153677530572557035 then some ⟨3042943,38304601,38304601,17767179818473423778170909934907,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,17767179818473423778170909934907),(23773,17767179818473423778170909934907),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=238520311138650095488660132433599447234675399552024604130300333799154106495814955 then some ⟨1689607,32690949,32690949,20818139413507907859351198855180,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(9343,20818139413507907859351198855180),(23773,223653534586553712468640287873886),(131071,162260592151167408613834878265715),(391711,20818139413507907859351198855180),(1048573,20818139413507907859351198855180)]⟩ else none
private def state560 : State := ⟨6121,[73,127,743,1663,6121],0,522533100914964486442906221209118509629440,261472323962851122661028989362872157633485⟩
private def pick560 (s : State) : Option Offer :=
  if s.den=238520583158205231783495200378209467184567460131819131909366876793536122820115655 then some ⟨1048573,10769137,10769137,63195846969156110366759120518528,[(127,133083424926204634798550519045066),(1663,269711507053130740979441045179692),(9343,63195846969156110366759120518528),(24481,63195846969156110366759120518528),(131071,162260592151167408613834878265715),(380383,223644715040928159507347932728133),(1048573,63195846969156110366759120518528)]⟩ else none
private def state561 : State := ⟨262111,[6121,9343,26407,95071,131071,262111],0,20346705745892269468227719312576213655093145970589154480325026475440865280,10178034445115463990077277508507555670848453504128413006144376217310570045⟩
private def state562 : State := ⟨783487,[8191,9343,26407,131071,524287,760567,783487],0,24251997562069440696669593185142565864740674266050882676328946008415030169815199252480,12131570631639314723388197555571895160440039742274295816804526995302122743285995655685⟩
private def pick562 (s : State) : Option Offer :=
  if s.den=111865526238532911820316626044811827489383750260641438986670710466673858141735797466848005578686960413585 then some ⟨4194271,62207199,62207199,10940288982339116842839189960370,[(9343,10940288982339116842839189960370),(26407,50336206021536738157749478887767),(524287,40564901414425672137713545389419),(760567,27962887793237336150259506862255),(783487,10940288982339116842839189960370),(2096893,10940288982339116842839189960370),(4194271,20282570392060316055143472046468)]⟩ else none
private def state563 : State := ⟨524287,[6121,8191,9343,26407,95071,131071,524287],0,40698379555695146254113411453699021429013075763903394824276063212504350720,20358592905777518947948180706276733292391861243209835793814134369961988765⟩
private def pick563 (s : State) : Option Offer :=
  if s.den=20358592905777518947948180706276733292391861243209835793814134369961988765 then some ⟨783487,44637697,44637697,15246412328169101710752443497781,[(6121,54289667041901966808257021117234),(8191,649117583396643152748686355676436),(9343,15246412328169101710752443497781),(26407,50336206021536738157749478887767),(95071,15246412328169101710752443497781),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state564 : State := ⟨26407,[2971,6121,8191,9343,26407],0,6229377411081857402476783397464398033608272402222059356160,3116190462692753864760129798455393631133102936304443217795⟩
private def pick564 (s : State) : Option Offer :=
  if s.den=3116190462692753864760129798455393631133102936304443217795 then some ⟨131071,2249557,524286,302532780383816425601462516781543,[(2971,1789612906711992886739846365271234),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(9343,302532780383816425601462516781543),(26407,302532780383816425601462516781543)]⟩ else 
  if s.den=155324922414397684826911984392251018855367405781674327607282574863715 then some ⟨524287,2566507,2566507,265171586846198715579871480912983,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,265171586846198715579871480912983),(26407,265171586846198715579871480912983),(95071,894813512360369681167379576346480),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=155325258962967655644329378486269252037879568156791448487150096723715 then some ⟨380287,4373073,524286,155626200121030892218526700757920,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,155626200121030892218526700757920),(26407,155626200121030892218526700757920),(131071,162260592151167408613834878265715),(380287,155626200121030892218526700757920)]⟩ else 
  if s.den=40712370738960191567666727141037306803199206096840439683472442980103202365 then some ⟨524287,7396121,7396121,92016441299686271618156222006582,[(6121,868636751444029538404960924462641),(9343,92016441299686271618156222006582),(26407,92016441299686271618156222006582),(95071,894813512360369681167379576346480),(262111,92016441299686271618156222006582),(524287,649039583206376793321535588270083)]⟩ else none
private def state565 : State := ⟨4194271,[3301,12241,16381,95071,149503,524287,4194271],0,20741371823355810116145964086960176412628351070508170343955227276245842475022727249920,10375428630093338761131895379394363140219455843067340004493601037803958246520344961345⟩
private def state566 : State := ⟨1521133,[73,3301,16381,131071,783421,1048573,1521133],0,12313891439913126859185168496821567946531874030286370879668932054622082283295120240206503498616804474880,6159762471595455217526523654077100994748007118008984549736635004255184363603255045098165270119149738045⟩
private def state567 : State := ⟨131071,[73,3301,12241,16381,95071,131071],0,63089655474505566838975370080989345607010527172759576303667700039680,31559532620628566630476948777814259559824846067286066059844981750495⟩
private def pick567 (s : State) : Option Offer :=
  if s.den=16546252679071489312992868043873904701841889070079209716317945947021772065 then some ⟨524287,30859597,30859597,22053584622050538343930713510729,[(73,22053584622050538343930713510729),(3301,22053584622050538343930713510729),(12241,434353302010457266972471586144099),(16381,22053584622050538343930713510729),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2473714414279224866760372751163280374639467941644052090218681872917595989033695 then some ⟨4194271,231762361,231762361,2936476530983721411634865140434,[(3301,2936476530983721411634865140434),(12241,6786761816312516429798292440262),(16381,20286125313283573620623992977273),(95071,13981424939254420820927395231228),(131071,10141282475904666512092000695347),(149503,2936476530983721411634865140434),(524287,40564901414425672137713545389419)]⟩ else none
private def state568 : State := ⟨16381,[73,2971,3301,12241,16381],0,5062856282140266276495288180004049383242619569095332331520,2532654149059316627389211957711798891894519290516568397695⟩
private def pick568 (s : State) : Option Offer :=
  if s.den=240781962605218291082519770031618432451303843468700674137261345 then some ⟨149503,10159597,524286,66987374975786630801078941897355,[(73,66987374975786630801078941897355),(3301,66987374975786630801078941897355),(12241,1737419861228656217422963965340524),(16381,66987374975786630801078941897355),(95071,894813512360369681167379576346480)]⟩ else 
  if s.den=331957511971353689668531400509243192559506537927297136454281345 then some ⟨149503,9884161,524286,68854072069635139181438790289185,[(73,68854072069635139181438790289185),(2971,1789612906711992886739846365271234),(3301,68854072069635139181438790289185),(12241,1737419861228656217422963965340524),(16381,68854072069635139181438790289185),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=378639393246815013744569355313787069734906317490098525160595585 then some ⟨149503,2749733,524286,247502115238780247728324610012513,[(2971,1789612906711992886739846365271234),(3301,247502115238780247728324610012513),(12241,1737419861228656217422963965340524),(16381,247502115238780247728324610012513),(149503,247502115238780247728324610012513)]⟩ else 
  if s.den=18873087214404596491675296222377798099041496148225405240050673855525600545 then some ⟨524287,8060401,8060401,84433111186636611122293942306784,[(3301,84433111186636611122293942306784),(12241,434353302010457266972471586144099),(16381,84433111186636611122293942306784),(95071,894813512360369681167379576346480),(149503,84433111186636611122293942306784),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10687113835545543697461508965067705180678342000652726957958208800044474331888775978265 then some ⟨16777183,94985369,94985369,7164942780207306737174956017317,[(2971,17348475514640591289083231492137),(3301,17348475514640591289083231492137),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(149503,7164942780207306737174956017317),(524287,7164942780207306737174956017317),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=179299664560779491446808371363081497206288607881536919622698175390556554004900730233355927495 then some ⟨16777183,225421957,225421957,3019070293324961804527095001946,[(2971,19334259765624364454829105709977),(3301,15362691263656818123337357274297),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(149503,3019070293324961804527095001946),(4194271,20282570392060316055143472046468),(16777183,3019070293324961804527095001946)]⟩ else none
private def state569 : State := ⟨26407,[73,8191,12241,23767,26407],0,193979943227452770643878291410168207638015300164653493874851840,97035111518247615903997942226732892670190553366175213492424555⟩
private def pick569 (s : State) : Option Offer :=
  if s.den=50874247512567487799459369136227108099376194652691904156302792667285 then some ⟨524287,10240901,10240901,66455552479403611745367835785498,[(73,66455552479403611745367835785498),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(23767,66455552479403611745367835785498),(26407,66455552479403611745367835785498),(524287,649039583206376793321535588270083)]⟩ else none
private def state570 : State := ⟨97927,[73,3301,8191,47533,97927],0,34192634452661602949827864624758843519422780182467158490162879528960,17104387195111882976343019836213460410109444235857596765206063511215⟩
private def state571 : State := ⟨149503,[3301,8191,12241,47533,131071,149503],0,6842084242947180883011428000468700072117572261457279299956840922779484160,3422642899383758705575408638416706936602977296331868928714647314513682585⟩
private def pick571 (s : State) : Option Offer :=
  if s.den=1794447177789212700470014268809580029670765157761946565029016296584435101441895 then some ⟨524287,4108915,4108915,165631251520626960384127979007485,[(3301,165631251520626960384127979007485),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(47533,165631251520626960384127979007485),(131071,165631251520626960384127979007485),(149503,165631251520626960384127979007485),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=550670301771440636771776955401135253369515861730756143108628673099809103592396303107852245 then some ⟨783421,43794613,43794613,15539918890067071192677264093270,[(3301,15539918890067071192677264093270),(8191,649117583396643152748686355676436),(47533,15539918890067071192677264093270),(131071,162260592151167408613834878265715),(149503,15539918890067071192677264093270),(524287,649039583206376793321535588270083),(783421,108588637370448275547773851864330)]⟩ else none
private def state572 : State := ⟨23767,[73,3301,8191,12241,23767],0,7345499213399453599056281861942146608528298249191665172480,3674598080745545344188962859345358907493867283908630798365⟩
private def pick572 (s : State) : Option Offer :=
  if s.den=174664670572078006845333971593262944949905993606028947738683545 then some ⟨149503,2241193,524286,303661814864617606304655250513248,[(73,303661814864617606304655250513248),(3301,303661814864617606304655250513248),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(47533,303661814864617606304655250513248)]⟩ else 
  if s.den=481633245041399373808191550937255537364128678769188147372498915 then some ⟨131071,1666901,524286,408281435935233662303129708881054,[(73,4552211568018333714109170545300641),(3301,408281435935233662303129708881054),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(23767,408281435935233662303129708881054),(131071,408281435935233662303129708881054)]⟩ else 
  if s.den=22893473036552836435224768990700567457529128487935820209056990926695 then some ⟨262111,3687173,524286,184576295672016725802328563065399,[(73,184576295672016725802328563065399),(3301,184576295672016725802328563065399),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(47533,184576295672016725802328563065399),(131071,184576295672016725802328563065399)]⟩ else none
private def state573 : State := ⟨2096893,[73,2971,24481,26407,131071,2096893],0,57576383391001100948871718601879193636976835231136041171272507128607483877130240,28801364346431171255522371560355791160253484682827226581769584646517322275609465⟩
private def state574 : State := ⟨26407,[73,2971,8191,24481,26407],0,199807176459714689115761878589016242822025015930286386614108160,99950206802634740814817756706889718746957333149212580532168365⟩
private def state575 : State := ⟨48676351,[52813,97927,131071,524287,1048447,38273023,48676351],0,538654516289186067790726739081406502233041663647838985386203847906485190193732633363602430070558587617280,269450415209042978627984180927091512701043705583731834783244633492816018189468462525155507578819307547455⟩
private def state576 : State := ⟨1048447,[73,52813,95071,97927,131071,524287,1048447],0,289134226540539336867727403853868992048096633803093298478256387870740071428810106847887360,144633227184812208772518373135839608844874228704154624024516275829473519295121124223446335⟩
private def pick576 (s : State) : Option Offer :=
  if s.den=23688363598696254964715235422062720403325722896314508413702085728447511831428149436777086808840207284011739072705 then some ⟨108161023,1752609999,1752609999,388314989775358988424183476808,[(73,687078021699096638232415570314),(52813,692022029862539363402142226312),(524287,388314989775358988424183476808),(1048447,388314989775358988424183476808),(48676351,1747678090478765314300880532996),(50138623,388314989775358988424183476808),(67108351,1267660295320767004035539524237)]⟩ else none
private def state577 : State := ⟨38273023,[8191,52813,95071,97927,131071,1048573,38273023],0,11067371082255525948768442431814128903733386125671777379223793577903319238805617471545464397496320,5536216080644697988682654947668761112216017851493646862193843845820250715660340836924054132774595⟩
private def pick577 (s : State) : Option Offer :=
  if s.den=5261522705785888222863301972787026391682634239805172823447925435680958663841396749368017346233183257392938213825096075045 then some ⟨778821613,5247328935,2147483646,129697364558655579484221759554,[(8191,158476879433362409020044907229),(52813,393258997938801713593910132806),(131071,158476879433362409020044907229),(1048573,316913557049165736464488099147),(38273023,129697364558655579484221759554),(50138623,129697364558655579484221759554),(389410807,129697364558655579484221759554)]⟩ else 
  if s.den=4097787600556289898368100320952073999843838982734093504101477509320771979959281392515756000205307258647362314500600225046515947585 then some ⟨778821613,12910994833,2147483646,52712028983419617710162955873,[(8191,158476879433362409020044907229),(52813,393258997938801713593910132806),(131071,158476879433362409020044907229),(1048573,316913557049165736464488099147),(38273023,52712028983419617710162955873),(50138623,52712028983419617710162955873),(778821613,109229880549735188208339370919)]⟩ else none
private def state578 : State := ⟨1048573,[73,8191,52813,95071,97927,131071,1048573],0,289168974007790080782967199869394404365157718545359190306566671551830324115638666846535680,144650608880429904601020278635130575189109515898277668377380167901036997147059453258344765⟩
private def pick578 (s : State) : Option Offer :=
  if s.den=23691210412901871202947167145519585559858021659232362752605365019438648614203778483194343868985273144391696742595 then some ⟨108161023,1742885291,1742885291,390481655537637403198871344921,[(73,770762550078539377202245099756),(8191,390481655537637403198871344921),(52813,608337501483096624432312696870),(1048573,555684046534244466363842535692),(48676351,1747678090478765314300880532996),(50138623,390481655537637403198871344921),(67108351,1267660295320767004035539524237)]⟩ else none
private def state579 : State := ⟨97927,[73,8191,52813,95071,97927],0,4013033316137133695582938621386585949901262992317121722426372780059525120,2007455344191622524392466176951774256656519293372863552865381885452710465⟩
private def pick579 (s : State) : Option Offer :=
  if s.den=1052482740040193198446152914515514869699676530764578513541132472578345211563455 then some ⟨524287,7391065,7391065,92079386914047830309535799626108,[(73,92079386914047830309535799626108),(8191,649117583396643152748686355676436),(52813,92079386914047830309535799626108),(95071,894813512360369681167379576346480),(97927,92079386914047830309535799626108),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10707798101003243806062142607300797009795864274760152289565444823654173997525519051984627266525864445765 then some ⟨24338143,1275835105,1275835105,533426875600728141844591441042,[(73,17781839485836183171706410193153),(52813,6292144076096811723235651516529),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(2096893,533426875600728141844591441042),(24338143,533426875600728141844591441042)]⟩ else none
private def state580 : State := ⟨262111,[12241,52813,95071,131071,149503,262111],0,210482272146246911707294881201507305785156073168331129488476988460311972810053386240,105289535768086125887556508623574604194314662217524552307073415645606239598841030185⟩
private def state581 : State := ⟨524287,[8191,52813,95071,131071,149503,391711,524287],0,164916995043022803301919476352737874600013120879996568244465125641813894971969334537093120,82496366416573690554347637000194515021143322444715415477724991217936133271325298070595095⟩
private def state582 : State := ⟨760567,[8191,12241,52813,131071,149503,524287,760567],0,320211249810783860238476973620029868395103492671802829416909238622107850847154983330119680,160179351400277761165370692245882657638120740346351951830933681708330966130060345452791215⟩
private def state583 : State := ⟨149503,[8191,12241,52813,95071,131071,149503],0,803024173430620924289215607074484593552206969418916835125736282430075589099520,401698271984335361307066504738735132040679949401301556619422365507766707993335⟩
private def state584 : State := ⟨783421,[73,52813,131071,524221,524287,760567,783421],0,90312644641880676091663906356300155814530438837490154772122461028668556669776277671180637122999221558968320,45176986846580075581863487445968708754148738376110361733322745826478481181673983945398488682694639450495705⟩
private def state585 : State := ⟨760567,[73,52813,131071,391711,524221,524287,760567],0,115279689160989448970878921393961563262878038703904351386765320642857306368440352289290621303715266560,57666295448526495437144890736869076466100268407548893549346706083291718222608257814634135008756006605⟩
private def state586 : State := ⟨391711,[73,52813,95071,131071,262111,391711],0,551479771691397355781035239894617065521424548727213475185883308164100783212299550720,275867837737388443426156314919761020070227290769340815293044518945814235965175406345⟩
private def state587 : State := ⟨149503,[8191,12241,52813,95071,149503],0,6126588237233130831063961845966221569459586863852820092206850299301724160,3064737981585059710439887578020577641436167797615807895105876704288261385⟩
private def pick587 (s : State) : Option Offer :=
  if s.den=3064737981585059710439887578020577641436167797615807895105876704288261385 then some ⟨391711,11924017,524286,57075122741092781646214460685819,[(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(52813,57075122741092781646214460685819),(95071,894813512360369681167379576346480),(149503,57075122741092781646214460685819)]⟩ else 
  if s.den=421160552976955777274983323822417304432137172296231011859363244871771471496803771945 then some ⟨524287,7649313,7649313,88970700223912516970706939938729,[(12241,434353302010457266972471586144099),(52813,88970700223912516970706939938729),(95071,894813512360369681167379576346480),(149503,88970700223912516970706939938729),(262111,88970700223912516970706939938729),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=629402128743762468847782018907267931282612648447905451836981416315860360196575123945 then some ⟨524287,19939717,19939717,34131112986301507033763278328551,[(8191,649117583396643152748686355676436),(52813,34131112986301507033763278328551),(95071,894813512360369681167379576346480),(149503,34131112986301507033763278328551),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=220781206242132734518869032997511421746719380598302517267927259589924912559525970132779845 then some ⟨524287,29725081,29725081,22895302920852492443224939062859,[(12241,434353302010457266972471586144099),(52813,22895302920852492443224939062859),(95071,894813512360369681167379576346480),(149503,22895302920852492443224939062859),(524221,22895302920852492443224939062859),(524287,649039583206376793321535588270083)]⟩ else none
private def state588 : State := ⟨95071,[73,8191,12241,52813,95071],0,40979426886458762515143152330146494872776560251584038502025700311040,20499508247895090469354378025996653187134490930722513227867512386295⟩
private def pick588 (s : State) : Option Offer :=
  if s.den=20499508247895090469354378025996653187134490930722513227867512386295 then some ⟨262111,1347587,524286,505024709975591132095181398205487,[(73,505024709975591132095181398205487),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(52813,505024709975591132095181398205487),(95071,894813512360369681167379576346480)]⟩ else 
  if s.den=1052484778347297303150788463360030750598896233921280737142067745900836805647895 then some ⟨524287,3020079,3020079,225346666044787877047835243668638,[(73,225346666044787877047835243668638),(8191,649117583396643152748686355676436),(52813,225346666044787877047835243668638),(95071,894813512360369681167379576346480),(131071,225346666044787877047835243668638),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=1408702045603440958198818596081397872766512836744146868058347282295141127828215 then some ⟨524287,3202481,3202481,212511716335515160566682273794454,[(73,212511716335515160566682273794454),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(52813,212511716335515160566682273794454),(95071,894813512360369681167379576346480),(131071,212511716335515160566682273794454),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2104720630325460578054308847264162324772278313046675582646386454256198823272695 then some ⟨524221,3886205,524286,175123220170288733334126536007117,[(73,175123220170288733334126536007117),(52813,175123220170288733334126536007117),(95071,894813512360369681167379576346480),(262111,175123220170288733334126536007117),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=369236301875163512994450541037491277828703446151845079733641464509661736156181261865 then some ⟨524287,9695457,9695457,70194188251453946619200024801672,[(73,70194188251453946619200024801672),(12241,434353302010457266972471586144099),(52813,70194188251453946619200024801672),(95071,894813512360369681167379576346480),(131071,162260592151167408613834878265715),(262111,70194188251453946619200024801672),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=551804086985369461177017431089640442139243509793886513834003272295112026322717925865 then some ⟨760567,8286893,8286893,82125439998064042449534368895983,[(73,82125439998064042449534368895983),(8191,649117583396643152748686355676436),(52813,82125439998064042449534368895983),(95071,82125439998064042449534368895983),(131071,162260592151167408613834878265715),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=419683979026201494979020616511554562156518018513406884167186366799676468524190604721365455 then some ⟨783421,9764537,9764537,69697593837974798695191509322310,[(73,69697593837974798695191509322310),(8191,649117583396643152748686355676436),(52813,69697593837974798695191509322310),(131071,162260592151167408613834878265715),(391711,69697593837974798695191509322310),(524287,649039583206376793321535588270083),(760567,447406756180184840583689788173240)]⟩ else 
  if s.den=578466165082386678335021422877722831808252645723107077058902194479235048284010871264665765 then some ⟨524287,3020275,3020275,225332042228564262170414685703632,[(73,225332042228564262170414685703632),(52813,225332042228564262170414685703632),(95071,894813512360369681167379576346480),(391711,868709930614328108711481982670262),(524221,225332042228564262170414685703632),(524287,649039583206376793321535588270083)]⟩ else none
private def state589 : State := ⟨149503,[2971,8191,52813,97927,131071,149503],0,827147333133981044616651653163814028077462597833806881418220955337138613780480,413765571842202237556322134084527513914313149172947139875147773633169635468895⟩
private def state590 : State := ⟨97927,[73,2971,8191,52813,97927],0,42210464870173486363839391423201215393609716765368580890550033448960,21115327956912439381014885474558743009503626693448723089747471736415⟩
private def state591 : State := ⟨149503,[2971,8191,12241,52813,131071,149503],0,8446484489972030926973405493462687158702951125661780914735529729363804160,4225245048272715773548889826958116902532632973265260243601333377241921385⟩
private def pick591 (s : State) : Option Offer :=
  if s.den=4225245048272715773548889826958116902532632973265260243601333377241921385 then some ⟨380287,3769553,524286,180542556064837641738091814828851,[(2971,180542556064837641738091814828851),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(52813,180542556064837641738091814828851),(131071,180542556064837641738091814828851),(149503,180542556064837641738091814828851)]⟩ else none
private def state592 : State := ⟨26407,[73,2971,8191,12241,26407],0,8161391081599325590873371398946827988809125722174919802880,4082766504743872424117387227110400667740587931424883809165⟩
private def pick592 (s : State) : Option Offer :=
  if s.den=215623147415038134334911571625381590465383670422342388613431145 then some ⟨149503,894683,524286,760676947971378607760233753031562,[(73,760676947971378607760233753031562),(2971,1789612906711992886739846365271234),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(52813,760676947971378607760233753031562)]⟩ else 
  if s.den=535132288543284102501490061244587325921426600759790945751065715 then some ⟨131071,1502325,524286,453007660687186146091391153620912,[(73,4552211568018333714109170545300641),(2971,1789612906711992886739846365271234),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(26407,453007660687186146091391153620912),(131071,453007660687186146091391153620912)]⟩ else 
  if s.den=28261941554836463305411194604510390443888303065926839217951033606295 then some ⟨262111,2704209,524286,251668689011047935616939820429389,[(73,251668689011047935616939820429389),(2971,1789612906711992886739846365271234),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(52813,251668689011047935616939820429389),(131071,251668689011047935616939820429389)]⟩ else 
  if s.den=50875561804098562908919161612584161662675948360834085003499568590765 then some ⟨149503,997423,524286,682323080420119575071709008979678,[(73,682323080420119575071709008979678),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(26407,682323080420119575071709008979678),(95071,894813512360369681167379576346480),(131071,682323080420119575071709008979678)]⟩ else 
  if s.den=4982091140789959969981726739235529199140867595131399442137702253387844155 then some ⟨149503,2926201,524286,232576208483927429088688444458716,[(73,232576208483927429088688444458716),(8191,2596485192636209709384415760037910),(26407,232576208483927429088688444458716),(95071,894813512360369681167379576346480),(97927,232576208483927429088688444458716),(131071,232576208483927429088688444458716)]⟩ else 
  if s.den=7407765762879740233444633628982822949638007004913149754256363369579588745 then some ⟨380287,3223901,524286,211099762009403181712698130266264,[(73,211099762009403181712698130266264),(2971,211099762009403181712698130266264),(12241,1737419861228656217422963965340524),(52813,211099762009403181712698130266264),(131071,211099762009403181712698130266264),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=7606049116398147450572141418566169921055042307789778210278196003025139795 then some ⟨149503,2520269,524286,270036545242542334539189751119241,[(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(26407,270036545242542334539189751119241),(95071,894813512360369681167379576346480),(131071,270036545242542334539189751119241),(149503,270036545242542334539189751119241)]⟩ else 
  if s.den=7834540204915498789243597865762738604402574161152502979856243228621165915 then some ⟨149503,2490189,524286,273298425879271383387666243350821,[(2971,1789612906711992886739846365271234),(8191,2596485192636209709384415760037910),(26407,273298425879271383387666243350821),(97927,273298425879271383387666243350821),(131071,273298425879271383387666243350821),(149503,273298425879271383387666243350821)]⟩ else 
  if s.den=8449490771015783843265658013090759812923766212629266792124795666793243785 then some ⟨380287,2693301,524286,252687959437833694387203366747177,[(2971,252687959437833694387203366747177),(12241,1737419861228656217422963965340524),(52813,252687959437833694387203366747177),(149503,252687959437833694387203366747177),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=744837571821521385392178092695929321859157128074929610797912899988242864704965 then some ⟨262111,4215325,524286,161450121601982510702436755140716,[(8191,649117583396643152748686355676436),(26407,161450121601982510702436755140716),(95071,894813512360369681167379576346480),(97927,161450121601982510702436755140716),(131071,162260592151167408613834878265715),(149503,161450121601982510702436755140716)]⟩ else 
  if s.den=3213231496837279390403967288824245776977340281702145980576762169737802299266295 then some ⟨380287,9249685,524286,73577071418310669706779118949839,[(12241,1737419861228656217422963965340524),(52813,73577071418310669706779118949839),(149503,73577071418310669706779118949839),(262111,1298242596318104854692207880018955),(380287,73577071418310669706779118949839)]⟩ else none
private def state593 : State := ⟨33554167,[73,6121,16381,23767,52813,16777183,33554167],0,2224448793233433793424867616793872356621348810090381699551211286628454747589848444430924094730403840,1112732961116465687876029378313359116856934420907876944703018265460136618227497636028562550348634405⟩
private def pick593 (s : State) : Option Offer :=
  if s.den=1112732961116465687876029378313359116856934420907876944703018265460136618227497636028562550348634405 then some ⟨2147483647,14212028921,14212028921,47886528913282734722542802154,[(73,106553365848032465446159556100),(6121,212068978180474735880014514791),(16381,47886528913282734722542802154),(23767,154094608368379765398983500479),(52813,117002097985649646240707492720),(16777183,47886528913282734722542802154),(33554167,69460855465302346287883548341)]⟩ else 
  if s.den=2389575837475496927150379253219515145088628707451080632238054996617948318029433299102496101790306533519075035 then some ⟨2510413141,19347933959,19347933959,35175059791089548804612457116,[(73,112909100409129058405124728619),(6121,212068978180474735880014514791),(16381,35175059791089548804612457116),(23767,78623304734916260921853637394),(52813,35175059791089548804612457116),(16777183,35175059791089548804612457116),(33554167,69460855465302346287883548341),(2147483647,35175059791089548804612457116)]⟩ else none
private def state594 : State := ⟨4194271,[73,6121,16381,23767,52813,524287,4194271],0,3951453453793176989436228371524969957232872833116097258447309645184709360418627256320,1976630304480074792837664371080583765803476132745732573044562907981744486971078440605⟩
private def pick594 (s : State) : Option Offer :=
  if s.den=1112537966861017033220269005756815467550810422228519524909677732005650753526544765224174888220230205 then some ⟨2147483647,14241396399,14241396399,47787781111806192547140630635,[(73,106608826942288288565970525251),(6121,212068978180474735880014514791),(23767,154116251721990124926779101663),(52813,116980454632039286712911891536),(4194271,47787781111806192547140630635),(16777183,47787781111806192547140630635),(33548287,69473029852337450352103315124)]⟩ else 
  if s.den=1925331930640512721051723978269635889432535369218934118863068491149982416599192334289236762215595295596248515 then some ⟨2147483647,18461539957,18461539957,36863920096970539353514517590,[(73,112070757449706115162783581773),(6121,212068978180474735880014514791),(23767,79461647694339204164194784239),(4194271,36863920096970539353514517590),(16777183,36863920096970539353514517590),(33548287,69473029852337450352103315124),(1730576383,36863920096970539353514517590)]⟩ else 
  if s.den=2389157090500662000628983438803710075362024523332910976763742081522183504791482463732369861520997299812957635 then some ⟨2147483647,116381652685,116381652685,5847697795492746030226639026,[(73,127726821334491253468466365267),(6121,212068978180474735880014514791),(23767,163339304558966564691406250660),(52813,107757401795062846948284742538),(4194271,5847697795492746030226639026),(16777183,5847697795492746030226639026),(33548287,61370656585786084625279926837),(2147483647,5847697795492746030226639026)]⟩ else none
private def state595 : State := ⟨26407,[73,6121,16381,23767,26407],0,259580087400108747646464153723360200745463702605567189728624640,129853129791717522761489281236509395868833547479071658542554255⟩
private def pick595 (s : State) : Option Offer :=
  if s.den=99115208895359202702968343622229181771570179257955752304256764417629327743745170322864845155 then some ⟨16777183,376993861,376993861,1805240891818864198764099277637,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(23767,1805240891818864198764099277637),(52813,6292144076096811723235651516529),(131071,10141282475904666512092000695347),(12535807,1805240891818864198764099277637),(16777183,1805240891818864198764099277637)]⟩ else none
private def state596 : State := ⟨8191,[73,2971,3301,6121,8191],0,25245053918943725519482405857030979423817516974080,12630442898008155649556519191745133723685696340795⟩
private def pick596 (s : State) : Option Offer :=
  if s.den=2804654020783075741422880483201020200368858919496637329395 then some ⟨131071,2706925,524286,251416176599601735152155754172553,[(3301,251416176599601735152155754172553),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(9343,251416176599601735152155754172553),(23767,251416176599601735152155754172553)]⟩ else 
  if s.den=496102304533954561795697284406738452905761525853010267843065845 then some ⟨131071,1615277,524286,421330046699034857133946199236129,[(73,4552211568018333714109170545300641),(2971,1789612906711992886739846365271234),(3301,421330046699034857133946199236129),(8191,2596485192636209709384415760037910),(24481,421330046699034857133946199236129),(131071,421330046699034857133946199236129)]⟩ else 
  if s.den=7051300352881548367382004546821615701796814887605618221146685210363102485 then some ⟨149503,2855225,524286,238357654420186474595434410550320,[(3301,238357654420186474595434410550320),(8191,2596485192636209709384415760037910),(24481,238357654420186474595434410550320),(95071,894813512360369681167379576346480),(131071,238357654420186474595434410550320),(149503,238357654420186474595434410550320)]⟩ else none
private def state597 : State := ⟨26407,[2971,9343,24481,26407],0,227905060649362067272665892765596651968872283795482909731717120,114007420602736709001689940289643589580371427617274220475161645⟩
private def state598 : State := ⟨12241,[2971,3301,9343,12241],0,352510099305105678282715058009835113402582892564971520,176353831876466868096694675421137814137519330609739435⟩
private def state599 : State := ⟨3301,[73,2971,3061,3301],0,503376612375826567147573035155113031761920,251918043263564900050912769819248933662845⟩
private def pick599 (s : State) : Option Offer :=
  if s.den=2063460692371860096317026497589468015632363395 then some ⟨9343,504373,131070,1349328242871598850308698552189623,[(73,4552211568018333714109170545300641),(2971,28636065549182736974112144023543568),(3061,1349328242871598850308698552189623),(3301,25773109666056082970792593155477408),(8191,41548518549565135954013993581412481)]⟩ else none
private def state600 : State := ⟨6121,[13,73,127,2971,6121],0,933274264374563974584325294130709261189120,467128246839224705607887629222545508315745⟩
private def pick600 (s : State) : Option Offer :=
  if s.den=467128246839224705607887629222545508315745 then some ⟨8191,94185,94185,7225829312967849731132868448941301,[(13,11206031973949103058136554285443201),(73,72850003622551587125535133254499725),(127,16363855892860962520067445508489515),(2971,28636065549182736974112144023543568),(6121,55601693941329814291401079645713761)]⟩ else 
  if s.den=3826247469860089563634207570961870258614267295 then some ⟨12241,67717,67717,10050131190718385736620777867648249,[(13,11206031973949103058136554285443201),(73,18931907614966947844327176635637941),(127,17776006831736230522811400217842989),(2971,28636065549182736974112144023543568),(6121,10050131190718385736620777867648249),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=46837095278557356348446334876144253835697245958095 then some ⟨16381,81861,81861,8313662596863914769264353170173055,[(13,11206031973949103058136554285443201),(73,19800141911894183328005388984375538),(127,16907772534808995039133187869105392),(2971,28636065549182736974112144023543568),(8191,8313662596863914769264353170173055),(12241,27800846970664907145700539822856881)]⟩ else 
  if s.den=767238457758048054343899411606119022082556586039554195 then some ⟨18541,97003,97003,7015914289680493664389237599492144,[(13,11206031973949103058136554285443201),(73,11206031973949103058136554285443201),(127,7015914289680493664389237599492144),(2971,28636065549182736974112144023543568),(12241,27800846970664907145700539822856881),(16381,7015914289680493664389237599492144)]⟩ else none
private def state601 : State := ⟨9343,[743,3301,6121,8191,9343],0,79370721338697904190458815722778422522258034524160,39719363176065364602425634065457685755770939384735⟩
private def state602 : State := ⟨3061,[13,73,127,743,3061],0,51294069948208982111617682170183680,25686864701053422511819319545595195⟩
private def pick602 (s : State) : Option Offer :=
  if s.den=25686864701053422511819319545595195 then some ⟨6121,51189,8190,13295136334796087575978222173973636,[(13,15055552775218226966114114608850027),(73,74610420062973726515671025689376116),(127,18353957223351589183569288426740465),(743,57257675739683402904824938151063136),(3061,13295136334796087575978222173973636)]⟩ else 
  if s.den=694534060037650655105024065159699769650745 then some ⟨8191,83653,83653,8135568764322581699720861354207697,[(73,72850003622551587125535133254499725),(743,57257675739683402904824938151063136),(3061,8135568764322581699720861354207697),(3301,25773109666056082970792593155477408),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=1287865186758697261404984036001975852781645 then some ⟨8191,79125,79125,8601134076990545679958915827659229,[(13,11206031973949103058136554285443201),(73,72850003622551587125535133254499725),(127,17051508274872310494480469197848479),(743,57257675739683402904824938151063136),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=4251242981490459659897852302842522290032210145 then some ⟨11887,55317,55317,12302994266534282895434481531238795,[(73,12302994266534282895434481531238795),(743,12302994266534282895434481531238795),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=4849147012094416384132051527952348401388223585 then some ⟨9343,92093,92093,7389972460902315343476151443253412,[(743,57257675739683402904824938151063136),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(9343,7389972460902315343476151443253412)]⟩ else 
  if s.den=9776184632685270911325233817290998698465467195 then some ⟨8191,41345,41345,16460629673282789380257569593990481,[(127,16460629673282789380257569593990481),(743,57257675739683402904824938151063136),(6121,55601693941329814291401079645713761),(7591,16460629673282789380257569593990481),(8191,41548518549565135954013993581412481)]⟩ else none
private def state603 : State := ⟨1531,[13,73,127,743,1531],0,16751819055587518651736669552640,8391657857253649954857667280495⟩
private def pick603 (s : State) : Option Offer :=
  if s.den=114308083593075607595537710931010948335 then some ⟨8191,91717,91717,7420268149218541022130567014441559,[(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(743,57257675739683402904824938151063136),(1531,13891911284790302652107556947612501),(1663,7420268149218541022130567014441559),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=625101694144762222452901089848369589709895 then some ⟨8191,50329,50329,13522317825545449480950331118510927,[(13,13522317825545449480950331118510927),(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(2971,28636065549182736974112144023543568),(3061,13522317825545449480950331118510927),(8191,41548518549565135954013993581412481)]⟩ else none
private def state604 : State := ⟨131071,[13,761,991,3061,9343,131071],0,63826881181070362478191694597766177988898979840,31928135464580444493132549371540661954216529595⟩
private def state605 : State := ⟨8191,[761,1531,7591,7927,8191],0,8391999818906448805994280714229074859476910080,4198189534277684609683254155629797435945302705⟩
private def state606 : State := ⟨48991,[13,761,7927,9343,16381,48991],0,8289611678405760208117413710660000624510526399593840640,4146733389692694277348075112084318259264619716442713515⟩
private def state607 : State := ⟨1531,[13,73,761,991,1531],0,17019848160476918950164456265482240,8517600490855581920734676496975215⟩
private def state608 : State := ⟨519962623,[761,1663,6121,9343,1048573,519962623],0,5672068476550757304689143187987820431390743350999823496667192644075520,2837331013720908825753133208590668568906465096429753325421100401209735⟩
private def pick608 (s : State) : Option Offer :=
  if s.den=2837331013720908825753133208590668568906465096429753325421100401209735 then some ⟨2147483647,29070541409,29070541409,23410803543933299261889547111,[(761,213218497938086551937863428471),(1663,23410803543933299261889547111),(6121,212068978180474735880014514791),(9343,46485846854501036736513155793),(1048573,23410803543933299261889547111),(519962623,163609051897441633684896732047)]⟩ else none
private def state609 : State := ⟨1048573,[761,1663,3967,6121,9343,1048573],0,10908608070550004195472986896819376831575385216533993598484480,5456798023962789390254178344258926797718045007303829462797945⟩
private def state610 : State := ⟨9343,[761,1663,3967,6121,9343],0,19842680334674476047614703930694605630564508631040,9925905113227985012205908399262304073444553770195⟩
private def state611 : State := ⟨16248703,[73,97927,524287,4194271,5062171,16248703],0,7661803415299458294676184592199807079210156189642115017234530975912192625956468238938275840,3832653678834325170417452147358348999253497079187458039165825836208521667497243508369855415⟩
private def state612 : State := ⟨16777183,[73,97927,126943,4194271,5062171,16777183],0,7910999281561620355082384990292218267525297098301788117581986682542707623273514222108016640,3957308601518945854669125349264737483252834634708596423228748005314540746733225804883201815⟩
private def state613 : State := ⟨524287,[73,761,1663,97927,126943,131071,524287],0,22208477624081995518995621037866491533506453733867727424852382386749440,11109322596797060395103970777979819926970619593149061924382495622111605⟩
private def pick613 (s : State) : Option Offer :=
  if s.den=37836386414591154626034191066971564243134856534597717530486164387187012875915 then some ⟨16248703,254825765,254825765,2670706134608786230571108909900,[(73,17781839485836183171706410193153),(761,2670706134608786230571108909900),(97927,13573662511942927488648356049027),(126943,2670706134608786230571108909900),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(3405823,2670706134608786230571108909900)]⟩ else 
  if s.den=46595509597390603300433126618928197304914987611576909106641694295449663614955 then some ⟨16777183,106590775,106590775,6384837091595186609035812103473,[(73,17781839485836183171706410193153),(761,13753082169610182784665362497177),(1663,19857233770983539046309211105453),(97927,13573662511942927488648356049027),(126943,6384837091595186609035812103473),(524287,6384837091595186609035812103473),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=757116596581649488019557645792358456332964073949192557731816218023555835529310153365 then some ⟨16777183,782050633,782050633,870231037639064128123721133621,[(73,17781839485836183171706410193153),(761,12604529949441105103850864401324),(1663,21005785991152616727123709201306),(97927,13573662511942927488648356049027),(524287,870231037639064128123721133621),(4194271,20282570392060316055143472046468),(16248703,870231037639064128123721133621)]⟩ else 
  if s.den=781741391493678474051770544547929630044665546602158722656494220624815073756541571765 then some ⟨16777183,776599729,776599729,876339133826657473539691661242,[(73,17781839485836183171706410193153),(761,12604529949441105103850864401324),(1663,21005785991152616727123709201306),(97927,13573662511942927488648356049027),(126943,2617765465623473178898204637813),(4194271,20282570392060316055143472046468),(16777183,876339133826657473539691661242)]⟩ else 
  if s.den=913783033770189186730531276438348642530131476766155081339719306694422384127597741865 then some ⟨16248703,605537485,605537485,1123901906488707180409730067931,[(73,17781839485836183171706410193153),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(5062171,16805160460111823740011861879204),(16248703,1123901906488707180409730067931)]⟩ else 
  if s.den=12702283693187507902360426202507577823495647201071136243304745612149094563393138306762670795 then some ⟨20248687,997265809,997265809,682430629527254680930056045734,[(73,17781839485836183171706410193153),(761,4087732651257031247406815911767),(1663,12488988692968542870679660711749),(97927,13573662511942927488648356049027),(4194271,20282570392060316055143472046468),(16248703,682430629527254680930056045734),(16777183,682430629527254680930056045734)]⟩ else none
private def state614 : State := ⟨2031103,[761,1663,97927,131071,149503,1048573,2031103],0,55704549843998253677329709347427672064249519272105513596533565903426313676222627840,27865019186369517246032255132445782829906148615553049330635782562447660189085280895⟩
private def state615 : State := ⟨131071,[73,761,1663,3967,97927,131071],0,333685006247950218037505113748968166422514187857936536043520,166920520879695140234400542203673250333606965396197278152405⟩
private def state616 : State := ⟨6267367,[761,1663,126943,131071,149503,524287,6267367],0,65209752487473002032292771592229357884070222827669596157160246750013693765836928282787840,32619788328538415661639092157062770160196860414337643556617696396788373418259773361492065⟩
private def pick616 (s : State) : Option Offer :=
  if s.den=547268158209153122085385129072906837464562043196798469738145953487359153110479759224277527552895 then some ⟨67108351,1426375117,1426375117,477128860235071618209355803607,[(761,4201289181347414041815977053226),(1663,4201289181347414041815977053226),(126943,2617765465623473178898204637813),(131071,477128860235071618209355803607),(149503,477128860235071618209355803607),(6267367,3393394410227740709247552806858),(16777183,477128860235071618209355803607)]⟩ else 
  if s.den=388735036722740209339292675437992962881328539048702690817783929830287060835536247571305072880751242688347416279080456705 then some ⟨200555743,3494923033,2147483646,194729534074370823755634110088,[(761,222463386686332585185974895487),(149503,194729534074370823755634110088),(524287,203974422822616857003745577104),(16248703,327220701138576226478229171882),(54493183,194729534074370823755634110088),(67108351,1267660295320767004035539524237),(200555743,424174299692221682172916247037)]⟩ else none
private def state617 : State := ⟨783421,[761,1663,126943,131071,149503,524287,783421],0,10404647132173027342944083001385806272117773015350238913234430585536654902957178880,5204703718250170392389514154359042666592982414200037042129126377438623495043416695⟩
private def state618 : State := ⟨149503,[761,1663,12241,126943,131071,149503],0,64668799500573191882950688889583333942809510023162110412681379840,32349378870369781075122272476985309960854127196241085655111494435⟩
private def state619 : State := ⟨131071,[73,761,1663,12241,126943,131071],0,432555647344373340398589261087217291462499398164344167464960,216379463090170639218759974562285104384889448347130730855645⟩
private def state620 : State := ⟨12241,[73,761,1663,3967,12241],0,25996799299773644667690411549610805022406968606720,13004709888796292896758270867533968121913173787965⟩
private def state621 : State := ⟨2096893,[73,761,1663,3061,63463,131071,2096893],0,412303537375262565832296272459115912693747543568624405750049386675568640,206246094430691864352549115985716140468650576465724147436982266333831685⟩
private def state622 : State := ⟨63463,[73,761,1663,3061,8191,63463],0,1430815914362891817504508594888241246556969051629813760,715741780237495761236161646458537074664213209602751785⟩
private def state623 : State := ⟨131071,[73,761,1663,3061,7933,8191,131071],0,2955059616906796866002000355306812628714153654595092480,1478231266683087892488299373855111055470322701351059345⟩
private def pick623 (s : State) : Option Offer :=
  if s.den=1478231266683087892488299373855111055470322701351059345 then some ⟨262111,2057737,524286,330734556380080120504587911314001,[(73,330734556380080120504587911314001),(761,330734556380080120504587911314001),(1663,330734556380080120504587911314001),(3061,330734556380080120504587911314001),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(131071,330734556380080120504587911314001)]⟩ else 
  if s.den=358910116856853691032481623073899398935027940919933155787965 then some ⟨485593,4784557,524286,142241953401720770998600124288108,[(761,142241953401720770998600124288108),(3061,142241953401720770998600124288108),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(242797,142241953401720770998600124288108)]⟩ else 
  if s.den=115867431751572023660713112605187465309765495286659175924948678545 then some ⟨524287,8989853,8989853,75703655425942663014261658657104,[(761,75703655425942663014261658657104),(1663,199823929096082216547649646653154),(3061,75703655425942663014261658657104),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(149503,75703655425942663014261658657104),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=91374961533419548634426581556305476150225245373106388081281353538106315 then some ⟨524287,3825829,3825829,177886866831182712799434897603510,[(761,177886866831182712799434897603510),(3061,177886866831182712799434897603510),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(131071,177886866831182712799434897603510),(485593,177886866831182712799434897603510),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=16166203407008958932472943230595979875543745386990166249833362518795649214638103085 then some ⟨1048573,18253253,18253253,37284572445354092606219242940617,[(761,67220651799710097342320508286322),(1663,199823929096082216547649646653154),(3061,37284572445354092606219242940617),(131071,162260592151167408613834878265715),(149503,37284572445354092606219242940617),(524221,37284572445354092606219242940617),(524287,40564901414425672137713545389419),(1015423,83778496916909352154896718492808)]⟩ else none
private def state624 : State := ⟨3967,[73,761,1663,3061,3967],0,346875942848483448693886129205138455265280,173564695568757675160790769418501898422565⟩
private def pick624 (s : State) : Option Offer :=
  if s.den=1686109124542589048612417859705508221696482477589149585 then some ⟨149503,10414657,524286,65346821680433347629859458152442,[(761,67220651799710097342320508286322),(1663,199823929096082216547649646653154),(3061,65346821680433347629859458152442),(7933,670228470371802981348394278303540),(8191,2596485192636209709384415760037910),(149503,65346821680433347629859458152442)]⟩ else none
private def state625 : State := ⟨524287,[31,761,1663,8191,9343,24481,131071,524287],0,843718804814811575048566329386082344215114629927791558819212783779840,422052618113412748226016225679830402552023582595539949561827403960995⟩
private def pick625 (s : State) : Option Offer :=
  if s.den=422052618113412748226016225679830402552023582595539949561827403960995 then some ⟨5062171,104987109,104987109,6482364742912169597190729529123,[(31,44842638404710019976976058841440),(761,16607253573377161665583281838565),(1663,17003062367216560165391291764066),(8191,6482364742912169597190729529123),(9343,6482364742912169597190729529123),(24481,54296319916666620946153961488267),(131071,38904744672898383119936376537515),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=1770203056627161800914681300898367942342278503796577939788635387438886459645 then some ⟨5062171,458384365,458384365,1484703200646638388128157937638,[(31,17912290744785701756853082462007),(761,15690696304842462471722582107197),(1663,17919619635751259359251991495433),(8191,3122628296164959221420928847827),(9343,2222967737324038713518532064384),(24481,54296319916666620946153961488267),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state626 : State := ⟨524287,[761,1663,9343,24481,253951,262111,524287],0,428475845274763539895814021848086829850892243891789520813866658540321505280,214336019216080988290733639709780513096688777595700528246249558129809570045⟩
private def state627 : State := ⟨524287,[761,1663,8191,9343,24481,507901,524287],0,830270032530914080393739063166459364908618729616071302345579384407987322880,415325867650982789863271310026047103640523773628859124557147150725030275095⟩
private def state628 : State := ⟨253951,[761,1663,8191,9343,24481,253951],0,3117952698380846837342447782870358547051972571344558992790650880,1559699108261952238819537554240823669103671286380712072543374685⟩
private def pick628 (s : State) : Option Offer :=
  if s.den=214309037472745255485557870674460458405528437058320588947994494641993607735 then some ⟨5062171,100273893,100273893,6787058061482433188534419570841,[(761,13954192654553806074414666230861),(1663,19656123286039915756559907371769),(9343,6787058061482433188534419570841),(24481,54296319916666620946153961488267),(253951,83747073910914993044516376177921),(524221,6787058061482433188534419570841)]⟩ else none
private def state629 : State := ⟨24481,[31,761,1663,8191,9343,24481],0,12277724524244136046742879689352155316957427275014801981440,6141732492732661965574215318076415013540688110622569206435⟩
private def state630 : State := ⟨8191,[31,73,761,1663,6121,8191],0,4384153852115438808575939887471189931631575040,2193605345957149405505044026748382943010553645⟩
private def pick630 (s : State) : Option Offer :=
  if s.den=32882767025651024733049220863346831920256179541171143681085 then some ⟨131071,827293,524286,822640508068939211291222353946591,[(31,2679916258483468899101197932126547),(761,822640508068939211291222353946591),(1663,822640508068939211291222353946591),(8191,2596485192636209709384415760037910),(9343,822640508068939211291222353946591),(12241,1737419861228656217422963965340524),(131071,822640508068939211291222353946591)]⟩ else 
  if s.den=2087628230157506607227095884951300318121304070530332398881043395 then some ⟨131071,2593197,524286,262442357384293182094051942395251,[(761,262442357384293182094051942395251),(1663,262442357384293182094051942395251),(8191,2596485192636209709384415760037910),(9343,262442357384293182094051942395251),(12241,1737419861228656217422963965340524),(63487,262442357384293182094051942395251),(131071,262442357384293182094051942395251)]⟩ else 
  if s.den=3220110726520927899033311051484965209454926893928266587257610795 then some ⟨131071,1080943,524286,629602794820704631906353262719253,[(31,2679916258483468899101197932126547),(761,629602794820704631906353262719253),(1663,629602794820704631906353262719253),(8191,2596485192636209709384415760037910),(9343,629602794820704631906353262719253),(97927,629602794820704631906353262719253),(131071,629602794820704631906353262719253)]⟩ else none
private def state631 : State := ⟨3967,[13,73,761,3061,3967],0,208459100269521303301614260339626475520,104368427882596316993860955753759409755⟩
private def pick631 (s : State) : Option Offer :=
  if s.den=5232731453645226513312393057192324194180917805 then some ⟨8191,326101,131070,2086975304711966313892779276554002,[(13,9973413842295919358028358651069881),(73,72850003622551587125535133254499725),(761,2086975304711966313892779276554002),(3967,5361225865685722037834201563419014),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=41511258621767581930107214122706707832437220947065 then some ⟨9343,138293,131070,4921179913964386678477936083992223,[(13,11206031973949103058136554285443201),(73,11206031973949103058136554285443201),(761,4921179913964386678477936083992223),(6121,55601693941329814291401079645713761),(7933,10723972358921510934523797152052196),(8191,41548518549565135954013993581412481)]⟩ else none
private def state632 : State := ⟨761,[13,31,73,383,761],0,11199154700052718714575912960,5613948456326126464591958915⟩
private def pick632 (s : State) : Option Offer :=
  if s.den=5563422920219191326410631284765 then some ⟨1663,51057,8190,13329508859546720859563805450056534,[(13,15072739037593543607906906246891476),(73,74593233800598409873878234051334667),(383,13329508859546720859563805450056534),(761,13329508859546720859563805450056534),(991,85864841514241348337969873184902401)]⟩ else 
  if s.den=8594955086635299617290289098865 then some ⟨3061,38569,8190,17645381882907955273062542841752092,[(13,17645381882907955273062542841752092),(31,171599781604104116723839943233367732),(73,72850003622551587125535133254499725),(761,17645381882907955273062542841752092),(1531,17645381882907955273062542841752092)]⟩ else 
  if s.den=26309157520190652128525574931625765 then some ⟨3967,149233,8190,4560417158683916606425852290468841,[(13,14011000594794734707193280664584810),(31,10719918310208186480905226583239399),(73,75654972243397218774591859633641334),(761,4560417158683916606425852290468841),(3061,111203387882659628582802159291427521)]⟩ else none
private def state633 : State := ⟨6091,[73,991,1663,3061,6091],0,1056584121916480584721577149558851734738042880,528538576833325014112826924730146634293014685⟩
private def state634 : State := ⟨12535807,[73,1523,1663,131071,524287,2029567,12535807],0,1856407408936521312736657960754470418394596129272216553423138161950720,928628189637858119857358577941911119053863626875827995404542079287055⟩
private def state635 : State := ⟨2029567,[73,1523,1663,6121,131071,524287,2029567],0,148088372838553471203185144567822865378489853168795864887459840,74078054140260624613745136467234308812656706255594713240602865⟩
private def pick635 (s : State) : Option Offer :=
  if s.den=74078054140260624613745136467234308812656706255594713240602865 then some ⟨38273023,237865525,237865525,2861132288261936768376792790227,[(73,2861132288261936768376792790227),(1523,2861132288261936768376792790227),(1663,12488988692968542870679660711749),(6121,2861132288261936768376792790227),(131071,10141282475904666512092000695347),(524287,2861132288261936768376792790227),(2029567,10478909337553521299644699678444)]⟩ else none
private def state636 : State := ⟨4194271,[73,991,1523,6121,524287,3405823,4194271],0,1042308182488591108328003777327417840257807771215011415942931037552640,521392445992169952293173498640813959234104571259155199224820640209135⟩
private def state637 : State := ⟨131071,[73,991,1523,1663,6121,131071],0,139170579881552489539434635787885453189712718069760,69617285253820894342898159577711083239276334547185⟩
private def pick637 (s : State) : Option Offer :=
  if s.den=153088532784049538773205036973681239228845589233249995441577745 then some ⟨12535807,177496709,177496709,3834238604626054936752372208003,[(73,17781839485836183171706410193153),(991,3834238604626054936752372208003),(1523,27274050031274085020687000827704),(1663,12488988692968542870679660711749),(6121,3834238604626054936752372208003),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1919088300894017696499915114929932094493637139429299925606498386815215 then some ⟨16777183,110473545,110473545,6160431747183245789086873376459,[(73,17781839485836183171706410193153),(991,6160431747183245789086873376459),(1523,27274050031274085020687000827704),(1663,12488988692968542870679660711749),(524287,6160431747183245789086873376459),(4194271,20282570392060316055143472046468),(12535807,6160431747183245789086873376459)]⟩ else 
  if s.den=32196895617257998499417535367645502926893042623801880413786609424803649239345 then some ⟨16777183,270407169,270407169,2516814684901630425807051050720,[(73,17781839485836183171706410193153),(991,2516814684901630425807051050720),(1523,27274050031274085020687000827704),(1663,12488988692968542870679660711749),(4194271,20282570392060316055143472046468),(12535807,2516814684901630425807051050720),(16777183,2516814684901630425807051050720)]⟩ else none
private def state638 : State := ⟨6121,[73,991,1523,1663,6121],0,1061787261059207836451985441496928811567022080,531141787686222691082681596826995164752510735⟩
private def state639 : State := ⟨149503,[1531,1663,6091,7927,16381,131071,149503],0,7194193901899640920209019235171471429942293315381178864070819840,3598786446517677093715128635451355979032432051873529479375958285⟩
private def pick639 (s : State) : Option Offer :=
  if s.den=72068330134137602258121384124873955428319384800522514763413996432705695820408915 then some ⟨16777183,276648813,276648813,2460031281037439068740010154548,[(1663,12488988692968542870679660711749),(7927,3226623992622799255520336222651),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2460031281037439068740010154548),(194911,27278667747684056052139715335741),(195967,2460031281037439068740010154548),(524287,2460031281037439068740010154548)]⟩ else 
  if s.den=1209103563164841100265715697676305202154757701245784725805998322912850643921335501786445 then some ⟨16777183,1045430281,1045430281,650990071945196436228681628234,[(1663,12488988692968542870679660711749),(7927,3226623992622799255520336222651),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,650990071945196436228681628234),(194911,27278667747684056052139715335741),(195967,650990071945196436228681628234),(16777183,650990071945196436228681628234)]⟩ else none
private def state640 : State := ⟨131071,[73,1531,1663,6091,7927,16381,131071],0,48120410837834712918778221553747534714404252163026934824960,24071667100443985028495271903917352688791743656471973668595⟩
private def state641 : State := ⟨16381,[73,1531,1663,6091,7927,16381],0,367129599287679389333940288953762319293245332054343680,183653646500324137517034827718697138869709879809202445⟩
private def state642 : State := ⟨1663,[73,991,1523,1531,1663],0,56642054678067186266147310451524894720,28348152596076194814926190753005885435⟩
private def pick642 (s : State) : Option Offer :=
  if s.den=11211381875363173036874111941804354976479450571345 then some ⟨48991,364513,131070,1867052022402155552550249826106440,[(73,4552211568018333714109170545300641),(1531,3472871487104277920285912938282848),(1663,1867052022402155552550249826106440),(6091,3491687106058575378003946513075453),(7927,1867052022402155552550249826106440),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=71991639272196524664612164449350773797484665983408733410545 then some ⟨131071,602515,524286,1129539901648717338035981203560968,[(73,4552211568018333714109170545300641),(1663,1401515539469095304137525360515694),(6091,3491687106058575378003946513075453),(7927,1129539901648717338035981203560968),(8191,2596485192636209709384415760037910),(48991,1129539901648717338035981203560968),(131071,1129539901648717338035981203560968)]⟩ else none
private def state643 : State := ⟨8191,[6091,6121,7591,7927,8191],0,1916698785943158014549282517738870618622182331217168302080,958852040519478128344433502815181373101868371348026031365⟩
private def state644 : State := ⟨524287,[991,6091,7591,16381,24481,131071,524287],0,81571089044183108907665594409329530232863610930899430024939865119613706567680,40804203318861296270028998919715449752514049713116835588320825761897014272615⟩
private def state645 : State := ⟨1048573,[991,16381,97927,121453,131071,194911,1048573],0,491852310215664350798882668283385820314503559116458167278228664433845019606789144017499221991096320,246038626037505422827477648196563990381612950948045843283879137675271725509901743454559969336530065⟩
private def state646 : State := ⟨60727,[991,6091,12241,16381,60727],0,2944411474080162692730507247386124773557247550253802703690420715520,1472929206277995154912845039101647092466576649545065363296039841665⟩
private def pick646 (s : State) : Option Offer :=
  if s.den=1997397503895393620466511587785192713725933528272653075830565006738190853933476166761981440692066212038085 then some ⟨16777183,231277521,231277521,2942632430939438022282974984256,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(121453,2942632430939438022282974984256),(194911,27278667747684056052139715335741),(524287,2942632430939438022282974984256),(2029567,10478909337553521299644699678444),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=33510703446596231627599210279892742848446598649665974548722266111442861045368199475904280073094441487479755014555 then some ⟨24948607,286043965,286043965,2379231227066359980455274471054,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(121453,2736095457651908051584919447820),(194911,2379231227066359980455274471054),(2029567,10478909337553521299644699678444),(4194271,20282570392060316055143472046468),(16777183,2379231227066359980455274471054)]⟩ else 
  if s.den=836045370582674870557943050783404043477954750197247080288074169363806143176500379021941853161564494555627828314411974885 then some ⟨24948607,1020662893,1020662893,666786985702513363466373431550,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(121453,2736095457651908051584919447820),(2029567,10478909337553521299644699678444),(4194271,20282570392060316055143472046468),(16777183,666786985702513363466373431550),(24948607,852458335082086944136454070282)]⟩ else none
private def state647 : State := ⟨12241,[991,6091,7591,8191,12241],0,2959665304933922857481371920050360004184252787431959429120,1480674634540044376064615933891842460973883024305687731795⟩
private def pick647 (s : State) : Option Offer :=
  if s.den=1480674634540044376064615933891842460973883024305687731795 then some ⟨24481,250763,131070,2713975880978760530567704226155918,[(991,2713975880978760530567704226155918),(6091,3491687106058575378003946513075453),(7591,11207139179953840643657563726633344),(8191,2713975880978760530567704226155918),(12241,6949785897942088178080889803152753)]⟩ else none
private def state648 : State := ⟨97927,[13,6091,7927,8191,9343,97927],0,2828067417065699198120850385547927922208962042140831415808882114560,1414680288227073290656714168747889614476420414417123900780618861515⟩
private def state649 : State := ⟨67108351,[13,6091,7927,8191,9343,391711,67108351],0,99503017140774895046419685684116748959339062114976136285263403769081000162754560,49774258614715065251411371008132438524764212219959859593900967537910915850081795⟩
private def state650 : State := ⟨81476041,[6091,7927,8191,9343,131071,524287,81476041],0,10320944591393410445641397187296094325421350313323457945950226852950441570881037092552903229440,5162831967354144157911837751773318604498433666089788462043377401581398507270550445955679181255⟩
private def state651 : State := ⟨1566847,[13,6091,7927,8191,9343,131071,524287,1566847],0,3109493009198174806861434127779159415411897356569662657830022673498758510018560,1555457483479814321227977306549349355399250529326222308951160822450058776649955⟩
private def state652 : State := ⟨131071,[13,6091,7927,8191,9343,12241,131071],0,3785234585508080684748959457300649544765267061386764309828667965440,1893487598498991322920810224064401438408599264126000457475634858595⟩
private def pick652 (s : State) : Option Offer :=
  if s.den=992730932554240663720182829944052836938929282390828401848528173108196765 then some ⟨4194271,58264505,58264505,11680606122747922202836001350455,[(13,24963159782400527214582835946625),(6091,54557059961354102238682848880941),(7927,11680606122747922202836001350455),(8191,11680606122747922202836001350455),(9343,11680606122747922202836001350455),(12241,11680606122747922202836001350455),(131071,24963159782400527214582835946625),(524287,40564901414425672137713545389419)]⟩ else none
private def state653 : State := ⟨194911,[13,7927,8191,9343,12241,194911],0,5628873012775810412794412122660707123331357829811225930460550922240,2815737739935125983183297919315611758220037164361780067040256547395⟩
private def state654 : State := ⟨262111,[13,6091,7927,9343,12241,262111],0,7569545041478683810736993875671294048137769164994869741652006666240,3786527362499478257143811282737938410653129690925758603424068851395⟩
private def state655 : State := ⟨9343,[13,6091,6121,7927,8191,9343],0,2359013890391579094829886175678609992150378253805745602560,1180154737791263885274936400579928806335233328086498117645⟩
private def pick655 (s : State) : Option Offer :=
  if s.den=7573993732818401200266899847747044250359952105277509150372913711715 then some ⟨633463,4329051,4329051,157208758649846566124249683097644,[(13,157208758649846566124249683097644),(6091,157208758649846566124249683097644),(7927,157208758649846566124249683097644),(8191,649117583396643152748686355676436),(9343,157208758649846566124249683097644),(12241,434353302010457266972471586144099),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2966816659076028752557747606260842450352747199110358386801724402929594365 then some ⟨783421,12493425,12493425,54473831942952146983453233589952,[(13,102135274516901093941017557431075),(6091,54557059961354102238682848880941),(7927,54473831942952146983453233589952),(8191,696779025970592099706250679517559),(9343,54473831942952146983453233589952),(391711,54473831942952146983453233589952),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4797844791972342879524671178253385891965766340465406778922677038564119045 then some ⟨633463,9499353,9499353,71643272319901884573270328501693,[(7927,71643272319901884573270328501693),(8191,649117583396643152748686355676436),(9343,71643272319901884573270328501693),(12241,434353302010457266972471586144099),(524287,649039583206376793321535588270083),(633463,71643272319901884573270328501693)]⟩ else none
private def state656 : State := ⟨24481,[13,73,6091,7927,16381,24481],0,1239549454900746047292802092681029409825214473842869762783098961920,620067640698848468258019841429698377391547831387351043617203161015⟩
private def pick656 (s : State) : Option Offer :=
  if s.den=12150540235895997869968263476842691501439660350959260865839503961157413408695 then some ⟨961813,207751897,207751897,3275853283023822049272306836571,[(13,31576485088660842040252262677740),(6091,54557059961354102238682848880941),(7927,3523806080514975631182043429539),(16381,20286125313283573620623992977273),(24481,54296319916666620946153961488267),(131071,162260592151167408613834878265715),(149503,20403044840486394362854588753166)]⟩ else 
  if s.den=8305219583101773814746276017166262175964712440413817981336144661612599478046153705 then some ⟨4194271,347511541,347511541,1958394624487815001593714595118,[(13,23026473375599450236647099696642),(73,30995286069935120388565957349809),(7927,4461700551321937113100852125689),(16381,20286125313283573620623992977273),(24481,54296319916666620946153961488267),(131071,26899846189201604192518572196607),(194911,27305835879023844758511671290140),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=34834341646035859959749677856795955623045690412166904758396732806006539225384119146424055 then some ⟨14296903,176911197,176911197,3846928545974831242178239373190,[(13,6267909662302512556220528195382),(73,17781839485836183171706410193153),(7927,4594071697652382824828090155719),(16381,20286125313283573620623992977273),(24481,3846928545974831242178239373190),(194911,27305835879023844758511671290140),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=436623078297999544453551554419779699483228529008201681472934174505076390423094628477567786288905 then some ⟨16777183,107404739,107404739,6336449771009423773440287535763,[(13,6336449771009423773440287535763),(73,17781839485836183171706410193153),(7927,6336449771009423773440287535763),(16381,20286125313283573620623992977273),(194911,27278667747684056052139715335741),(524287,6336449771009423773440287535763),(4194271,20282570392060316055143472046468),(12534271,6336449771009423773440287535763)]⟩ else 
  if s.den=498023203582235024366125048599859668334988800390780257141036524444393308671011889176867511201665 then some ⟨14296903,565061773,565061773,1204407670737756537154300145630,[(13,6267909662302512556220528195382),(7927,1204407670737756537154300145630),(16381,20286125313283573620623992977273),(194911,27305835879023844758511671290140),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(14296903,5950281205503381903177851010979)]⟩ else 
  if s.den=7325305286628866891213869428435102837915130461991408110979126192625601031107706008285166145473850054615 then some ⟨16777183,767218525,767218525,887054615687071590101072200862,[(13,6267909662302512556220528195382),(73,17781839485836183171706410193153),(7927,3926030546921565407354530928561),(16381,20286125313283573620623992977273),(194911,27305835879023844758511671290140),(4194271,20282570392060316055143472046468),(12534271,887054615687071590101072200862),(16777183,887054615687071590101072200862)]⟩ else none
private def state657 : State := ⟨30367,[6091,7927,12241,16381,30367],0,1537563836550357649055951880995731603527984361639582916273063854080,769151343699274189599742188827893085505050161175592873719358212105⟩
private def state658 : State := ⟨12241,[13,73,6091,7927,8191,12241],0,3090651546037426292691295650969343270965853016169727918080,1546213651429183476362035371882576101717819883239518726115⟩
private def state659 : State := ⟨6121,[13,73,991,6091,6121],0,3887264419695128689702821700480342740424458240,1945390636678762724825384008582818730311210395⟩
private def state660 : State := ⟨6121,[13,73,991,1523,6121],0,638093305925004709406241250899596641566720,319387725608071371667276967424531067199345⟩
private def pick660 (s : State) : Option Offer :=
  if s.den=2616104860455712605326665640174333971429834895 then some ⟨9343,65425,65425,10402212210040151729870068243997500,[(13,11206031973949103058136554285443201),(73,11206031973949103058136554285443201),(991,10402212210040151729870068243997500),(1523,10402212210040151729870068243997500),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else none
private def state661 : State := ⟨1531,[13,73,991,1523,1531],0,34039696320953837900328912530964480,17046393623617675775662171228506245⟩
private def pick661 (s : State) : Option Offer :=
  if s.den=17046393623617675775662171228506245 then some ⟨6091,50881,8190,13375616317326250013300627245210127,[(13,15095792766483308184775317144468273),(73,74570180071708645297009823153757871),(991,85864841514241348337969873184902401),(1523,13375616317326250013300627245210127),(1531,13891911284790302652107556947612501)]⟩ else none
private def state662 : State := ⟨783421,[127,1663,6143,7927,9343,16381,524287,783421],0,83818912006030661980393848670400865131768615348093426949358280556516024572140584960,41928622044163580680758817359291869103700663324058653501725124063569804482424360245⟩
private def state663 : State := ⟨524287,[127,1663,6143,7927,9343,16381,391711,524287],0,106990755947663790371464994179893933450641691640129364441333381697879335239680,53519910806786620068595068755231055975906521939108925471394210856703872480345⟩
private def state664 : State := ⟨16381,[127,1663,6143,7927,9343,12241,16381],0,520966097746181846275900044322675750662079004474238609049025249280,260603668036496411522483656908804839893933575535540148215994846585⟩
private def pick664 (s : State) : Option Offer :=
  if s.den=260603668036496411522483656908804839893933575535540148215994846585 then some ⟨524287,6196761,6196761,109825880624067464749205143600591,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(6143,432762391750938840960004740452178),(7927,169004123716107262072463767488224),(9343,109825880624067464749205143600591),(12241,434353302010457266972471586144099),(16381,109825880624067464749205143600591)]⟩ else 
  if s.den=136631115303850594107888389029746563093470752516801737687719290131509895 then some ⟨1566847,20501533,20501533,33195797301688460415460112902950,[(127,228233713400281323912066818528948),(1663,199823929096082216547649646653154),(6143,432762391750938840960004740452178),(7927,109774534031933200232860716447499),(9343,33195797301688460415460112902950),(12241,67231588106465284200821263792713),(16381,33195797301688460415460112902950),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=143267698467504529015490851750088442902609907378800348492424879211067725129835 then some ⟨1572607,13566339,13566339,50165688314428596169294399532810,[(127,213385058764133705127461817727821),(1663,199823929096082216547649646653154),(6143,108950606875069514335562140413964),(7927,124623188668080819017465717248627),(9343,50165688314428596169294399532810),(12241,79959006366020386016196978765108),(16381,50165688314428596169294399532810),(1048573,50165688314428596169294399532810)]⟩ else 
  if s.den=214080053120492391826162598686091313143315368168693252290789906584685884451065 then some ⟨1566847,73531081,73531081,9255470266265729548117879769285,[(127,224318836728720657220518261725507),(1663,199823929096082216547649646653154),(6143,432762391750938840960004740452178),(7927,113689410703493866924409273250941),(9343,9255470266265729548117879769285),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(1566847,9255470266265729548117879769285)]⟩ else none
private def state665 : State := ⟨524287,[127,1663,7927,9343,24571,97927,131071,524221,524287],0,722556684839600055168982278304803727862259600450288049612620154849407964007417814767433154560,361443783671151460179730138780438861194298907880443799952548713200721688450935289393572121515⟩
private def pick665 (s : State) : Option Offer :=
  if s.den=9461363464043750417867999511922592208044417256137527658224525721784762591904666955773435935987121367903645 then some ⟨6241033,837406057,837406057,812705769385039123172653639958,[(1663,12488988692968542870679660711749),(7927,3226623992622799255520336222651),(9343,2222967737324038713518532064384),(97927,13573662511942927488648356049027),(524221,812705769385039123172653639958),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6241033,812705769385039123172653639958)]⟩ else none
private def state666 : State := ⟨786271,[127,1663,7927,9343,97927,131071,262111,524287,786271],0,1083750948457336804975422691011202575843277429343386743297713706013394513538234602998003138560,542123961517947449161663870674838367463536555380391909199536892411873318123473384177233162265⟩
private def state667 : State := ⟨97927,[127,1663,7927,8191,9343,24571,97927],0,76522637809156677513871137540438915191128310317224110401223767244144640,38279424144358166113420903392322613324563887077824361758025639979776345⟩
private def pick667 (s : State) : Option Offer :=
  if s.den=5017322402025169190652191228535117251063913243177516919986178657789265315495 then some ⟨524287,4810397,4810397,141477872583463886021621337046306,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(8191,649117583396643152748686355676436),(9343,141477872583463886021621337046306),(24571,865561109850149346823291254738877),(97927,141477872583463886021621337046306),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=2630516910190569879459465382634991018208545882525810813428793649956360544464927065 then some ⟨786271,41198569,41198569,16519135260301806281833459187953,[(127,199717406117491218572332643504097),(1663,203077525861844157205658920720662),(7927,141544438080485246230604165539859),(8191,649117583396643152748686355676436),(9343,16519135260301806281833459187953),(24571,37608319993598869981265942374084),(97927,16519135260301806281833459187953),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=689400621551080725212965682499163361277885791332693352977565175563616279730253257077845 then some ⟨786271,30857097,30857097,22055371373459950783015953019286,[(127,197641317575056914384389208317347),(1663,205153614404278461393602355907412),(7927,145696615165353854606491035913358),(9343,22055371373459950783015953019286),(24571,40376438050177942231857189289751),(97927,22055371373459950783015953019286),(131071,162260592151167408613834878265715),(524221,22055371373459950783015953019286)]⟩ else 
  if s.den=689487417846960461674999930907840130773660169814722798118634532383711618670246497934215 then some ⟨1689607,33939661,33939661,20052195979266761884473425201965,[(127,193814013812505561212343394926080),(1663,199823929096082216547649646653154),(7927,144194233619708962932584140050368),(9343,20052195979266761884473425201965),(24571,39374850353081347782585925381090),(97927,20052195979266761884473425201965),(131071,162260592151167408613834878265715),(262111,20052195979266761884473425201965),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=2068299161492449569692473305869797022877851579599451794085471011944837561656982668324615 then some ⟨1048447,17133385,17133385,39721557289576865688055758676032,[(127,188644504426848187795918947835544),(1663,214150427552487187982072616389214),(7927,163690241461771307783431556876964),(8191,39721557289576865688055758676032),(9343,39721557289576865688055758676032),(97927,39721557289576865688055758676032),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(786271,39721557289576865688055758676032)]⟩ else 
  if s.den=2757618265452704718661871342863324924615657985980451815829197253402519920126765565178965 then some ⟨524287,4810795,4810795,141466168032908682853197697025863,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(9343,141466168032908682853197697025863),(24571,865561109850149346823291254738877),(97927,141466168032908682853197697025863),(524221,141466168032908682853197697025863),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2168502050969274273995364560119271079245214855076306435153529826060529107006578507656937622905 then some ⟨1048573,21040629,21040629,32345265621188269938448570851354,[(127,190488577343945336733320744791714),(1663,212306354635390039044670819433045),(7927,160002095627577009908627962964625),(9343,32345265621188269938448570851354),(97927,32345265621188269938448570851354),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786271,32345265621188269938448570851354),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=2273832701091004833306141402897944433377392676231927867628242230301767187321209045509358054062364565 then some ⟨1048573,81766357,81766357,8323285502885703063996714625106,[(127,196096965901490998145230464434632),(1663,206697966077844377632761099790126),(7927,148785318512485687084808523678788),(9343,8323285502885703063996714625106),(97927,13573662511942927488648356049027),(131071,162260592151167408613834878265715),(786271,8323285502885703063996714625106),(1048447,324558791698321576374343177838218),(1048573,8323285502885703063996714625106)]⟩ else none
private def state668 : State := ⟨9343,[127,1663,6121,6143,7927,8191,9343],0,2597707004628676382430072827304886746775651894233787269120,1299640438221298888564655445751693743502461911411441705885⟩
private def pick668 (s : State) : Option Offer :=
  if s.den=390897547605442483823878025389551536599343256485181428595031400735 then some ⟨131071,2752709,524286,247234536539051867424689356871190,[(127,247234536539051867424689356871190),(1663,247234536539051867424689356871190),(7927,247234536539051867424689356871190),(8191,2596485192636209709384415760037910),(9343,247234536539051867424689356871190),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877)]⟩ else 
  if s.den=51235332462192951797279516665833909453612519970769215027379360725737185 then some ⟨391711,2159033,524286,315217383820384832898223053961444,[(127,315217383820384832898223053961444),(1663,315217383820384832898223053961444),(7927,315217383820384832898223053961444),(8191,649117583396643152748686355676436),(9343,315217383820384832898223053961444),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(131071,315217383820384832898223053961444)]⟩ else 
  if s.den=13429344226997856788536731392798391840795831222058289720041431619183699297535 then some ⟨524221,5437845,524286,125153389594936399791967077925822,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(9343,125153389594936399791967077925822),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(262111,125153389594936399791967077925822)]⟩ else 
  if s.den=7014157967912383115079921980765546465147717531219488188529966078361093966832494585 then some ⟨524221,6321845,524286,107652866187304011238293443585463,[(127,186334952657099108687823239282757),(1663,216459979322236267090168324942001),(6143,432762391750938840960004740452178),(7927,168309345001269465999622973982538),(9343,107652866187304011238293443585463),(24481,107652866187304011238293443585463),(131071,162260592151167408613834878265715),(524221,107652866187304011238293443585463)]⟩ else 
  if s.den=10522148226818531335106218351397826613022840648545016997753491778754132621574244545 then some ⟨524287,3127969,3127969,217574002121465055097013178475726,[(127,217574002121465055097013178475726),(1663,217574002121465055097013178475726),(7927,217574002121465055097013178475726),(8191,649117583396643152748686355676436),(9343,217574002121465055097013178475726),(24571,865561109850149346823291254738877),(131071,217574002121465055097013178475726),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2757623606037102963982313360538255837608850686825090587766346691772439639215101387597085 then some ⟨524287,3901953,3901953,174416435523922745078361839536134,[(127,188693719203587952154351878553869),(1663,214101212775747423623639685670889),(7927,174416435523922745078361839536134),(9343,174416435523922745078361839536134),(24571,865561109850149346823291254738877),(131071,174416435523922745078361839536134),(391711,868709930614328108711481982670262),(524221,174416435523922745078361839536134)]⟩ else 
  if s.den=2757970793879632066776025998303235731366029785230782950298165483621024455573446811934495 then some ⟨524287,8584093,8584093,79282078356079894163163098869448,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(9343,79282078356079894163163098869448),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(262111,79282078356079894163163098869448),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3690951256253652824856578255031185078622840563689726019918395470102440475567874941472445 then some ⟨524287,4037875,4037875,168545270431074990416184060889339,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(9343,168545270431074990416184060889339),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(131071,168545270431074990416184060889339),(524221,168545270431074990416184060889339),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1445786207538374601677395124856520538332431500043466268988254607989297061125167861199112903395 then some ⟨783421,10546565,10546565,64529515898482295128958975255312,[(127,185987563299680210651402842529914),(1663,216807368679655165126588721694844),(7927,169004123716107262072463767488224),(9343,64529515898482295128958975255312),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(391711,64529515898482295128958975255312),(524221,64529515898482295128958975255312),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1132659276495920968820706566110220176660931818195552387917047413245583092923740130988470229890614295 then some ⟨783421,37354045,37354045,18219304866230067638638578897240,[(127,199079842515268120563530723613114),(1663,203715089464067255214460840611644),(7927,142819565284931442248208005321824),(9343,18219304866230067638638578897240),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(524221,18219304866230067638638578897240),(524287,649039583206376793321535588270083),(783421,108588637370448275547773851864330)]⟩ else none
private def state669 : State := ⟨4194271,[1663,7927,16381,18541,24571,97927,4194271],0,1367562294480211391951822142635980157417378168359375991195300384475376899236787136757760,684093890345802435771302918332865784165909880276207276311144987076176064427352579084815⟩
private def state670 : State := ⟨97927,[1663,7927,16381,18541,24571,97927],0,2487600301232496808767095247637636393749298834552018794176432263815380336640,1244378821891767492165931339210696199290672809109188865449568671279044103215⟩
private def pick670 (s : State) : Option Offer :=
  if s.den=1548325595605932332592495015702998183306449440265808572730806512504617773630811692205615 then some ⟨9492991,139127687,139127687,4891655633158602909331405867932,[(1663,12488988692968542870679660711749),(7927,4891655633158602909331405867932),(16381,20286125313283573620623992977273),(24571,4891655633158602909331405867932),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(9492991,4891655633158602909331405867932)]⟩ else none
private def state671 : State := ⟨16381,[73,127,1663,6143,7927,12241,16381],0,55754077241671858548362590359875401397910852362397111413637120,27892932466712663119178385626544454660594410310985780607513095⟩
private def pick671 (s : State) : Option Offer :=
  if s.den=12707208654321765112440198711394162991725191306883585379410874133579545 then some ⟨131071,3515521,524286,193588584406657484602353168950929,[(1663,199823929096082216547649646653154),(7927,193588584406657484602353168950929),(12241,1737419861228656217422963965340524),(16381,193588584406657484602353168950929),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877)]⟩ else 
  if s.den=2199139473660256527984677587695232971579409289211762312821350264618479348995 then some ⟨149503,3381045,524286,201288280351748328379761054603987,[(73,1447827350878212962544702261409912),(127,201397465989667687888995782112379),(1663,1355203728059977645730348459621476),(7927,294021088807903004703349583900815),(16381,201288280351748328379761054603987),(24481,201288280351748328379761054603987),(24571,865561109850149346823291254738877),(131071,201288280351748328379761054603987)]⟩ else 
  if s.den=873224401716605915845128335842681061268787350488886294221064633076882390475933465 then some ⟨524287,9228985,9228985,73742099899596426576351485549445,[(1663,199823929096082216547649646653154),(7927,73742099899596426576351485549445),(12241,434353302010457266972471586144099),(16381,73742099899596426576351485549445),(18541,286765355905741304073302647455653),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=267970409360221270232740042593077617150026451128414460240777651321274007141088943892492671915 then some ⟨786271,16532281,16532281,41165809717478001186088550930361,[(1663,199823929096082216547649646653154),(7927,41165809717478001186088550930361),(16381,41165809717478001186088550930361),(18541,286765355905741304073302647455653),(24571,41165809717478001186088550930361),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=268945256430540588479459634129927243607419826319679413837485189549462466373547741256992224665 then some ⟨786271,16516489,16516489,41205169805875626891813945134680,[(1663,199823929096082216547649646653154),(7927,41205169805875626891813945134680),(16381,41205169805875626891813945134680),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(391711,41205169805875626891813945134680),(524287,649039583206376793321535588270083),(786271,41205169805875626891813945134680)]⟩ else 
  if s.den=210697361738070538367166746029701731114168447755189566067976484682029434868831145003294105639278965 then some ⟨1048573,11213283,11213283,60692727887263429178301235674115,[(1663,199823929096082216547649646653154),(7927,60692727887263429178301235674115),(16381,60692727887263429178301235674115),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(524287,60692727887263429178301235674115),(783421,108588637370448275547773851864330),(786271,60692727887263429178301235674115)]⟩ else 
  if s.den=220931564689773838627275136384602433299576951768002388860596306472489650608714880209539110232495662166945 then some ⟨1048573,91830001,91830001,7411137171193942673775525874856,[(1663,199823929096082216547649646653154),(7927,7411137171193942673775525874856),(16381,20286125313283573620623992977273),(18541,286765355905741304073302647455653),(131071,162260592151167408613834878265715),(783421,108588637370448275547773851864330),(786271,7411137171193942673775525874856),(1048573,7411137171193942673775525874856)]⟩ else none
private def state672 : State := ⟨7927,[73,127,1663,6121,6143,7927],0,33936526737849044570270601394142343531251305021440,16982434223193372234537674157495961583657870255645⟩
private def state673 : State := ⟨6121,[73,127,991,1663,6121],1,696710801219952648590541628278824679505920,348747070050047728878976754318447251971445⟩
private def pick673 (s : State) : Option Offer :=
  if s.den=2142353251317443198503554201778221468860586635 then some ⟨9343,63537,63537,10711313625790908083899919965744943,[(73,18353957223351589183569288426740465),(127,18353957223351589183569288426740465),(991,10711313625790908083899919965744943),(1663,10711313625790908083899919965744943),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654)]⟩ else 
  if s.den=2764518024286728346823648731482331366377644515 then some ⟨8191,118461,118461,12756338532315333003948421121651807,[(73,72850003622551587125535133254499725),(127,16081122359840524409556725523458722),(1663,5745053087867542287560878389204350),(6121,55601693941329814291401079645713761),(7927,5745053087867542287560878389204350)]⟩ else 
  if s.den=2856587250779940947247698594622401440898105995 then some ⟨9343,132273,131070,13056288912399048101042275696325741,[(73,20476816896820796409034924042685240),(127,16231097549882381958103652810795689),(991,5145152327700112093373169239856482),(1663,5145152327700112093373169239856482),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else none
private def state674 : State := ⟨1663,[73,127,991,1531,1663],1,37166702544663508048653090847457280,18613363490529346562656724066320345⟩
private def pick674 (s : State) : Option Offer :=
  if s.den=18613363490529346562656724066320345 then some ⟨6143,55373,8190,17723129099042554947432285199859597,[(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(991,85864841514241348337969873184902401),(1531,19324488420928970742646605103000308),(1663,12290551962903886856893237044471790)]⟩ else none
private def state675 : State := ⟨3301,[73,991,3061,3301],1,225830691958648078576748782034595348480,113094494367124833892479049334629409215⟩
private def pick675 (s : State) : Option Offer :=
  if s.den=34832230369553473280667206105106810091277060724695 then some ⟨9343,47079,47079,14455802668745659995470362897757736,[(73,14455802668745659995470362897757736),(991,14455802668745659995470362897757736),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=44947922861704441265806437049516796938556610835855 then some ⟨8191,89345,89345,12139934602958917711857816890180814,[(73,72850003622551587125535133254499725),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(7927,7617267153639005282072295202457177),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=276115090139450382695848942795181683593553260364657265 then some ⟨9343,115597,115597,5887390968986019766315295508218522,[(73,5887390968986019766315295508218522),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654),(7927,5887390968986019766315295508218522),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=325437528342738100861273706640012926682801578350825385 then some ⟨9343,111741,111741,6090555246882316490158037021894707,[(991,6090555246882316490158037021894707),(3301,25773109666056082970792593155477408),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481),(9343,6090555246882316490158037021894707)]⟩ else 
  if s.den=31578637578283284373379883388505616813000128253936379194021695 then some ⟨16381,87665,87665,7763243413470335104394561282878417,[(3301,25773109666056082970792593155477408),(6143,27699012366376757302675995720941654),(7927,7763243413470335104394561282878417),(8191,7763243413470335104394561282878417),(9343,7763243413470335104394561282878417),(12241,27800846970664907145700539822856881)]⟩ else 
  if s.den=517289662169858481320335869787110509013755100927731827577269385795 then some ⟨16381,210521,131070,3232764113042769732837812925378164,[(3301,25773109666056082970792593155477408),(6143,27699012366376757302675995720941654),(7927,3232764113042769732837812925378164),(9343,3232764113042769732837812925378164),(12241,27800846970664907145700539822856881),(16381,3232764113042769732837812925378164)]⟩ else none
private def state676 : State := ⟨991,[13,73,127,383,991],1,14579476984845534074618511360,7310674008172393332996887365⟩
private def pick676 (s : State) : Option Offer :=
  if s.den=11192641906511934192818234555815 then some ⟨3301,18223,8190,110805069007143752348868318929263501,[(13,37346470605382040658878846230781783),(73,72850003622551587125535133254499725),(127,37346470605382040658878846230781783),(991,85864841514241348337969873184902401),(1531,37346470605382040658878846230781783)]⟩ else 
  if s.den=27926124061231815189041473011324515 then some ⟨2297,20391,8190,33375740956396298706622981455717544,[(73,72850003622551587125535133254499725),(127,33375740956396298706622981455717544),(991,85864841514241348337969873184902401),(1663,33375740956396298706622981455717544),(2297,74087168935540706175348270723224083)]⟩ else 
  if s.den=34260676875833030564216615975349715 then some ⟨6121,44757,8190,110805069007143752348868318929263501,[(13,16010870568026150143367861788319143),(73,73655102270165803338417278509907001),(127,18353957223351589183569288426740465),(991,85864841514241348337969873184902401),(3061,15205771920411933930485716532911867)]⟩ else 
  if s.den=36946910933395894770492992268745315 then some ⟨3301,38525,8190,110805069007143752348868318929263501,[(73,72850003622551587125535133254499725),(991,85864841514241348337969873184902401),(1531,18523808759985762845039445151429952),(3301,25773109666056082970792593155477408)]⟩ else 
  if s.den=209709603156973980083569906385115605515 then some ⟨6143,50521,8190,13470927611129568435437723221304734,[(13,15143448413384967395843865132515576),(73,74522524424806986085941275165710567),(127,18353957223351589183569288426740465),(991,85864841514241348337969873184902401),(6121,55601693941329814291401079645713761)]⟩ else 
  if s.den=1288246092193291159653369934923765164678645 then some ⟨7927,57957,8190,11742580427590747052586386715384448,[(13,11742580427590747052586386715384448),(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(991,11742580427590747052586386715384448),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654)]⟩ else 
  if s.den=83645892196137650013889410116686362797198806532765 then some ⟨8191,42041,42041,16188119546201967767815922905343271,[(13,16188119546201967767815922905343271),(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654),(7927,16188119546201967767815922905343271),(8191,41548518549565135954013993581412481)]⟩ else none
private def state677 : State := ⟨6121,[73,1663,3967,6091,6121],0,25873631977490776558661981238397161280265194045440,12950532212347967533766662135303626321825855330245⟩
private def state678 : State := ⟨1663,[31,73,1523,1531,1663],0,57098845441599986155390433922908160,28605603023285766715364470991933285⟩
private def pick678 (s : State) : Option Offer :=
  if s.den=87561750854277731915730645706307785385 then some ⟨6091,47405,8190,14356391389977363715362286992164043,[(31,14356391389977363715362286992164043),(73,72850003622551587125535133254499725),(1523,14356391389977363715362286992164043),(1663,14356391389977363715362286992164043),(3061,111203387882659628582802159291427521)]⟩ else 
  if s.den=691197100034844911286051566484670989655145 then some ⟨6091,51289,8190,13269214331374698803383751191552505,[(73,72850003622551587125535133254499725),(1531,13891911284790302652107556947612501),(1663,13269214331374698803383751191552505),(3967,85799890802052058361919971616683866),(6091,13269214331374698803383751191552505)]⟩ else 
  if s.den=17415499811417206053042641528529306058459297489745 then some ⟨8191,99317,99317,6852449568974867615078478154430122,[(73,72850003622551587125535133254499725),(1523,6852449568974867615078478154430122),(1663,6852449568974867615078478154430122),(3967,6852449568974867615078478154430122),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=26740057814807714159083118111991934258148621378885 then some ⟨8191,43703,43703,15572494653499231790191730884917201,[(31,15572494653499231790191730884917201),(73,72850003622551587125535133254499725),(1663,15572494653499231790191730884917201),(6091,15572494653499231790191730884917201),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else none
private def state679 : State := ⟨383,[13,31,73,127,383],1,14697053412142675478446080,7377067616722899427847515⟩
private def pick679 (s : State) : Option Offer :=
  if s.den=34571823285401645372569743668365 then some ⟨3301,13135,8190,110805069007143752348868318929263501,[(13,51813074521650317999752509696500680),(31,171599781604104116723839943233367732),(73,72850003622551587125535133254499725),(127,51813074521650317999752509696500680),(3061,111203387882659628582802159291427521)]⟩ else 
  if s.den=27929436438362399938113570824034665 then some ⟨1663,112621,8190,6042964756500802931307209267041995,[(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(1487,6042964756500802931307209267041995),(1531,222406775765319257165604318582855041),(1663,6042964756500802931307209267041995)]⟩ else 
  if s.den=52652886863666705902423719606919895 then some ⟨3967,15717,8190,43301185585154732259766444923556431,[(13,43301185585154732259766444923556431),(31,43301185585154732259766444923556431),(73,72850003622551587125535133254499725),(1523,111751187822968296703899706874143912),(3061,111203387882659628582802159291427521)]⟩ else 
  if s.den=57492942123622936254583483720490995 then some ⟨3967,17423,8190,110805069007143752348868318929263501,[(31,43226926692192386110692912529442101),(73,72850003622551587125535133254499725),(127,43226926692192386110692912529442101),(1663,39061283007626523958373943342910890),(3061,111203387882659628582802159291427521)]⟩ else 
  if s.den=114121588665110831374852723849272865 then some ⟨3301,13121,8190,110805069007143752348868318929263501,[(31,171599781604104116723839943233367732),(73,72850003622551587125535133254499725),(3061,111203387882659628582802159291427521),(3301,51868358649636226425329564428285682)]⟩ else 
  if s.den=208874002188165822314914895680651223465 then some ⟨6091,18303,8190,37183234105986828767237568423948884,[(13,37183234105986828767237568423948884),(73,72850003622551587125535133254499725),(1523,37183234105986828767237568423948884),(3061,111203387882659628582802159291427521),(3967,85799890802052058361919971616683866)]⟩ else 
  if s.den=228074501404412188121932679919187777165 then some ⟨6121,20189,8190,110805069007143752348868318929263501,[(73,72850003622551587125535133254499725),(127,33709680214070876562818822867082888),(1663,33709680214070876562818822867082888),(3061,33709680214070876562818822867082888),(3967,85799890802052058361919971616683866)]⟩ else 
  if s.den=1272251547328118023720146629590846602125315 then some ⟨6091,122989,8190,5533541486164428745064592889311536,[(13,14011000594794734707193280664584810),(73,75654972243397218774591859633641334),(3061,111203387882659628582802159291427521),(3967,85799890802052058361919971616683866),(6091,5533541486164428745064592889311536)]⟩ else 
  if s.den=1396044023096407003494349933785348384026965 then some ⟨6143,22505,8190,30240601370445542187369438563143143,[(73,72850003622551587125535133254499725),(127,30240601370445542187369438563143143),(1663,30240601370445542187369438563143143),(3967,85799890802052058361919971616683866),(6121,55601693941329814291401079645713761)]⟩ else 
  if s.den=68032602275979783488821125105849853511374965678335 then some ⟨7933,56461,8190,12053713781935795096203560242708001,[(73,72850003622551587125535133254499725),(127,18353957223351589183569288426740465),(1663,12053713781935795096203560242708001),(6121,55601693941329814291401079645713761),(6143,27699012366376757302675995720941654),(7933,12053713781935795096203560242708001)]⟩ else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro (fun _ => none) state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state2,state3] ⟨checked2,checked3,True.intro⟩ pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state4,state5] ⟨checked4,checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro (fun _ => none) state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro (fun _ => none) state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state6,state7,state8,state9,state10,state11] ⟨checked6,checked7,checked8,checked9,checked10,checked11,True.intro⟩ pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state1,state12] ⟨checked1,checked12,True.intro⟩ (fun _ => none) state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state13,state14,state15] ⟨checked13,checked14,checked15,True.intro⟩ pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro (fun _ => none) state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state18] ⟨checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [state19] ⟨checked19,True.intro⟩ pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro (fun _ => none) state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state23] ⟨checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state21,state24] ⟨checked21,checked24,True.intro⟩ pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state25,state26,state27,state28] ⟨checked25,checked26,checked27,checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state20,state29,state30,state31] ⟨checked20,checked29,checked30,checked31,True.intro⟩ pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state33,state34,state35] ⟨checked33,checked34,checked35,True.intro⟩ pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro (fun _ => none) state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state38,state39] ⟨checked38,checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro (fun _ => none) state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro (fun _ => none) state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state43,state44] ⟨checked43,checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state42,state45,state46] ⟨checked42,checked45,checked46,True.intro⟩ (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro (fun _ => none) state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state50,state51] ⟨checked50,checked51,True.intro⟩ (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state52] ⟨checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state48,state49,state53,state54] ⟨checked48,checked49,checked53,checked54,True.intro⟩ pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro (fun _ => none) state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state59] ⟨checked59,True.intro⟩ (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro (fun _ => none) state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state61] ⟨checked61,True.intro⟩ (fun _ => none) state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [state63] ⟨checked63,True.intro⟩ pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state65,state66] ⟨checked65,checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro (fun _ => none) state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro (fun _ => none) state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state69] ⟨checked69,True.intro⟩ pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [state70] ⟨checked70,True.intro⟩ pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state72] ⟨checked72,True.intro⟩ (fun _ => none) state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state73] ⟨checked73,True.intro⟩ (fun _ => none) state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro (fun _ => none) state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state76,state78] ⟨checked76,checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro pick81 state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state74,state75,state79,state80,state81] ⟨checked74,checked75,checked79,checked80,checked81,True.intro⟩ pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state83] ⟨checked83,True.intro⟩ (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro (fun _ => none) state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state82,state84,state85] ⟨checked82,checked84,checked85,True.intro⟩ pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state90,state91] ⟨checked90,checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state88,state89,state92] ⟨checked88,checked89,checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state94] ⟨checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [] True.intro pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro (fun _ => none) state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state96,state97,state98] ⟨checked96,checked97,checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ (fun _ => none) state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro (fun _ => none) state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [state101] ⟨checked101,True.intro⟩ (fun _ => none) state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state103,state104] ⟨checked103,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state106] ⟨checked106,True.intro⟩ (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro (fun _ => none) state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro (fun _ => none) state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [state108,state109] ⟨checked108,checked109,True.intro⟩ pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro (fun _ => none) state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro (fun _ => none) state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro (fun _ => none) state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state112,state113] ⟨checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state111,state114,state115,state116] ⟨checked111,checked114,checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro (fun _ => none) state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ (fun _ => none) state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro (fun _ => none) state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state120,state121] ⟨checked120,checked121,True.intro⟩ pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state110,state117,state118,state122] ⟨checked110,checked117,checked118,checked122,True.intro⟩ pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro (fun _ => none) state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state95,state100,state102,state105,state107,state123,state124,state125] ⟨checked95,checked100,checked102,checked105,checked107,checked123,checked124,checked125,True.intro⟩ pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro (fun _ => none) state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [] True.intro (fun _ => none) state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state128,state129] ⟨checked128,checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state130,state131] ⟨checked130,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [state87,state126,state127,state132] ⟨checked87,checked126,checked127,checked132,True.intro⟩ pick133 state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro (fun _ => none) state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [state134] ⟨checked134,True.intro⟩ pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state135] ⟨checked135,True.intro⟩ pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro (fun _ => none) state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state137] ⟨checked137,True.intro⟩ (fun _ => none) state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [state139] ⟨checked139,True.intro⟩ pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state68,state71,state86,state133,state136,state138,state140] ⟨checked68,checked71,checked86,checked133,checked136,checked138,checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state64,state67,state141,state142,state143] ⟨checked64,checked67,checked141,checked142,checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro (fun _ => none) state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [state145] ⟨checked145,True.intro⟩ pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state146,state147] ⟨checked146,checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state151,state152] ⟨checked151,checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [state153] ⟨checked153,True.intro⟩ pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state148,state149,state154] ⟨checked148,checked149,checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro (fun _ => none) state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [] True.intro pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [state62,state144,state155,state156,state157] ⟨checked62,checked144,checked155,checked156,checked157,True.intro⟩ pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [] True.intro (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro (fun _ => none) state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro (fun _ => none) state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro (fun _ => none) state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state162] ⟨checked162,True.intro⟩ (fun _ => none) state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state163] ⟨checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [state164,state165] ⟨checked164,checked165,True.intro⟩ pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state161,state166] ⟨checked161,checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state159,state160,state167] ⟨checked159,checked160,checked167,True.intro⟩ pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro pick170 state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state174] ⟨checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state170,state171,state172,state175,state176] ⟨checked170,checked171,checked172,checked175,checked176,True.intro⟩ pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state178] ⟨checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ (fun _ => none) state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state181] ⟨checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [state179,state182,state183] ⟨checked179,checked182,checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state169,state177,state184] ⟨checked169,checked177,checked184,True.intro⟩ pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro (fun _ => none) state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ (fun _ => none) state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro (fun _ => none) state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro (fun _ => none) state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro (fun _ => none) state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro (fun _ => none) state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state193] ⟨checked193,True.intro⟩ pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro (fun _ => none) state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state192,state194,state195] ⟨checked192,checked194,checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [] True.intro (fun _ => none) state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state198] ⟨checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state188,state189,state190,state196,state197,state199] ⟨checked188,checked189,checked190,checked196,checked197,checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [state187,state200] ⟨checked187,checked200,True.intro⟩ pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ (fun _ => none) state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro (fun _ => none) state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro (fun _ => none) state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ (fun _ => none) state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [state205,state206,state208] ⟨checked205,checked206,checked208,True.intro⟩ pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state201,state203,state204,state209,state210] ⟨checked201,checked203,checked204,checked209,checked210,True.intro⟩ (fun _ => none) state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro (fun _ => none) state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state213,state214] ⟨checked213,checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [state216,state217] ⟨checked216,checked217,True.intro⟩ pick218 state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state212,state218] ⟨checked212,checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro (fun _ => none) state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro (fun _ => none) state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state221] ⟨checked221,True.intro⟩ (fun _ => none) state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state222] ⟨checked222,True.intro⟩ pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro (fun _ => none) state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state224] ⟨checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [state220,state223,state225] ⟨checked220,checked223,checked225,True.intro⟩ pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state228] ⟨checked228,True.intro⟩ (fun _ => none) state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state229] ⟨checked229,True.intro⟩ (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro (fun _ => none) state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state232] ⟨checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [state230,state231,state233] ⟨checked230,checked231,checked233,True.intro⟩ pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro (fun _ => none) state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [] True.intro pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro (fun _ => none) state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state237,state238] ⟨checked237,checked238,True.intro⟩ pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [state239] ⟨checked239,True.intro⟩ pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro (fun _ => none) state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [state242] ⟨checked242,True.intro⟩ pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state236,state240,state241,state243] ⟨checked236,checked240,checked241,checked243,True.intro⟩ (fun _ => none) state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state227,state234,state235,state244] ⟨checked227,checked234,checked235,checked244,True.intro⟩ pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [] True.intro pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state246,state247] ⟨checked246,checked247,True.intro⟩ pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro (fun _ => none) state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state226,state245,state249,state250] ⟨checked226,checked245,checked249,checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [] True.intro (fun _ => none) state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [state251,state252,state253] ⟨checked251,checked252,checked253,True.intro⟩ pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state158,state168,state185,state211,state219,state254] ⟨checked158,checked168,checked185,checked211,checked219,checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro (fun _ => none) state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro (fun _ => none) state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [state258] ⟨checked258,True.intro⟩ pick259 state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro (fun _ => none) state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state41,state47,state56,state57,state58,state60,state255,state256,state259,state261] ⟨checked41,checked47,checked56,checked57,checked58,checked60,checked255,checked256,checked259,checked261,True.intro⟩ pick262 state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [state263] ⟨checked263,True.intro⟩ (fun _ => none) state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [] True.intro (fun _ => none) state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [] True.intro pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro pick267 state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [state267] ⟨checked267,True.intro⟩ (fun _ => none) state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [] True.intro (fun _ => none) state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [state268,state269,state270,state271] ⟨checked268,checked269,checked270,checked271,True.intro⟩ pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [state273] ⟨checked273,True.intro⟩ pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [] True.intro (fun _ => none) state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [state266,state272,state274,state275] ⟨checked266,checked272,checked274,checked275,True.intro⟩ pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [] True.intro (fun _ => none) state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [state277] ⟨checked277,True.intro⟩ (fun _ => none) state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [] True.intro (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [state279] ⟨checked279,True.intro⟩ pick280 state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [] True.intro pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state278,state280,state281] ⟨checked278,checked280,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro pick283 state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [state283] ⟨checked283,True.intro⟩ (fun _ => none) state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state284] ⟨checked284,True.intro⟩ (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state285] ⟨checked285,True.intro⟩ pick286 state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [] True.intro (fun _ => none) state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [state276,state282,state286,state287] ⟨checked276,checked282,checked286,checked287,True.intro⟩ pick288 state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [] True.intro (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [state289] ⟨checked289,True.intro⟩ pick290 state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [] True.intro pick291 state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state290,state291] ⟨checked290,checked291,True.intro⟩ pick292 state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [state292] ⟨checked292,True.intro⟩ pick293 state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro pick294 state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [] True.intro pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [state264,state265,state288,state293,state294,state295] ⟨checked264,checked265,checked288,checked293,checked294,checked295,True.intro⟩ pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [] True.intro (fun _ => none) state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [state297] ⟨checked297,True.intro⟩ (fun _ => none) state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [state298] ⟨checked298,True.intro⟩ pick299 state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [state299] ⟨checked299,True.intro⟩ pick300 state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [state300] ⟨checked300,True.intro⟩ pick301 state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [] True.intro (fun _ => none) state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [state302] ⟨checked302,True.intro⟩ (fun _ => none) state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro pick304 state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [state296,state301,state303,state304] ⟨checked296,checked301,checked303,checked304,True.intro⟩ pick305 state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [] True.intro (fun _ => none) state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [state306] ⟨checked306,True.intro⟩ pick307 state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [state40,state262,state305,state307] ⟨checked40,checked262,checked305,checked307,True.intro⟩ pick308 state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [] True.intro pick309 state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [state36,state37,state308,state309] ⟨checked36,checked37,checked308,checked309,True.intro⟩ (fun _ => none) state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [] True.intro (fun _ => none) state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [] True.intro (fun _ => none) state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [state312] ⟨checked312,True.intro⟩ (fun _ => none) state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [] True.intro (fun _ => none) state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro (fun _ => none) state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [state314,state315] ⟨checked314,checked315,True.intro⟩ pick316 state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro (fun _ => none) state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [] True.intro (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [state317,state318] ⟨checked317,checked318,True.intro⟩ pick319 state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [state319] ⟨checked319,True.intro⟩ (fun _ => none) state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro pick321 state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [state320,state321] ⟨checked320,checked321,True.intro⟩ pick322 state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [] True.intro (fun _ => none) state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [] True.intro (fun _ => none) state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [] True.intro (fun _ => none) state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [state324,state325,state326] ⟨checked324,checked325,checked326,True.intro⟩ pick327 state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [] True.intro (fun _ => none) state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [] True.intro (fun _ => none) state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro (fun _ => none) state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [state330] ⟨checked330,True.intro⟩ (fun _ => none) state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [] True.intro pick332 state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [] True.intro (fun _ => none) state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [state332,state333] ⟨checked332,checked333,True.intro⟩ (fun _ => none) state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [] True.intro (fun _ => none) state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [] True.intro pick336 state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [] True.intro pick337 state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [state331,state334,state335,state336,state337] ⟨checked331,checked334,checked335,checked336,checked337,True.intro⟩ pick338 state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [state328,state329,state338] ⟨checked328,checked329,checked338,True.intro⟩ pick339 state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [] True.intro (fun _ => none) state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [state327,state339,state340] ⟨checked327,checked339,checked340,True.intro⟩ (fun _ => none) state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [] True.intro pick342 state342 (by decide +kernel)
  have checked343 : impossible state343 := replay [state341,state342] ⟨checked341,checked342,True.intro⟩ (fun _ => none) state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state323,state343] ⟨checked323,checked343,True.intro⟩ (fun _ => none) state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [] True.intro (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [] True.intro (fun _ => none) state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [state345,state346] ⟨checked345,checked346,True.intro⟩ pick347 state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [state347] ⟨checked347,True.intro⟩ pick348 state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [state348] ⟨checked348,True.intro⟩ (fun _ => none) state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [state349] ⟨checked349,True.intro⟩ pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [] True.intro (fun _ => none) state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [state351] ⟨checked351,True.intro⟩ (fun _ => none) state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [state311,state313,state316,state322,state344,state350,state352] ⟨checked311,checked313,checked316,checked322,checked344,checked350,checked352,True.intro⟩ pick353 state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [] True.intro (fun _ => none) state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [] True.intro (fun _ => none) state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [] True.intro (fun _ => none) state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [state354,state355,state356] ⟨checked354,checked355,checked356,True.intro⟩ pick357 state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [] True.intro (fun _ => none) state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [state357,state358] ⟨checked357,checked358,True.intro⟩ pick359 state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [] True.intro (fun _ => none) state360 (by decide +kernel)
  have checked361 : impossible state361 := replay [state359,state360] ⟨checked359,checked360,True.intro⟩ pick361 state361 (by decide +kernel)
  have checked362 : impossible state362 := replay [] True.intro pick362 state362 (by decide +kernel)
  have checked363 : impossible state363 := replay [state362] ⟨checked362,True.intro⟩ pick363 state363 (by decide +kernel)
  have checked364 : impossible state364 := replay [state363] ⟨checked363,True.intro⟩ (fun _ => none) state364 (by decide +kernel)
  have checked365 : impossible state365 := replay [] True.intro (fun _ => none) state365 (by decide +kernel)
  have checked366 : impossible state366 := replay [] True.intro pick366 state366 (by decide +kernel)
  have checked367 : impossible state367 := replay [state366] ⟨checked366,True.intro⟩ pick367 state367 (by decide +kernel)
  have checked368 : impossible state368 := replay [state367] ⟨checked367,True.intro⟩ pick368 state368 (by decide +kernel)
  have checked369 : impossible state369 := replay [state368] ⟨checked368,True.intro⟩ (fun _ => none) state369 (by decide +kernel)
  have checked370 : impossible state370 := replay [] True.intro (fun _ => none) state370 (by decide +kernel)
  have checked371 : impossible state371 := replay [] True.intro (fun _ => none) state371 (by decide +kernel)
  have checked372 : impossible state372 := replay [state365,state369,state370,state371] ⟨checked365,checked369,checked370,checked371,True.intro⟩ pick372 state372 (by decide +kernel)
  have checked373 : impossible state373 := replay [state364,state372] ⟨checked364,checked372,True.intro⟩ (fun _ => none) state373 (by decide +kernel)
  have checked374 : impossible state374 := replay [state353,state361,state373] ⟨checked353,checked361,checked373,True.intro⟩ pick374 state374 (by decide +kernel)
  have checked375 : impossible state375 := replay [] True.intro pick375 state375 (by decide +kernel)
  have checked376 : impossible state376 := replay [state375] ⟨checked375,True.intro⟩ (fun _ => none) state376 (by decide +kernel)
  have checked377 : impossible state377 := replay [] True.intro (fun _ => none) state377 (by decide +kernel)
  have checked378 : impossible state378 := replay [] True.intro (fun _ => none) state378 (by decide +kernel)
  have checked379 : impossible state379 := replay [state378] ⟨checked378,True.intro⟩ pick379 state379 (by decide +kernel)
  have checked380 : impossible state380 := replay [state379] ⟨checked379,True.intro⟩ (fun _ => none) state380 (by decide +kernel)
  have checked381 : impossible state381 := replay [state377,state380] ⟨checked377,checked380,True.intro⟩ pick381 state381 (by decide +kernel)
  have checked382 : impossible state382 := replay [] True.intro (fun _ => none) state382 (by decide +kernel)
  have checked383 : impossible state383 := replay [state382] ⟨checked382,True.intro⟩ pick383 state383 (by decide +kernel)
  have checked384 : impossible state384 := replay [] True.intro pick384 state384 (by decide +kernel)
  have checked385 : impossible state385 := replay [state381,state383,state384] ⟨checked381,checked383,checked384,True.intro⟩ (fun _ => none) state385 (by decide +kernel)
  have checked386 : impossible state386 := replay [] True.intro (fun _ => none) state386 (by decide +kernel)
  have checked387 : impossible state387 := replay [state386] ⟨checked386,True.intro⟩ pick387 state387 (by decide +kernel)
  have checked388 : impossible state388 := replay [state387] ⟨checked387,True.intro⟩ (fun _ => none) state388 (by decide +kernel)
  have checked389 : impossible state389 := replay [state388] ⟨checked388,True.intro⟩ pick389 state389 (by decide +kernel)
  have checked390 : impossible state390 := replay [] True.intro pick390 state390 (by decide +kernel)
  have checked391 : impossible state391 := replay [] True.intro (fun _ => none) state391 (by decide +kernel)
  have checked392 : impossible state392 := replay [state391] ⟨checked391,True.intro⟩ (fun _ => none) state392 (by decide +kernel)
  have checked393 : impossible state393 := replay [state385,state389,state390,state392] ⟨checked385,checked389,checked390,checked392,True.intro⟩ (fun _ => none) state393 (by decide +kernel)
  have checked394 : impossible state394 := replay [] True.intro (fun _ => none) state394 (by decide +kernel)
  have checked395 : impossible state395 := replay [state376,state393,state394] ⟨checked376,checked393,checked394,True.intro⟩ (fun _ => none) state395 (by decide +kernel)
  have checked396 : impossible state396 := replay [] True.intro (fun _ => none) state396 (by decide +kernel)
  have checked397 : impossible state397 := replay [] True.intro pick397 state397 (by decide +kernel)
  have checked398 : impossible state398 := replay [] True.intro (fun _ => none) state398 (by decide +kernel)
  have checked399 : impossible state399 := replay [state398] ⟨checked398,True.intro⟩ (fun _ => none) state399 (by decide +kernel)
  have checked400 : impossible state400 := replay [state399] ⟨checked399,True.intro⟩ pick400 state400 (by decide +kernel)
  have checked401 : impossible state401 := replay [] True.intro (fun _ => none) state401 (by decide +kernel)
  have checked402 : impossible state402 := replay [] True.intro (fun _ => none) state402 (by decide +kernel)
  have checked403 : impossible state403 := replay [state396,state397,state400,state401,state402] ⟨checked396,checked397,checked400,checked401,checked402,True.intro⟩ pick403 state403 (by decide +kernel)
  have checked404 : impossible state404 := replay [] True.intro (fun _ => none) state404 (by decide +kernel)
  have checked405 : impossible state405 := replay [state404] ⟨checked404,True.intro⟩ (fun _ => none) state405 (by decide +kernel)
  have checked406 : impossible state406 := replay [state405] ⟨checked405,True.intro⟩ (fun _ => none) state406 (by decide +kernel)
  have checked407 : impossible state407 := replay [] True.intro pick407 state407 (by decide +kernel)
  have checked408 : impossible state408 := replay [state406,state407] ⟨checked406,checked407,True.intro⟩ pick408 state408 (by decide +kernel)
  have checked409 : impossible state409 := replay [state408] ⟨checked408,True.intro⟩ pick409 state409 (by decide +kernel)
  have checked410 : impossible state410 := replay [] True.intro (fun _ => none) state410 (by decide +kernel)
  have checked411 : impossible state411 := replay [state410] ⟨checked410,True.intro⟩ (fun _ => none) state411 (by decide +kernel)
  have checked412 : impossible state412 := replay [] True.intro (fun _ => none) state412 (by decide +kernel)
  have checked413 : impossible state413 := replay [] True.intro pick413 state413 (by decide +kernel)
  have checked414 : impossible state414 := replay [state413] ⟨checked413,True.intro⟩ pick414 state414 (by decide +kernel)
  have checked415 : impossible state415 := replay [state414] ⟨checked414,True.intro⟩ (fun _ => none) state415 (by decide +kernel)
  have checked416 : impossible state416 := replay [] True.intro pick416 state416 (by decide +kernel)
  have checked417 : impossible state417 := replay [state415,state416] ⟨checked415,checked416,True.intro⟩ pick417 state417 (by decide +kernel)
  have checked418 : impossible state418 := replay [] True.intro (fun _ => none) state418 (by decide +kernel)
  have checked419 : impossible state419 := replay [state418] ⟨checked418,True.intro⟩ (fun _ => none) state419 (by decide +kernel)
  have checked420 : impossible state420 := replay [] True.intro pick420 state420 (by decide +kernel)
  have checked421 : impossible state421 := replay [state419,state420] ⟨checked419,checked420,True.intro⟩ pick421 state421 (by decide +kernel)
  have checked422 : impossible state422 := replay [] True.intro (fun _ => none) state422 (by decide +kernel)
  have checked423 : impossible state423 := replay [state422] ⟨checked422,True.intro⟩ pick423 state423 (by decide +kernel)
  have checked424 : impossible state424 := replay [] True.intro pick424 state424 (by decide +kernel)
  have checked425 : impossible state425 := replay [state424] ⟨checked424,True.intro⟩ pick425 state425 (by decide +kernel)
  have checked426 : impossible state426 := replay [] True.intro pick426 state426 (by decide +kernel)
  have checked427 : impossible state427 := replay [state423,state425,state426] ⟨checked423,checked425,checked426,True.intro⟩ pick427 state427 (by decide +kernel)
  have checked428 : impossible state428 := replay [] True.intro pick428 state428 (by decide +kernel)
  have checked429 : impossible state429 := replay [state427,state428] ⟨checked427,checked428,True.intro⟩ pick429 state429 (by decide +kernel)
  have checked430 : impossible state430 := replay [] True.intro (fun _ => none) state430 (by decide +kernel)
  have checked431 : impossible state431 := replay [] True.intro pick431 state431 (by decide +kernel)
  have checked432 : impossible state432 := replay [] True.intro (fun _ => none) state432 (by decide +kernel)
  have checked433 : impossible state433 := replay [state432] ⟨checked432,True.intro⟩ pick433 state433 (by decide +kernel)
  have checked434 : impossible state434 := replay [] True.intro pick434 state434 (by decide +kernel)
  have checked435 : impossible state435 := replay [state430,state431,state433,state434] ⟨checked430,checked431,checked433,checked434,True.intro⟩ pick435 state435 (by decide +kernel)
  have checked436 : impossible state436 := replay [] True.intro pick436 state436 (by decide +kernel)
  have checked437 : impossible state437 := replay [state429,state435,state436] ⟨checked429,checked435,checked436,True.intro⟩ pick437 state437 (by decide +kernel)
  have checked438 : impossible state438 := replay [] True.intro (fun _ => none) state438 (by decide +kernel)
  have checked439 : impossible state439 := replay [state411,state412,state417,state421,state437,state438] ⟨checked411,checked412,checked417,checked421,checked437,checked438,True.intro⟩ pick439 state439 (by decide +kernel)
  have checked440 : impossible state440 := replay [] True.intro (fun _ => none) state440 (by decide +kernel)
  have checked441 : impossible state441 := replay [] True.intro (fun _ => none) state441 (by decide +kernel)
  have checked442 : impossible state442 := replay [] True.intro (fun _ => none) state442 (by decide +kernel)
  have checked443 : impossible state443 := replay [] True.intro (fun _ => none) state443 (by decide +kernel)
  have checked444 : impossible state444 := replay [] True.intro pick444 state444 (by decide +kernel)
  have checked445 : impossible state445 := replay [state444] ⟨checked444,True.intro⟩ (fun _ => none) state445 (by decide +kernel)
  have checked446 : impossible state446 := replay [state443,state445] ⟨checked443,checked445,True.intro⟩ (fun _ => none) state446 (by decide +kernel)
  have checked447 : impossible state447 := replay [] True.intro (fun _ => none) state447 (by decide +kernel)
  have checked448 : impossible state448 := replay [state447] ⟨checked447,True.intro⟩ pick448 state448 (by decide +kernel)
  have checked449 : impossible state449 := replay [state442,state446,state448] ⟨checked442,checked446,checked448,True.intro⟩ pick449 state449 (by decide +kernel)
  have checked450 : impossible state450 := replay [] True.intro pick450 state450 (by decide +kernel)
  have checked451 : impossible state451 := replay [] True.intro (fun _ => none) state451 (by decide +kernel)
  have checked452 : impossible state452 := replay [] True.intro pick452 state452 (by decide +kernel)
  have checked453 : impossible state453 := replay [state452] ⟨checked452,True.intro⟩ (fun _ => none) state453 (by decide +kernel)
  have checked454 : impossible state454 := replay [] True.intro (fun _ => none) state454 (by decide +kernel)
  have checked455 : impossible state455 := replay [] True.intro (fun _ => none) state455 (by decide +kernel)
  have checked456 : impossible state456 := replay [] True.intro (fun _ => none) state456 (by decide +kernel)
  have checked457 : impossible state457 := replay [state456] ⟨checked456,True.intro⟩ pick457 state457 (by decide +kernel)
  have checked458 : impossible state458 := replay [state454,state455,state457] ⟨checked454,checked455,checked457,True.intro⟩ pick458 state458 (by decide +kernel)
  have checked459 : impossible state459 := replay [state451,state453,state458] ⟨checked451,checked453,checked458,True.intro⟩ pick459 state459 (by decide +kernel)
  have checked460 : impossible state460 := replay [state450,state459] ⟨checked450,checked459,True.intro⟩ pick460 state460 (by decide +kernel)
  have checked461 : impossible state461 := replay [] True.intro pick461 state461 (by decide +kernel)
  have checked462 : impossible state462 := replay [state449,state460,state461] ⟨checked449,checked460,checked461,True.intro⟩ pick462 state462 (by decide +kernel)
  have checked463 : impossible state463 := replay [] True.intro (fun _ => none) state463 (by decide +kernel)
  have checked464 : impossible state464 := replay [] True.intro (fun _ => none) state464 (by decide +kernel)
  have checked465 : impossible state465 := replay [state464] ⟨checked464,True.intro⟩ (fun _ => none) state465 (by decide +kernel)
  have checked466 : impossible state466 := replay [] True.intro pick466 state466 (by decide +kernel)
  have checked467 : impossible state467 := replay [] True.intro (fun _ => none) state467 (by decide +kernel)
  have checked468 : impossible state468 := replay [] True.intro (fun _ => none) state468 (by decide +kernel)
  have checked469 : impossible state469 := replay [] True.intro (fun _ => none) state469 (by decide +kernel)
  have checked470 : impossible state470 := replay [state466,state467,state468,state469] ⟨checked466,checked467,checked468,checked469,True.intro⟩ pick470 state470 (by decide +kernel)
  have checked471 : impossible state471 := replay [] True.intro pick471 state471 (by decide +kernel)
  have checked472 : impossible state472 := replay [] True.intro pick472 state472 (by decide +kernel)
  have checked473 : impossible state473 := replay [] True.intro (fun _ => none) state473 (by decide +kernel)
  have checked474 : impossible state474 := replay [state471,state472,state473] ⟨checked471,checked472,checked473,True.intro⟩ pick474 state474 (by decide +kernel)
  have checked475 : impossible state475 := replay [] True.intro pick475 state475 (by decide +kernel)
  have checked476 : impossible state476 := replay [state470,state474,state475] ⟨checked470,checked474,checked475,True.intro⟩ pick476 state476 (by decide +kernel)
  have checked477 : impossible state477 := replay [] True.intro pick477 state477 (by decide +kernel)
  have checked478 : impossible state478 := replay [state477] ⟨checked477,True.intro⟩ (fun _ => none) state478 (by decide +kernel)
  have checked479 : impossible state479 := replay [] True.intro pick479 state479 (by decide +kernel)
  have checked480 : impossible state480 := replay [] True.intro pick480 state480 (by decide +kernel)
  have checked481 : impossible state481 := replay [state479,state480] ⟨checked479,checked480,True.intro⟩ pick481 state481 (by decide +kernel)
  have checked482 : impossible state482 := replay [state481] ⟨checked481,True.intro⟩ (fun _ => none) state482 (by decide +kernel)
  have checked483 : impossible state483 := replay [state463,state465,state476,state478,state482] ⟨checked463,checked465,checked476,checked478,checked482,True.intro⟩ pick483 state483 (by decide +kernel)
  have checked484 : impossible state484 := replay [state403,state409,state439,state440,state441,state462,state483] ⟨checked403,checked409,checked439,checked440,checked441,checked462,checked483,True.intro⟩ (fun _ => none) state484 (by decide +kernel)
  have checked485 : impossible state485 := replay [] True.intro pick485 state485 (by decide +kernel)
  have checked486 : impossible state486 := replay [] True.intro pick486 state486 (by decide +kernel)
  have checked487 : impossible state487 := replay [] True.intro (fun _ => none) state487 (by decide +kernel)
  have checked488 : impossible state488 := replay [state486,state487] ⟨checked486,checked487,True.intro⟩ pick488 state488 (by decide +kernel)
  have checked489 : impossible state489 := replay [] True.intro (fun _ => none) state489 (by decide +kernel)
  have checked490 : impossible state490 := replay [state488,state489] ⟨checked488,checked489,True.intro⟩ pick490 state490 (by decide +kernel)
  have checked491 : impossible state491 := replay [] True.intro pick491 state491 (by decide +kernel)
  have checked492 : impossible state492 := replay [] True.intro (fun _ => none) state492 (by decide +kernel)
  have checked493 : impossible state493 := replay [state492] ⟨checked492,True.intro⟩ pick493 state493 (by decide +kernel)
  have checked494 : impossible state494 := replay [state16,state17,state32,state310,state374,state395,state484,state485,state490,state491,state493] ⟨checked16,checked17,checked32,checked310,checked374,checked395,checked484,checked485,checked490,checked491,checked493,True.intro⟩ pick494 state494 (by decide +kernel)
  have checked495 : impossible state495 := replay [] True.intro pick495 state495 (by decide +kernel)
  have checked496 : impossible state496 := replay [] True.intro (fun _ => none) state496 (by decide +kernel)
  have checked497 : impossible state497 := replay [state496] ⟨checked496,True.intro⟩ (fun _ => none) state497 (by decide +kernel)
  have checked498 : impossible state498 := replay [] True.intro pick498 state498 (by decide +kernel)
  have checked499 : impossible state499 := replay [state495,state497,state498] ⟨checked495,checked497,checked498,True.intro⟩ pick499 state499 (by decide +kernel)
  have checked500 : impossible state500 := replay [] True.intro (fun _ => none) state500 (by decide +kernel)
  have checked501 : impossible state501 := replay [state500] ⟨checked500,True.intro⟩ pick501 state501 (by decide +kernel)
  have checked502 : impossible state502 := replay [] True.intro (fun _ => none) state502 (by decide +kernel)
  have checked503 : impossible state503 := replay [state502] ⟨checked502,True.intro⟩ (fun _ => none) state503 (by decide +kernel)
  have checked504 : impossible state504 := replay [] True.intro (fun _ => none) state504 (by decide +kernel)
  have checked505 : impossible state505 := replay [state501,state503,state504] ⟨checked501,checked503,checked504,True.intro⟩ pick505 state505 (by decide +kernel)
  have checked506 : impossible state506 := replay [state499,state505] ⟨checked499,checked505,True.intro⟩ (fun _ => none) state506 (by decide +kernel)
  have checked507 : impossible state507 := replay [] True.intro (fun _ => none) state507 (by decide +kernel)
  have checked508 : impossible state508 := replay [state507] ⟨checked507,True.intro⟩ (fun _ => none) state508 (by decide +kernel)
  have checked509 : impossible state509 := replay [state508] ⟨checked508,True.intro⟩ pick509 state509 (by decide +kernel)
  have checked510 : impossible state510 := replay [state509] ⟨checked509,True.intro⟩ pick510 state510 (by decide +kernel)
  have checked511 : impossible state511 := replay [] True.intro (fun _ => none) state511 (by decide +kernel)
  have checked512 : impossible state512 := replay [state511] ⟨checked511,True.intro⟩ pick512 state512 (by decide +kernel)
  have checked513 : impossible state513 := replay [] True.intro (fun _ => none) state513 (by decide +kernel)
  have checked514 : impossible state514 := replay [state512,state513] ⟨checked512,checked513,True.intro⟩ pick514 state514 (by decide +kernel)
  have checked515 : impossible state515 := replay [state510,state514] ⟨checked510,checked514,True.intro⟩ pick515 state515 (by decide +kernel)
  have checked516 : impossible state516 := replay [state515] ⟨checked515,True.intro⟩ (fun _ => none) state516 (by decide +kernel)
  have checked517 : impossible state517 := replay [] True.intro (fun _ => none) state517 (by decide +kernel)
  have checked518 : impossible state518 := replay [state517] ⟨checked517,True.intro⟩ (fun _ => none) state518 (by decide +kernel)
  have checked519 : impossible state519 := replay [] True.intro (fun _ => none) state519 (by decide +kernel)
  have checked520 : impossible state520 := replay [state519] ⟨checked519,True.intro⟩ (fun _ => none) state520 (by decide +kernel)
  have checked521 : impossible state521 := replay [] True.intro (fun _ => none) state521 (by decide +kernel)
  have checked522 : impossible state522 := replay [state518,state520,state521] ⟨checked518,checked520,checked521,True.intro⟩ pick522 state522 (by decide +kernel)
  have checked523 : impossible state523 := replay [] True.intro pick523 state523 (by decide +kernel)
  have checked524 : impossible state524 := replay [state522,state523] ⟨checked522,checked523,True.intro⟩ pick524 state524 (by decide +kernel)
  have checked525 : impossible state525 := replay [] True.intro (fun _ => none) state525 (by decide +kernel)
  have checked526 : impossible state526 := replay [] True.intro (fun _ => none) state526 (by decide +kernel)
  have checked527 : impossible state527 := replay [state525,state526] ⟨checked525,checked526,True.intro⟩ pick527 state527 (by decide +kernel)
  have checked528 : impossible state528 := replay [] True.intro (fun _ => none) state528 (by decide +kernel)
  have checked529 : impossible state529 := replay [] True.intro (fun _ => none) state529 (by decide +kernel)
  have checked530 : impossible state530 := replay [] True.intro (fun _ => none) state530 (by decide +kernel)
  have checked531 : impossible state531 := replay [state530] ⟨checked530,True.intro⟩ (fun _ => none) state531 (by decide +kernel)
  have checked532 : impossible state532 := replay [state531] ⟨checked531,True.intro⟩ (fun _ => none) state532 (by decide +kernel)
  have checked533 : impossible state533 := replay [] True.intro (fun _ => none) state533 (by decide +kernel)
  have checked534 : impossible state534 := replay [state533] ⟨checked533,True.intro⟩ (fun _ => none) state534 (by decide +kernel)
  have checked535 : impossible state535 := replay [] True.intro pick535 state535 (by decide +kernel)
  have checked536 : impossible state536 := replay [state528,state529,state532,state534,state535] ⟨checked528,checked529,checked532,checked534,checked535,True.intro⟩ pick536 state536 (by decide +kernel)
  have checked537 : impossible state537 := replay [] True.intro pick537 state537 (by decide +kernel)
  have checked538 : impossible state538 := replay [state537] ⟨checked537,True.intro⟩ pick538 state538 (by decide +kernel)
  have checked539 : impossible state539 := replay [state538] ⟨checked538,True.intro⟩ pick539 state539 (by decide +kernel)
  have checked540 : impossible state540 := replay [] True.intro pick540 state540 (by decide +kernel)
  have checked541 : impossible state541 := replay [state527,state536,state539,state540] ⟨checked527,checked536,checked539,checked540,True.intro⟩ pick541 state541 (by decide +kernel)
  have checked542 : impossible state542 := replay [] True.intro pick542 state542 (by decide +kernel)
  have checked543 : impossible state543 := replay [state542] ⟨checked542,True.intro⟩ pick543 state543 (by decide +kernel)
  have checked544 : impossible state544 := replay [state543] ⟨checked543,True.intro⟩ pick544 state544 (by decide +kernel)
  have checked545 : impossible state545 := replay [] True.intro (fun _ => none) state545 (by decide +kernel)
  have checked546 : impossible state546 := replay [state545] ⟨checked545,True.intro⟩ pick546 state546 (by decide +kernel)
  have checked547 : impossible state547 := replay [] True.intro pick547 state547 (by decide +kernel)
  have checked548 : impossible state548 := replay [state544,state546,state547] ⟨checked544,checked546,checked547,True.intro⟩ (fun _ => none) state548 (by decide +kernel)
  have checked549 : impossible state549 := replay [] True.intro pick549 state549 (by decide +kernel)
  have checked550 : impossible state550 := replay [] True.intro (fun _ => none) state550 (by decide +kernel)
  have checked551 : impossible state551 := replay [] True.intro pick551 state551 (by decide +kernel)
  have checked552 : impossible state552 := replay [state549,state550,state551] ⟨checked549,checked550,checked551,True.intro⟩ (fun _ => none) state552 (by decide +kernel)
  have checked553 : impossible state553 := replay [] True.intro (fun _ => none) state553 (by decide +kernel)
  have checked554 : impossible state554 := replay [state553] ⟨checked553,True.intro⟩ pick554 state554 (by decide +kernel)
  have checked555 : impossible state555 := replay [state552,state554] ⟨checked552,checked554,True.intro⟩ pick555 state555 (by decide +kernel)
  have checked556 : impossible state556 := replay [] True.intro pick556 state556 (by decide +kernel)
  have checked557 : impossible state557 := replay [state555,state556] ⟨checked555,checked556,True.intro⟩ (fun _ => none) state557 (by decide +kernel)
  have checked558 : impossible state558 := replay [] True.intro (fun _ => none) state558 (by decide +kernel)
  have checked559 : impossible state559 := replay [state558] ⟨checked558,True.intro⟩ pick559 state559 (by decide +kernel)
  have checked560 : impossible state560 := replay [state524,state541,state548,state557,state559] ⟨checked524,checked541,checked548,checked557,checked559,True.intro⟩ pick560 state560 (by decide +kernel)
  have checked561 : impossible state561 := replay [] True.intro (fun _ => none) state561 (by decide +kernel)
  have checked562 : impossible state562 := replay [] True.intro pick562 state562 (by decide +kernel)
  have checked563 : impossible state563 := replay [state562] ⟨checked562,True.intro⟩ pick563 state563 (by decide +kernel)
  have checked564 : impossible state564 := replay [state561,state563] ⟨checked561,checked563,True.intro⟩ pick564 state564 (by decide +kernel)
  have checked565 : impossible state565 := replay [] True.intro (fun _ => none) state565 (by decide +kernel)
  have checked566 : impossible state566 := replay [] True.intro (fun _ => none) state566 (by decide +kernel)
  have checked567 : impossible state567 := replay [state565,state566] ⟨checked565,checked566,True.intro⟩ pick567 state567 (by decide +kernel)
  have checked568 : impossible state568 := replay [state567] ⟨checked567,True.intro⟩ pick568 state568 (by decide +kernel)
  have checked569 : impossible state569 := replay [] True.intro pick569 state569 (by decide +kernel)
  have checked570 : impossible state570 := replay [] True.intro (fun _ => none) state570 (by decide +kernel)
  have checked571 : impossible state571 := replay [] True.intro pick571 state571 (by decide +kernel)
  have checked572 : impossible state572 := replay [state569,state570,state571] ⟨checked569,checked570,checked571,True.intro⟩ pick572 state572 (by decide +kernel)
  have checked573 : impossible state573 := replay [] True.intro (fun _ => none) state573 (by decide +kernel)
  have checked574 : impossible state574 := replay [state573] ⟨checked573,True.intro⟩ (fun _ => none) state574 (by decide +kernel)
  have checked575 : impossible state575 := replay [] True.intro (fun _ => none) state575 (by decide +kernel)
  have checked576 : impossible state576 := replay [state575] ⟨checked575,True.intro⟩ pick576 state576 (by decide +kernel)
  have checked577 : impossible state577 := replay [] True.intro pick577 state577 (by decide +kernel)
  have checked578 : impossible state578 := replay [state577] ⟨checked577,True.intro⟩ pick578 state578 (by decide +kernel)
  have checked579 : impossible state579 := replay [state576,state578] ⟨checked576,checked578,True.intro⟩ pick579 state579 (by decide +kernel)
  have checked580 : impossible state580 := replay [] True.intro (fun _ => none) state580 (by decide +kernel)
  have checked581 : impossible state581 := replay [] True.intro (fun _ => none) state581 (by decide +kernel)
  have checked582 : impossible state582 := replay [] True.intro (fun _ => none) state582 (by decide +kernel)
  have checked583 : impossible state583 := replay [state580,state581,state582] ⟨checked580,checked581,checked582,True.intro⟩ (fun _ => none) state583 (by decide +kernel)
  have checked584 : impossible state584 := replay [] True.intro (fun _ => none) state584 (by decide +kernel)
  have checked585 : impossible state585 := replay [state584] ⟨checked584,True.intro⟩ (fun _ => none) state585 (by decide +kernel)
  have checked586 : impossible state586 := replay [state585] ⟨checked585,True.intro⟩ (fun _ => none) state586 (by decide +kernel)
  have checked587 : impossible state587 := replay [] True.intro pick587 state587 (by decide +kernel)
  have checked588 : impossible state588 := replay [state579,state583,state586,state587] ⟨checked579,checked583,checked586,checked587,True.intro⟩ pick588 state588 (by decide +kernel)
  have checked589 : impossible state589 := replay [] True.intro (fun _ => none) state589 (by decide +kernel)
  have checked590 : impossible state590 := replay [state589] ⟨checked589,True.intro⟩ (fun _ => none) state590 (by decide +kernel)
  have checked591 : impossible state591 := replay [] True.intro pick591 state591 (by decide +kernel)
  have checked592 : impossible state592 := replay [state588,state590,state591] ⟨checked588,checked590,checked591,True.intro⟩ pick592 state592 (by decide +kernel)
  have checked593 : impossible state593 := replay [] True.intro pick593 state593 (by decide +kernel)
  have checked594 : impossible state594 := replay [state593] ⟨checked593,True.intro⟩ pick594 state594 (by decide +kernel)
  have checked595 : impossible state595 := replay [state594] ⟨checked594,True.intro⟩ pick595 state595 (by decide +kernel)
  have checked596 : impossible state596 := replay [state564,state568,state572,state574,state592,state595] ⟨checked564,checked568,checked572,checked574,checked592,checked595,True.intro⟩ pick596 state596 (by decide +kernel)
  have checked597 : impossible state597 := replay [] True.intro (fun _ => none) state597 (by decide +kernel)
  have checked598 : impossible state598 := replay [state597] ⟨checked597,True.intro⟩ (fun _ => none) state598 (by decide +kernel)
  have checked599 : impossible state599 := replay [state596,state598] ⟨checked596,checked598,True.intro⟩ pick599 state599 (by decide +kernel)
  have checked600 : impossible state600 := replay [] True.intro pick600 state600 (by decide +kernel)
  have checked601 : impossible state601 := replay [] True.intro (fun _ => none) state601 (by decide +kernel)
  have checked602 : impossible state602 := replay [state601] ⟨checked601,True.intro⟩ pick602 state602 (by decide +kernel)
  have checked603 : impossible state603 := replay [state516,state560,state599,state600,state602] ⟨checked516,checked560,checked599,checked600,checked602,True.intro⟩ pick603 state603 (by decide +kernel)
  have checked604 : impossible state604 := replay [] True.intro (fun _ => none) state604 (by decide +kernel)
  have checked605 : impossible state605 := replay [] True.intro (fun _ => none) state605 (by decide +kernel)
  have checked606 : impossible state606 := replay [] True.intro (fun _ => none) state606 (by decide +kernel)
  have checked607 : impossible state607 := replay [state604,state605,state606] ⟨checked604,checked605,checked606,True.intro⟩ (fun _ => none) state607 (by decide +kernel)
  have checked608 : impossible state608 := replay [] True.intro pick608 state608 (by decide +kernel)
  have checked609 : impossible state609 := replay [state608] ⟨checked608,True.intro⟩ (fun _ => none) state609 (by decide +kernel)
  have checked610 : impossible state610 := replay [state609] ⟨checked609,True.intro⟩ (fun _ => none) state610 (by decide +kernel)
  have checked611 : impossible state611 := replay [] True.intro (fun _ => none) state611 (by decide +kernel)
  have checked612 : impossible state612 := replay [] True.intro (fun _ => none) state612 (by decide +kernel)
  have checked613 : impossible state613 := replay [state611,state612] ⟨checked611,checked612,True.intro⟩ pick613 state613 (by decide +kernel)
  have checked614 : impossible state614 := replay [] True.intro (fun _ => none) state614 (by decide +kernel)
  have checked615 : impossible state615 := replay [state614] ⟨checked614,True.intro⟩ (fun _ => none) state615 (by decide +kernel)
  have checked616 : impossible state616 := replay [] True.intro pick616 state616 (by decide +kernel)
  have checked617 : impossible state617 := replay [state616] ⟨checked616,True.intro⟩ (fun _ => none) state617 (by decide +kernel)
  have checked618 : impossible state618 := replay [state617] ⟨checked617,True.intro⟩ (fun _ => none) state618 (by decide +kernel)
  have checked619 : impossible state619 := replay [state618] ⟨checked618,True.intro⟩ (fun _ => none) state619 (by decide +kernel)
  have checked620 : impossible state620 := replay [state613,state615,state619] ⟨checked613,checked615,checked619,True.intro⟩ (fun _ => none) state620 (by decide +kernel)
  have checked621 : impossible state621 := replay [] True.intro (fun _ => none) state621 (by decide +kernel)
  have checked622 : impossible state622 := replay [state621] ⟨checked621,True.intro⟩ (fun _ => none) state622 (by decide +kernel)
  have checked623 : impossible state623 := replay [] True.intro pick623 state623 (by decide +kernel)
  have checked624 : impossible state624 := replay [state610,state620,state622,state623] ⟨checked610,checked620,checked622,checked623,True.intro⟩ pick624 state624 (by decide +kernel)
  have checked625 : impossible state625 := replay [] True.intro pick625 state625 (by decide +kernel)
  have checked626 : impossible state626 := replay [] True.intro (fun _ => none) state626 (by decide +kernel)
  have checked627 : impossible state627 := replay [] True.intro (fun _ => none) state627 (by decide +kernel)
  have checked628 : impossible state628 := replay [state626,state627] ⟨checked626,checked627,True.intro⟩ pick628 state628 (by decide +kernel)
  have checked629 : impossible state629 := replay [state625,state628] ⟨checked625,checked628,True.intro⟩ (fun _ => none) state629 (by decide +kernel)
  have checked630 : impossible state630 := replay [state629] ⟨checked629,True.intro⟩ pick630 state630 (by decide +kernel)
  have checked631 : impossible state631 := replay [] True.intro pick631 state631 (by decide +kernel)
  have checked632 : impossible state632 := replay [state607,state624,state630,state631] ⟨checked607,checked624,checked630,checked631,True.intro⟩ pick632 state632 (by decide +kernel)
  have checked633 : impossible state633 := replay [] True.intro (fun _ => none) state633 (by decide +kernel)
  have checked634 : impossible state634 := replay [] True.intro (fun _ => none) state634 (by decide +kernel)
  have checked635 : impossible state635 := replay [state634] ⟨checked634,True.intro⟩ pick635 state635 (by decide +kernel)
  have checked636 : impossible state636 := replay [] True.intro (fun _ => none) state636 (by decide +kernel)
  have checked637 : impossible state637 := replay [state635,state636] ⟨checked635,checked636,True.intro⟩ pick637 state637 (by decide +kernel)
  have checked638 : impossible state638 := replay [state637] ⟨checked637,True.intro⟩ (fun _ => none) state638 (by decide +kernel)
  have checked639 : impossible state639 := replay [] True.intro pick639 state639 (by decide +kernel)
  have checked640 : impossible state640 := replay [state639] ⟨checked639,True.intro⟩ (fun _ => none) state640 (by decide +kernel)
  have checked641 : impossible state641 := replay [state640] ⟨checked640,True.intro⟩ (fun _ => none) state641 (by decide +kernel)
  have checked642 : impossible state642 := replay [state633,state638,state641] ⟨checked633,checked638,checked641,True.intro⟩ pick642 state642 (by decide +kernel)
  have checked643 : impossible state643 := replay [] True.intro (fun _ => none) state643 (by decide +kernel)
  have checked644 : impossible state644 := replay [] True.intro (fun _ => none) state644 (by decide +kernel)
  have checked645 : impossible state645 := replay [] True.intro (fun _ => none) state645 (by decide +kernel)
  have checked646 : impossible state646 := replay [state645] ⟨checked645,True.intro⟩ pick646 state646 (by decide +kernel)
  have checked647 : impossible state647 := replay [state644,state646] ⟨checked644,checked646,True.intro⟩ pick647 state647 (by decide +kernel)
  have checked648 : impossible state648 := replay [] True.intro (fun _ => none) state648 (by decide +kernel)
  have checked649 : impossible state649 := replay [] True.intro (fun _ => none) state649 (by decide +kernel)
  have checked650 : impossible state650 := replay [] True.intro (fun _ => none) state650 (by decide +kernel)
  have checked651 : impossible state651 := replay [state650] ⟨checked650,True.intro⟩ (fun _ => none) state651 (by decide +kernel)
  have checked652 : impossible state652 := replay [state649,state651] ⟨checked649,checked651,True.intro⟩ pick652 state652 (by decide +kernel)
  have checked653 : impossible state653 := replay [] True.intro (fun _ => none) state653 (by decide +kernel)
  have checked654 : impossible state654 := replay [] True.intro (fun _ => none) state654 (by decide +kernel)
  have checked655 : impossible state655 := replay [state648,state652,state653,state654] ⟨checked648,checked652,checked653,checked654,True.intro⟩ pick655 state655 (by decide +kernel)
  have checked656 : impossible state656 := replay [] True.intro pick656 state656 (by decide +kernel)
  have checked657 : impossible state657 := replay [] True.intro (fun _ => none) state657 (by decide +kernel)
  have checked658 : impossible state658 := replay [state656,state657] ⟨checked656,checked657,True.intro⟩ (fun _ => none) state658 (by decide +kernel)
  have checked659 : impossible state659 := replay [state643,state647,state655,state658] ⟨checked643,checked647,checked655,checked658,True.intro⟩ (fun _ => none) state659 (by decide +kernel)
  have checked660 : impossible state660 := replay [] True.intro pick660 state660 (by decide +kernel)
  have checked661 : impossible state661 := replay [state642,state659,state660] ⟨checked642,checked659,checked660,True.intro⟩ pick661 state661 (by decide +kernel)
  have checked662 : impossible state662 := replay [] True.intro (fun _ => none) state662 (by decide +kernel)
  have checked663 : impossible state663 := replay [state662] ⟨checked662,True.intro⟩ (fun _ => none) state663 (by decide +kernel)
  have checked664 : impossible state664 := replay [state663] ⟨checked663,True.intro⟩ pick664 state664 (by decide +kernel)
  have checked665 : impossible state665 := replay [] True.intro pick665 state665 (by decide +kernel)
  have checked666 : impossible state666 := replay [] True.intro (fun _ => none) state666 (by decide +kernel)
  have checked667 : impossible state667 := replay [state665,state666] ⟨checked665,checked666,True.intro⟩ pick667 state667 (by decide +kernel)
  have checked668 : impossible state668 := replay [state664,state667] ⟨checked664,checked667,True.intro⟩ pick668 state668 (by decide +kernel)
  have checked669 : impossible state669 := replay [] True.intro (fun _ => none) state669 (by decide +kernel)
  have checked670 : impossible state670 := replay [state669] ⟨checked669,True.intro⟩ pick670 state670 (by decide +kernel)
  have checked671 : impossible state671 := replay [state670] ⟨checked670,True.intro⟩ pick671 state671 (by decide +kernel)
  have checked672 : impossible state672 := replay [state668,state671] ⟨checked668,checked671,True.intro⟩ (fun _ => none) state672 (by decide +kernel)
  have checked673 : impossible state673 := replay [state672] ⟨checked672,True.intro⟩ pick673 state673 (by decide +kernel)
  have checked674 : impossible state674 := replay [state673] ⟨checked673,True.intro⟩ pick674 state674 (by decide +kernel)
  have checked675 : impossible state675 := replay [] True.intro pick675 state675 (by decide +kernel)
  have checked676 : impossible state676 := replay [state661,state674,state675] ⟨checked661,checked674,checked675,True.intro⟩ pick676 state676 (by decide +kernel)
  have checked677 : impossible state677 := replay [] True.intro (fun _ => none) state677 (by decide +kernel)
  have checked678 : impossible state678 := replay [state677] ⟨checked677,True.intro⟩ pick678 state678 (by decide +kernel)
  have checked679 : impossible state679 := replay [state603,state632,state676,state678] ⟨checked603,checked632,checked676,checked678,True.intro⟩ pick679 state679 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state494,state506,state679] ⟨checked494,checked506,checked679,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT73127.Search

namespace OMA.SuppliersT73127.Search

/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,73,127,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n61 : 61∉P) (n103 : 103∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n61,n103⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT73127.Search
#print axioms OMA.SuppliersT73127.Search.branch_impossible
