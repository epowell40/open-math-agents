import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT73103.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,73,103,137,257,547}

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
  no127 : 127∉P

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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠61 ∧ q≠127)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n127 : p≠127 := fun eq => C.no127 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n61,n127]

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

def initial : State := ⟨3,[31,73,103],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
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

end OMA.SuppliersT73103.Search

namespace OMA.SuppliersT73103.Search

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

end OMA.SuppliersT73103.Search


namespace OMA.SuppliersT73103.Search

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

end OMA.SuppliersT73103.Search


namespace OMA.SuppliersT73103.Search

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

end OMA.SuppliersT73103.Search

namespace OMA.SuppliersT73103.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 6583 then (if q < 2627 then (if q < 1853 then (if q < 1751 then 19 else 17) else (if q < 2047 then 17 else (if q < 2231 then 23 else 23))) else (if q < 3503 then (if q < 3071 then 37 else 37) else (if q < 4607 then 31 else (if q < 5947 then 17 else 19)))) else (if q < 18103 then (if q < 14801 then (if q < 12247 then 29 else 37) else (if q < 15853 then 19 else (if q < 15871 then 83 else 59))) else (if q < 18383 then (if q < 18373 then 43 else 19) else (if q < 19741 then 31 else (if q < 19771 then 19 else 17)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 47561 then (if q < 32761 then (if q < 24487 then (if q < 23791 then 17 else 37) else (if q < 24511 then 47 else (if q < 31711 then 127 else 19))) else (if q < 39463 then (if q < 36731 then 181 else 23) else (if q < 39547 then 19 else (if q < 45113 then 71 else 197)))) else (if q < 49151 then (if q < 47611 then (if q < 47603 then 199 else 181) else (if q < 48967 then 47 else (if q < 49141 then 23 else 157))) else (if q < 73487 then (if q < 56057 then 23 else 29) else (if q < 74743 then 43 else (if q < 76627 then 41 else 19)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 112127 then (if q < 95167 then (if q < 79007 then (if q < 79003 then 89 else 199) else (if q < 79097 then 41 else (if q < 94981 then 19 else 19))) else (if q < 98303 then (if q < 98291 then 59 else 227) else (if q < 105463 then 197 else (if q < 108623 then 263 else 19)))) else (if q < 158203 then (if q < 147067 then (if q < 146903 then 31 else 41) else (if q < 147071 then 17 else (if q < 158173 then 61 else 61))) else (if q < 189781 then (if q < 167753 then 281 else 227) else (if q < 190247 then 173 else (if q < 190447 then 17 else 43)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 293807 then (if q < 217247 then (if q < 196571 then (if q < 196093 then 151 else 157) else (if q < 196607 then 17 else (if q < 204103 then 421 else 53))) else (if q < 253663 then (if q < 240313 then 53 else 167) else (if q < 284951 then 29 else (if q < 293771 then 67 else 263)))) else (if q < 379933 then (if q < 316411 then (if q < 294143 then 229 else 107) else (if q < 360473 then 23 else (if q < 360911 then 547 else 107))) else (if q < 380921 then (if q < 380671 then 17 else 151) else (if q < 380923 then 313 else (if q < 380927 then 113 else 167)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 524191 then (if q < 466177 then (if q < 392191 then (if q < 391933 then 349 else 31) else (if q < 393167 then 173 else (if q < 448463 then 19 else 277))) else (if q < 481213 then (if q < 480631 then 269 else 23) else (if q < 507391 then 19 else (if q < 507841 then 67 else 17)))) else (if q < 612187 then (if q < 587567 then (if q < 579181 then 19 else 47) else (if q < 588031 then 367 else (if q < 588281 then 19 else 241))) else (if q < 631933 then (if q < 613021 then 17 else 47) else (if q < 632063 then 41 else (if q < 632767 then 23 else 53)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 816583 then (if q < 759853 then (if q < 670723 then (if q < 632831 then 191 else 43) else (if q < 721813 then 83 else (if q < 721823 then 61 else 79))) else (if q < 761791 then (if q < 760831 then 41 else 37) else (if q < 761843 then 281 else (if q < 786287 then 19 else 37)))) else (if q < 1015801 then (if q < 897023 then (if q < 868927 then 193 else 19) else (if q < 1015543 then 23 else (if q < 1015621 then 211 else 683))) else (if q < 1175087 then (if q < 1048441 then 17 else 17) else (if q < 1175231 then 113 else (if q < 1175423 then 23 else 47)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 1342027 then (if q < 1226047 then (if q < 1196023 then (if q < 1195903 then 37 else 331) else (if q < 1224463 then 23 else (if q < 1224623 then 229 else 307))) else (if q < 1264127 then (if q < 1261543 then 677 else 19) else (if q < 1265567 then 19 else (if q < 1265647 then 61 else 19)))) else (if q < 1521151 then (if q < 1443641 then (if q < 1342031 then 19 else 17) else (if q < 1517821 then 23 else (if q < 1518211 then 83 else 359))) else (if q < 1523111 then (if q < 1522687 then 23 else 349) else (if q < 1523461 then 67 else (if q < 1566841 then 1193 else 29)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 1787623 then (if q < 1572863 then (if q < 1567711 then (if q < 1567231 then 373 else 661) else (if q < 1572541 then 29 else (if q < 1572671 then 89 else 23))) else (if q < 1687423 then (if q < 1634197 then 71 else 67) else (if q < 1735501 then 29 else (if q < 1737797 then 67 else 19)))) else (if q < 2031583 then (if q < 1891697 then (if q < 1794047 then 631 else 797) else (if q < 1922527 then 19 else (if q < 1924717 then 31 else 293))) else (if q < 2096767 then (if q < 2031607 then 1051 else 587) else (if q < 2314681 then 233 else (if q < 2350247 then 461 else 29)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 3046213 then (if q < 2531071 then (if q < 2392063 then (if q < 2353151 then 37 else 881) else (if q < 2451727 then 41 else (if q < 2528191 then 53 else 29))) else (if q < 2883787 then (if q < 2531327 then 89 else 67) else (if q < 2883791 then 349 else (if q < 3036013 then 439 else 17)))) else (if q < 3133693 then (if q < 3046271 then (if q < 3046223 then 17 else 109) else (if q < 3133567 then 157 else (if q < 3133687 then 37 else 577))) else (if q < 3137503 then (if q < 3133951 then 79 else 379) else (if q < 3145151 then 17 else (if q < 3145213 then 41 else 761)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 4058623 then (if q < 3588071 then (if q < 3375103 then (if q < 3268807 then 61 else 41) else (if q < 3475091 then 19 else (if q < 3574663 then 547 else 139))) else (if q < 3781741 then (if q < 3729421 then 17 else 67) else (if q < 3782777 then 19 else (if q < 3849721 then 443 else 29)))) else (if q < 4700503 then (if q < 4063231 then (if q < 4063207 then 1367 else 19) else (if q < 4193767 then 1567 else (if q < 4629367 then 41 else 137))) else (if q < 4700921 then (if q < 4700543 then 149 else 19) else (if q < 4783543 then 67 else (if q < 4903211 then 59 else 587)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 5774567 then (if q < 5062627 then (if q < 5061631 then (if q < 5056511 then 71 else 593) else (if q < 5062037 then 17 else (if q < 5062271 then 19 else 167))) else (if q < 5368127 then (if q < 5361557 then 1847 else 151) else (if q < 5767583 then 19 else (if q < 5773973 then 19 else 233)))) else (if q < 6077443 then (if q < 6071473 then (if q < 6071287 then 29 else 23) else (if q < 6071521 then 67 else (if q < 6072007 then 53 else 181))) else (if q < 6084223 then (if q < 6078847 then 29 else 1447) else (if q < 6084607 then 239 else (if q < 6092543 then 211 else 577)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 6536791 then (if q < 6290651 then (if q < 6270973 then (if q < 6094811 then 1871 else 1291) else (if q < 6290287 then 23 else (if q < 6290303 then 1019 else 29))) else (if q < 6290663 then (if q < 6290653 then 29 else 19) else (if q < 6291407 then 17 else (if q < 6291443 then 1873 else 23)))) else (if q < 7174877 then (if q < 6949307 then (if q < 6949301 then 271 else 31) else (if q < 6950183 then 19 else (if q < 6951421 then 79 else 113))) else (if q < 7175423 then (if q < 7175023 then 41 else 43) else (if q < 7564937 then 163 else (if q < 7566791 then 191 else 2027)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 9400981 then (if q < 9106387 then (if q < 8125471 then (if q < 8123263 then 61 else 17) else (if q < 8387551 then 1321 else (if q < 8388607 then 137 else 47))) else (if q < 9258727 then (if q < 9107291 then 41 else 17) else (if q < 9266911 then 17 else (if q < 9269101 then 449 else 241)))) else (if q < 9403391 then (if q < 9401081 then (if q < 9400991 then 53 else 19) else (if q < 9401087 then 47 else (if q < 9401851 then 53 else 359))) else (if q < 9566503 then (if q < 9412607 then 41 else 223) else (if q < 9795007 then 541 else (if q < 10110973 then 1223 else 79)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 12143071 then (if q < 11546701 then (if q < 10736251 then (if q < 10723991 then 29 else 17) else (if q < 11519107 then 97 else (if q < 11535071 then 113 else 19))) else (if q < 11548307 then (if q < 11547947 then 37 else 17) else (if q < 11549171 then 613 else (if q < 11549183 then 17 else 2953)))) else (if q < 12185023 then (if q < 12157687 then (if q < 12144163 then 19 else 499) else (if q < 12173311 then 251 else (if q < 12181501 then 1613 else 103))) else (if q < 12185087 then (if q < 12185071 then 19 else 53) else (if q < 12185983 then 73 else (if q < 12186527 then 1549 else 23)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 12582883 then (if q < 12534733 then (if q < 12187711 then (if q < 12186623 then 197 else 463) else (if q < 12189643 then 47 else (if q < 12189691 then 1867 else 61))) else (if q < 12548611 then (if q < 12534751 then 449 else 113) else (if q < 12581311 then 71 else (if q < 12581363 then 61 else 19)))) else (if q < 13497943 then (if q < 13057717 then (if q < 12582887 then 19 else 47) else (if q < 13073377 then 17 else (if q < 13078321 then 191 else 17))) else (if q < 13883431 then (if q < 13867663 then 101 else 19) else (if q < 14297341 then 29 else (if q < 14350627 then 71 else 89)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 16252927 then (if q < 15131111 then (if q < 14917633 then (if q < 14352383 then 31 else 2837) else (if q < 14917687 then 1747 else (if q < 15126967 then 17 else 2113))) else (if q < 15133583 then (if q < 15133577 then 61 else 47) else (if q < 15378577 then 233 else (if q < 16250881 then 67 else 37)))) else (if q < 18214583 then (if q < 16775167 then (if q < 16775071 then 23 else 1447) else (if q < 16777087 then 1531 else (if q < 18214571 then 71 else 461))) else (if q < 18531481 then (if q < 18230033 then 113 else 61) else (if q < 18533677 then 2683 else (if q < 18801407 then 1459 else 31)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 19590007 then (if q < 18806783 then (if q < 18802127 then (if q < 18802103 then 463 else 293) else (if q < 18802163 then 311 else (if q < 18803711 then 157 else 19))) else (if q < 18825203 then (if q < 18822151 then 541 else 1571) else (if q < 19134463 then 1373 else (if q < 19588951 then 19 else 43)))) else (if q < 20172961 then (if q < 19612847 then (if q < 19591423 then 19 else 23) else (if q < 19613821 then 367 else (if q < 19615807 then 71 else 17))) else (if q < 20225983 then (if q < 20221951 then 149 else 31) else (if q < 20226047 then 71 else (if q < 20246263 then 439 else 29)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 23070127 then (if q < 20250623 then (if q < 20249023 then (if q < 20248573 then 31 else 107) else (if q < 20249087 then 17 else (if q < 20250511 then 43 else 23))) else (if q < 21447983 then (if q < 21446231 then 79 else 17) else (if q < 21472447 then 23 else (if q < 21472511 then 223 else 2789)))) else (if q < 24286111 then (if q < 23098343 then (if q < 23070133 then 23 else 79) else (if q < 23098367 then 1163 else (if q < 24286081 then 887 else 17))) else (if q < 24288127 then (if q < 24288031 then 59 else 41) else (if q < 24315391 then 3187 else (if q < 24343651 then 4643 else 83)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 25160671 then (if q < 25068541 then (if q < 24374431 then (if q < 24372223 then 4903 else 857) else (if q < 24375391 then 101 else (if q < 24379007 then 569 else 73))) else (if q < 25071583 then (if q < 25069567 then 89 else 1307) else (if q < 25075711 then 17 else (if q < 25095691 then 83 else 23)))) else (if q < 25162751 then (if q < 25162607 then (if q < 25161151 then 2531 else 2027) else (if q < 25162723 then 31 else (if q < 25162727 then 227 else 113))) else (if q < 25165747 then (if q < 25165631 then 787 else 233) else (if q < 25165823 then 19 else (if q < 26118727 then 19 else 1699)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 30259751 then (if q < 27804767 then (if q < 26968063 then (if q < 26147167 then 257 else 31) else (if q < 27000703 then 643 else (if q < 27799567 then 157 else 3209))) else (if q < 28699511 then (if q < 28611181 then 1483 else 179) else (if q < 28701263 then 3491 else (if q < 29835391 then 23 else 17)))) else (if q < 32473087 then (if q < 30760447 then (if q < 30262223 then 31 else 41) else (if q < 30794527 then 89 else (if q < 30797791 then 433 else 97))) else (if q < 32505601 then (if q < 32501701 then 37 else 283) else (if q < 32505607 then 23 else (if q < 32505721 then 29 else 37)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 37613551 then (if q < 37062391 then (if q < 33554431 then (if q < 33550303 then 761 else 29) else (if q < 36429143 then 31 else (if q < 36464663 then 103 else 157))) else (if q < 37076407 then (if q < 37062943 then 31 else 109) else (if q < 37603927 then 97 else (if q < 37613503 then 193 else 17)))) else (if q < 39173153 then (if q < 37642771 then (if q < 37613567 then 29 else 2861) else (if q < 37650047 then 521 else (if q < 37650407 then 67 else 73))) else (if q < 39220751 then (if q < 39182641 then 101 else 431) else (if q < 39227647 then 17 else (if q < 39232603 then 19 else 857)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 46140607 then (if q < 40501247 then (if q < 40452091 then (if q < 40447157 then 1103 else 31) else (if q < 40497151 then 53 else (if q < 40500727 then 19 else 59))) else (if q < 46076431 then (if q < 42895967 then 2963 else 5303) else (if q < 46140271 then 3307 else (if q < 46140287 then 311 else 67)))) else (if q < 46196663 then (if q < 46196221 then (if q < 46192063 then 19 else 139) else (if q < 46196537 then 71 else (if q < 46196543 then 137 else 19))) else (if q < 48564013 then (if q < 46196701 then 43 else 17) else (if q < 48572101 then 271 else (if q < 48572191 then 5857 else 827)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 48754687 then (if q < 48693247 then (if q < 48576193 then (if q < 48576013 then 61 else 2789) else (if q < 48613423 then 4357 else (if q < 48692983 then 2767 else 5923))) else (if q < 48740303 then (if q < 48740297 then 251 else 449) else (if q < 48746471 then 3061 else (if q < 48750847 then 1619 else 2677)))) else (if q < 50167807 then (if q < 50139007 then (if q < 48758587 then 23 else 461) else (if q < 50143231 then 53 else (if q < 50158621 then 233 else 41))) else (if q < 50200063 then (if q < 50194447 then 23 else 19) else (if q < 50321407 then 53 else (if q < 50322431 then 2213 else 17)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 50331647 then (if q < 50331251 then (if q < 50325311 then (if q < 50323453 then 4099 else 197) else (if q < 50325427 then 23 else (if q < 50325503 then 61 else 1201))) else (if q < 50331503 then (if q < 50331263 then 2707 else 97) else (if q < 50331551 then 53 else (if q < 50331583 then 19 else 1289)))) else (if q < 55594171 then (if q < 52293511 then (if q < 52237447 then 6563 else 17) else (if q < 52313983 then 677 else (if q < 53929543 then 23 else 19))) else (if q < 55601033 then (if q < 55594463 then 19 else 137) else (if q < 57194623 then 17 else (if q < 57402511 then 137 else 1741)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 61595647 then (if q < 60520111 then (if q < 57403391 then (if q < 57403327 then 17 else 1019) else (if q < 57409097 then 37 else (if q < 57409151 then 283 else 67))) else (if q < 60534311 then (if q < 60524447 then 19 else 71) else (if q < 61514311 then 4639 else (if q < 61595353 then 139 else 3583)))) else (if q < 65011207 then (if q < 64987393 then (if q < 64987063 then 233 else 53) else (if q < 64999807 then 149 else (if q < 65003527 then 4027 else 313))) else (if q < 65011711 then (if q < 65011327 then 89 else 83) else (if q < 67096573 then 19 else (if q < 67100287 then 397 else 29)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 75208703 then (if q < 74071303 then (if q < 72858287 then (if q < 72851101 then 17 else 547) else (if q < 72858427 then 191 else (if q < 72858431 then 719 else 173))) else (if q < 74153983 then (if q < 74125951 then 1699 else 499) else (if q < 75208183 then 17 else (if q < 75208403 then 23 else 19)))) else (if q < 76545463 then (if q < 75214891 then (if q < 75214813 then 421 else 463) else (if q < 75288607 then 61 else (if q < 76536703 then 3271 else 17))) else (if q < 78356171 then (if q < 76545901 then 4987 else 97) else (if q < 78360031 then 19 else (if q < 78412483 then 103 else 17)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 80986111 then (if q < 80699263 then (if q < 78450773 then (if q < 78441487 then 37 else 41) else (if q < 78454303 then 397 else (if q < 78455287 then 17 else 1103))) else (if q < 80891023 then (if q < 80790727 then 367 else 1733) else (if q < 80904133 then 23 else (if q < 80904191 then 23 else 2633)))) else (if q < 92280511 then (if q < 81002111 then (if q < 80996351 then 41 else 173) else (if q < 85890047 then 19 else (if q < 92047597 then 67 else 61))) else (if q < 92281207 then (if q < 92280571 then 19 else 139) else (if q < 92374783 then 1913 else (if q < 92383583 then 1117 else 401)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 97434187 then (if q < 97144351 then (if q < 92393087 then (if q < 92393033 then 53 else 37) else (if q < 97140607 then 109 else (if q < 97143583 then 907 else 541))) else (if q < 97152127 then (if q < 97144513 then 37 else 61) else (if q < 97152247 then 17 else (if q < 97347583 then 41 else 19)))) else (if q < 97492937 then (if q < 97480703 then (if q < 97477123 then 23 else 53) else (if q < 97492217 then 17 else (if q < 97492223 then 1823 else 43))) else (if q < 97492991 then (if q < 97492943 then 1409 else 17) else (if q < 97497601 then 4339 else (if q < 97497727 then 17 else 43)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 100277887 then (if q < 97516981 then (if q < 97501567 then (if q < 97499711 then 9403 else 29) else (if q < 97501633 then 29 else (if q < 97516823 then 823 else 127))) else (if q < 97517171 then (if q < 97516987 then 17 else 19) else (if q < 97517443 then 23 else (if q < 100274221 then 19 else 2971)))) else (if q < 100650463 then (if q < 100302847 then (if q < 100290601 then 1777 else 379) else (if q < 100401151 then 887 else (if q < 100642687 then 131 else 23))) else (if q < 100650911 then (if q < 100650863 then 4451 else 17) else (if q < 100651007 then 5821 else (if q < 100662503 then 6761 else 41)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 111202943 then (if q < 107990143 then (if q < 104474911 then (if q < 100663103 then 19 else 17) else (if q < 104509567 then 17 else (if q < 104601031 then 359 else 61))) else (if q < 111188927 then (if q < 111069583 then 31 else 109) else (if q < 111198271 then 43 else (if q < 111202067 then 31 else 487)))) else (if q < 114800383 then (if q < 111222751 then (if q < 111219071 then 157 else 59) else (if q < 114389101 then 19 else (if q < 114444727 then 19 else 6719))) else (if q < 114819071 then (if q < 114804617 then 23 else 79) else (if q < 119341381 then 17 else (if q < 119341567 then 821 else 661)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 129990583 then (if q < 123190471 then (if q < 123041791 then (if q < 121068671 then 17 else 31) else (if q < 123176257 then 43 else (if q < 123181951 then 9689 else 23))) else (if q < 129966853 then (if q < 123190783 then 19 else 23) else (if q < 129972223 then 17 else (if q < 129989623 then 373 else 2239)))) else (if q < 130022911 then (if q < 130007551 then (if q < 129999607 then 37 else 113) else (if q < 130022407 then 17 else (if q < 130022887 then 139 else 23))) else (if q < 134200831 then (if q < 134193151 then 577 else 1381) else (if q < 134216671 then 41 else (if q < 134216701 then 229 else 31)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 148251853 then (if q < 145716863 then (if q < 145680943 then (if q < 138061541 then 19 else 37) else (if q < 145697477 then 571 else (if q < 145716847 then 41 else 2333))) else (if q < 148236037 then (if q < 148139773 then 9661 else 43) else (if q < 148249567 then 1361 else (if q < 148251757 then 2999 else 1289)))) else (if q < 150583343 then (if q < 150416807 then (if q < 148251871 then 541 else 149) else (if q < 150417403 then 1607 else (if q < 150429683 then 29 else 23))) else (if q < 150601721 then (if q < 150601631 then 11311 else 23) else (if q < 150601727 then 71 else (if q < 153072823 then 29 else 31)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 161992703 then (if q < 161808287 then (if q < 156883007 then (if q < 156712363 then 23 else 23) else (if q < 156910591 then 191 else (if q < 161808271 then 727 else 641))) else (if q < 161975327 then (if q < 161952451 then 127 else 593) else (if q < 161978623 then 1777 else (if q < 161984597 then 457 else 541)))) else (if q < 171780067 then (if q < 162004991 then (if q < 162004223 then 23 else 2341) else (if q < 171593537 then 29 else (if q < 171780031 then 3037 else 23))) else (if q < 178976143 then (if q < 171780071 then 1999 else 8117) else (if q < 184561151 then 19 else (if q < 184562101 then 47 else 131)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 184786067 then (if q < 184772921 then (if q < 184562683 then (if q < 184562431 then 43 else 337) else (if q < 184562687 then 8123 else (if q < 184756867 then 521 else 17))) else (if q < 184785701 then (if q < 184772927 then 3541 else 31) else (if q < 184785707 then 2467 else (if q < 184786061 then 827 else 11071)))) else (if q < 194288407 then (if q < 184786807 then (if q < 184786751 then 67 else 47) else (if q < 184786813 then 23 else (if q < 194287783 then 787 else 137))) else (if q < 194288893 then (if q < 194288767 then 53 else 17) else (if q < 194304127 then 29 else (if q < 194304511 then 19 else 1087)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 195034361 then (if q < 194985983 then (if q < 194961191 then (if q < 194782243 then 2003 else 17) else (if q < 194962181 then 41 else (if q < 194985887 then 163 else 53))) else (if q < 195018751 then (if q < 194999411 then 79 else 293) else (if q < 195033611 then 5323 else (if q < 195033967 then 137 else 2999)))) else (if q < 200556541 then (if q < 195035131 then (if q < 195034757 then 31 else 73) else (if q < 200532061 then 223 else (if q < 200536201 then 19 else 677))) else (if q < 200634487 then (if q < 200572927 then 331 else 11813) else (if q < 200671231 then 2027 else (if q < 200765533 then 67 else 19)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 208923487 then (if q < 201300863 then (if q < 201289721 then (if q < 201285631 then 23 else 47) else (if q < 201289727 then 23 else (if q < 201293821 then 31 else 17))) else (if q < 201301823 then (if q < 201300991 then 3089 else 19) else (if q < 201326207 then 1319 else (if q < 201326591 then 29 else 1223)))) else (if q < 209255623 then (if q < 209003281 then (if q < 208948177 then 19 else 41) else (if q < 209203711 then 41 else (if q < 209253151 then 1949 else 89))) else (if q < 215980081 then (if q < 215744383 then 3359 else 101) else (if q < 222377783 then 29 else (if q < 222405881 then 73 else 9661)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 229613567 then (if q < 229039981 then (if q < 228757471 then (if q < 228750463 then 11093 else 29) else (if q < 228791383 then 23 else (if q < 229037791 then 2081 else 653))) else (if q < 229608943 then (if q < 229591423 then 41 else 151) else (if q < 229610111 then 59 else (if q < 229613311 then 397 else 31)))) else (if q < 238622983 then (if q < 229629943 then (if q < 229629823 then 2711 else 211) else (if q < 229636391 then 97 else (if q < 229638137 then 17 else 4643))) else (if q < 238683007 then (if q < 238682551 then 661 else 43) else (if q < 242080507 then 113 else (if q < 242080511 then 137 else 211)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 259999231 then (if q < 246337537 then (if q < 246057247 then (if q < 242136931 then 5821 else 19) else (if q < 246081937 then 10093 else (if q < 246083437 then 31 else 181))) else (if q < 246382207 then (if q < 246356191 then 593 else 3457) else (if q < 259704373 then 17 else (if q < 259948543 then 41 else 67)))) else (if q < 260046343 then (if q < 260044831 then (if q < 260044801 then 71 else 17) else (if q < 260045311 then 23 else (if q < 260046103 then 17 else 19))) else (if q < 276123083 then (if q < 268401151 then 127 else 17) else (if q < 291395683 then 139 else (if q < 291433151 then 29 else 29)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 300859003 then (if q < 296611261 then (if q < 291715013 then (if q < 291433711 then 7069 else 181) else (if q < 291717311 then 5693 else (if q < 296279551 then 61 else 769))) else (if q < 300785851 then (if q < 296614183 then 19 else 397) else (if q < 300798181 then 10499 else (if q < 300834613 then 41 else 13789)))) else (if q < 301203443 then (if q < 301203257 then (if q < 300859387 then 43 else 17) else (if q < 301203263 then 19 else (if q < 301203437 then 17 else 59))) else (if q < 306182143 then (if q < 306146377 then 17047 else 14447) else (if q < 306183607 then 839 else (if q < 306184183 then 43 else 19)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 323950621 then (if q < 322849663 then (if q < 313860863 then (if q < 313424687 then 31 else 16097) else (if q < 322767391 then 41 else (if q < 322825303 then 37 else 29))) else (if q < 323162911 then (if q < 322849783 then 29 else 191) else (if q < 323616571 then 17 else (if q < 323616767 then 5639 else 67)))) else (if q < 323984383 then (if q < 323957041 then (if q < 323950651 then 211 else 31) else (if q < 323968783 then 47 else (if q < 323977183 then 2539 else 29))) else (if q < 324005881 then (if q < 323985407 then 3727 else 107) else (if q < 324005887 then 3847 else (if q < 324007511 then 16787 else 67)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 388576753 then (if q < 369545837 then (if q < 369124207 then (if q < 343560137 then 1511 else 349) else (if q < 369124831 then 89 else (if q < 369498697 then 3931 else 71))) else (if q < 369571843 then (if q < 369571403 then 5279 else 769) else (if q < 369572303 then 23 else (if q < 369573493 then 23 else 1009)))) else (if q < 388608511 then (if q < 388577407 then (if q < 388577311 then 199 else 4027) else (if q < 388608127 then 3691 else (if q < 388608223 then 41 else 569))) else (if q < 389496703 then (if q < 388608991 then 6599 else 181) else (if q < 389736751 then 101 else (if q < 389808127 then 167 else 13183)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 390070271 then (if q < 389998823 then (if q < 389968871 then (if q < 389924363 then 139 else 11827) else (if q < 389971951 then 31 else (if q < 389990911 then 41 else 113))) else (if q < 390068681 then (if q < 390067927 then 83 else 127) else (if q < 390068687 then 6037 else (if q < 390069527 then 1117 else 71)))) else (if q < 401111551 then (if q < 401047741 then (if q < 401039641 then 23 else 3463) else (if q < 401096671 then 1607 else (if q < 401096701 then 1009 else 23))) else (if q < 401137927 then (if q < 401113087 then 2269 else 47) else (if q < 401145343 then 43 else (if q < 401162413 then 97 else 17)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 402652387 then (if q < 402578431 then (if q < 401604607 then (if q < 401604583 then 7019 else 17) else (if q < 402513931 then 127 else (if q < 402522121 then 157 else 53))) else (if q < 402603583 then (if q < 402602491 then 31 else 1321) else (if q < 402604031 then 71 else (if q < 402652031 then 103 else 967)))) else (if q < 418375681 then (if q < 402653183 then (if q < 402652391 then 43 else 2551) else (if q < 417998407 then 47 else (if q < 418348093 then 8069 else 337))) else (if q < 418404127 then (if q < 418375687 then 23 else 19) else (if q < 418481143 then 6427 else (if q < 418510423 then 389 else 59)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 444755561 then (if q < 432013303 then (if q < 431980543 then (if q < 431958103 then 9697 else 19) else (if q < 432011263 then 71 else (if q < 432012487 then 47 else 53))) else (if q < 443221543 then (if q < 443217601 then 31 else 191) else (if q < 443653411 then 389 else (if q < 444708113 then 1117 else 31)))) else (if q < 459192191 then (if q < 444833383 then (if q < 444755567 then 10883 else 137) else (if q < 444876163 then 137 else (if q < 457631743 then 3449 else 199))) else (if q < 459272783 then (if q < 459220093 then 751 else 23) else (if q < 459273211 then 107 else (if q < 459274973 then 107 else 19)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 520091581 then (if q < 519998431 then (if q < 484161023 then (if q < 477365527 then 467 else 37) else (if q < 484225711 then 739 else (if q < 492712447 then 239 else 43))) else (if q < 520030207 then (if q < 520029703 then 17 else 479) else (if q < 520089631 then 23 else (if q < 520089727 then 587 else 173)))) else (if q < 592944151 then (if q < 536803327 then (if q < 520091647 then 347 else 37) else (if q < 536870911 then 5197 else (if q < 583434623 then 233 else 211))) else (if q < 593082367 then (if q < 592998271 then 47 else 14723) else (if q < 593168383 then 683 else (if q < 593222527 then 1951 else 14533)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 612293047 then (if q < 601718783 then (if q < 601667327 then (if q < 601667323 then 17 else 37) else (if q < 601669631 then 23 else (if q < 601718527 then 43 else 3967))) else (if q < 601816063 then (if q < 601719133 then 3203 else 6011) else (if q < 601817087 then 37 else (if q < 602406911 then 71 else 31)))) else (if q < 645538903 then (if q < 625416823 then (if q < 625359841 then 53 else 17) else (if q < 626849471 then 10459 else (if q < 627721727 then 29 else 23))) else (if q < 645699583 then (if q < 645545143 then 67 else 251) else (if q < 647228597 then 47 else (if q < 647233087 then 19 else 23)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 686335487 then (if q < 647901311 then (if q < 647809807 then (if q < 647233471 then 103 else 1109) else (if q < 647880703 then 19 else (if q < 647888893 then 7193 else 1301))) else (if q < 648011647 then (if q < 647938391 then 19 else 17) else (if q < 648011743 then 14891 else (if q < 665480117 then 347 else 373)))) else (if q < 738919183 then (if q < 687120271 then (if q < 687120127 then 71 else 17) else (if q < 687120383 then 41 else (if q < 738250313 then 277 else 17))) else (if q < 739091711 then (if q < 739012613 then 23 else 67) else (if q < 739144271 then 17 else (if q < 777024223 then 59 else 97)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 779091967 then (if q < 777216511 then (if q < 777153631 then (if q < 777124861 then 37 else 29) else (if q < 777207853 then 13877 else (if q < 777216247 then 17 else 313))) else (if q < 777220033 then (if q < 777218047 then 8543 else 19) else (if q < 778092031 then 67 else (if q < 779087863 then 109 else 41)))) else (if q < 779937791 then (if q < 779844607 then (if q < 779616247 then 20201 else 359) else (if q < 779845631 then 19 else (if q < 779932171 then 7417 else 17))) else (if q < 779997661 then (if q < 779943503 then 1301 else 43) else (if q < 780013567 then 53 else (if q < 780075007 then 17 else 73)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 803106571 then (if q < 802193773 then (if q < 780140527 then (if q < 780137471 then 191 else 59) else (if q < 802128247 then 11243 else (if q < 802144807 then 6599 else 89))) else (if q < 802226167 then (if q < 802225663 then 17 else 71) else (if q < 802416661 then 191 else (if q < 802537951 then 53 else 31)))) else (if q < 803207683 then (if q < 803111167 then (if q < 803108101 then 17 else 17) else (if q < 803201023 then 151 else (if q < 803203087 then 17 else 31))) else (if q < 805175263 then (if q < 805158911 then 83 else 109) else (if q < 805204991 then 5059 else (if q < 805206847 then 53 else 1201)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 836962303 then (if q < 805306367 then (if q < 805304063 then (if q < 805300031 then 7681 else 3037) else (if q < 805304783 then 47 else (if q < 805305343 then 113 else 211))) else (if q < 836013127 then (if q < 835693951 then 15683 else 37) else (if q < 836709373 then 863 else (if q < 836751367 then 6491 else 101)))) else (if q < 864026623 then (if q < 863855623 then (if q < 862971463 then 3671 else 3257) else (if q < 863920327 then 181 else (if q < 864024151 then 149 else 271))) else (if q < 889623113 then (if q < 889616543 then 6091 else 719) else (if q < 889623551 then 71 else (if q < 914941303 then 229 else 16763)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 918402487 then (if q < 916154383 then (if q < 915035581 then (if q < 915029887 then 73 else 47) else (if q < 915038647 then 41 else (if q < 916062463 then 23 else 26261))) else (if q < 918286097 then (if q < 916160383 then 337 else 103) else (if q < 918384377 then 71 else (if q < 918402481 then 461 else 89)))) else (if q < 918440447 then (if q < 918436943 then (if q < 918435191 then 19 else 29) else (if q < 918439133 then 23 else (if q < 918440191 then 5779 else 137))) else (if q < 918546427 then (if q < 918453247 then 263 else 1373) else (if q < 918551401 then 47 else (if q < 918551407 then 359 else 79)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 985530367 then (if q < 968548963 then (if q < 954732397 then (if q < 954730207 then 281 else 23) else (if q < 968183053 then 43 else (if q < 968322031 then 251 else 43))) else (if q < 985350151 then (if q < 984326143 then 37 else 8089) else (if q < 985523743 then 6529 else (if q < 985528813 then 463 else 6361)))) else (if q < 1040056447 then (if q < 1039793023 then (if q < 1039007743 then 109 else 3343) else (if q < 1039798303 then 79 else (if q < 1039996927 then 89 else 29))) else (if q < 1040183167 then (if q < 1040179207 then 17 else 107) else (if q < 1040187391 then 2063 else (if q < 1073545183 then 79 else 1483)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 1186164703 then (if q < 1166869247 then (if q < 1073733613 then (if q < 1073610751 then 43 else 19) else (if q < 1073733631 then 29 else (if q < 1165579823 then 8941 else 17))) else (if q < 1186037791 then (if q < 1186014847 then 167 else 2477) else (if q < 1186156801 then 41 else (if q < 1186164151 then 53 else 431)))) else (if q < 1203339251 then (if q < 1186463743 then (if q < 1186445047 then 61 else 1237) else (if q < 1203045301 then 3803 else (if q < 1203143407 then 863 else 53))) else (if q < 1203437023 then (if q < 1203436027 then 719 else 31) else (if q < 1203437471 then 211 else (if q < 1204813823 then 463 else 41)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 1255264963 then (if q < 1250832823 then (if q < 1224587263 then (if q < 1224585511 then 17 else 19) else (if q < 1224727423 then 29 else (if q < 1224733261 then 359 else 17))) else (if q < 1253698751 then (if q < 1253698741 then 163 else 197) else (if q < 1253760511 then 587 else (if q < 1254968383 then 61 else 83)))) else (if q < 1291096063 then (if q < 1255284607 then (if q < 1255268863 then 19 else 269) else (if q < 1291082887 then 17 else (if q < 1291082893 then 449 else 34171))) else (if q < 1294466143 then (if q < 1294304117 then 47 else 127) else (if q < 1294466287 then 19 else (if q < 1294467071 then 31 else 23)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 1476496831 then (if q < 1296039907 then (if q < 1295730703 then (if q < 1295704337 then 191 else 43) else (if q < 1295941631 then 2683 else (if q < 1296023527 then 97 else 23))) else (if q < 1374239891 then (if q < 1372748303 then 8273 else 12007) else (if q < 1374240551 then 3067 else (if q < 1374240767 then 53 else 503)))) else (if q < 1478279161 then (if q < 1476501503 then (if q < 1476499327 then 15263 else 61) else (if q < 1477996543 then 5881 else (if q < 1478178733 then 79 else 101))) else (if q < 1478288491 then (if q < 1478279167 then 23 else 37) else (if q < 1478288543 then 37 else (if q < 1553921503 then 29 else 61)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 1559875487 then (if q < 1554313213 then (if q < 1554288733 then (if q < 1554249727 then 199 else 1559) else (if q < 1554297343 then 17 else (if q < 1554309247 then 4327 else 167))) else (if q < 1554434047 then (if q < 1554432511 then 17 else 443) else (if q < 1559232511 then 23 else (if q < 1559570503 then 19 else 421)))) else (if q < 1559961631 then (if q < 1559887103 then (if q < 1559875543 then 149 else 3221) else (if q < 1559887807 then 809 else (if q < 1559887871 then 23 else 73))) else (if q < 1560025087 then (if q < 1559995391 then 47 else 9209) else (if q < 1560268811 then 79 else (if q < 1560274927 then 6151 else 19)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 1606418431 then (if q < 1604448253 then (if q < 1604386687 then (if q < 1604190967 then 137 else 2719) else (if q < 1604386807 then 1693 else (if q < 1604386813 then 29 else 103))) else (if q < 1604643541 then (if q < 1604571181 then 17 else 619) else (if q < 1606216207 then 709 else (if q < 1606406167 then 1319 else 19)))) else (if q < 1610414587 then (if q < 1610350591 then (if q < 1610317823 then 29 else 1663) else (if q < 1610407933 then 839 else (if q < 1610413823 then 31 else 31))) else (if q < 1610600423 then (if q < 1610414591 then 137 else 3929) else (if q < 1610600443 then 71 else (if q < 1610600447 then 31 else 1823)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 1774613647 then (if q < 1725738823 then (if q < 1610609551 then (if q < 1610608127 then 43 else 349) else (if q < 1673416897 then 197 else (if q < 1673418751 then 127 else 23))) else (if q < 1727839831 then (if q < 1727605783 then 43 else 457) else (if q < 1728040063 then 9007 else (if q < 1728049951 then 19 else 131)))) else (if q < 1830003583 then (if q < 1779247031 then (if q < 1777113343 then 37 else 17) else (if q < 1779505141 then 73 else (if q < 1779505151 then 17 else 419))) else (if q < 1830227821 then (if q < 1830078463 then 131 else 71) else (if q < 1830526903 then 373 else (if q < 1831112743 then 73 else 31)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 1837101647 then (if q < 1836878851 then (if q < 1836768767 then (if q < 1836731263 then 29 else 23) else (if q < 1836804967 then 283 else (if q < 1836873887 then 17 else 19))) else (if q < 1836908543 then (if q < 1836908537 then 127 else 59) else (if q < 1837092863 then 19 else (if q < 1837099603 then 41 else 9011)))) else (if q < 1936610737 then (if q < 1837105103 then (if q < 1837102807 then 911 else 17) else (if q < 1909456903 then 179 else (if q < 1909462111 then 149 else 53))) else (if q < 1968667501 then (if q < 1968428353 then 43 else 71) else (if q < 1968668671 then 19 else (if q < 1970849533 then 31 else 20873)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 2080366207 then (if q < 2079834103 then (if q < 2079469663 then (if q < 1971052543 then 277 else 83) else (if q < 2079586303 then 6131 else (if q < 2079588673 then 281 else 25463))) else (if q < 2080120831 then (if q < 2079993793 then 4021 else 479) else (if q < 2080358353 then 863 else (if q < 2080358911 then 607 else 67)))) else (if q < 2147479423 then (if q < 2147090431 then (if q < 2080366591 then 19753 else 29) else (if q < 2147213311 then 7247 else (if q < 2147466751 then 71 else 31))) else (if q < 2331465211 then (if q < 2331159647 then 17 else 19) else (if q < 2371776607 then 1993 else (if q < 2372310637 then 17 else 139)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 2409324311 then (if q < 2406875101 then (if q < 2406237851 then (if q < 2372329471 then 17 else 367) else (if q < 2406874111 then 17 else (if q < 2406874933 then 29 else 139))) else (if q < 2407268351 then (if q < 2406962251 then 211 else 193) else (if q < 2409210883 then 89 else (if q < 2409234943 then 919 else 29)))) else (if q < 2409627547 then (if q < 2409620753 then (if q < 2409609263 then 1031 else 109) else (if q < 2409624583 then 199 else (if q < 2409626111 then 43 else 227))) else (if q < 2449025023 then (if q < 2409627551 then 281 else 31) else (if q < 2449172191 then 347 else (if q < 2449211383 then 37 else 41)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 2591521783 then (if q < 2510569471 then (if q < 2449468717 then (if q < 2449466527 then 6199 else 29) else (if q < 2507397491 then 107 else (if q < 2507397847 then 19 else 17))) else (if q < 2582165503 then (if q < 2510886863 then 2347 else 41) else (if q < 2582376241 then 59 else (if q < 2588933887 then 19 else 223)))) else (if q < 2592065533 then (if q < 2591604991 then (if q < 2591535811 then 4993 else 17) else (if q < 2591883263 then 31 else (if q < 2592046591 then 37 else 83))) else (if q < 2592079823 then (if q < 2592076567 then 27917 else 5923) else (if q < 2744823911 then 79 else (if q < 2745496603 then 2887 else 193)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 3115975567 then (if q < 2956577087 then (if q < 2956261381 then (if q < 2952998527 then 5527 else 31) else (if q < 2956274623 then 83 else (if q < 2956577081 then 12799 else 761))) else (if q < 3108864991 then (if q < 3108499447 then 113 else 331) else (if q < 3108868141 then 107 else (if q < 3108872191 then 19 else 41)))) else (if q < 3119379071 then (if q < 3118441231 then (if q < 3115984483 then 10463 else 173) else (if q < 3118464991 then 139 else (if q < 3119141023 then 101 else 19))) else (if q < 3119394911 then (if q < 3119382527 then 23 else 47) else (if q < 3119728687 then 67 else (if q < 3119751941 then 1283 else 32569)))))

private def factor63 (q : ℕ) : ℕ :=
  (if q < 3208512991 then (if q < 3120300031 then (if q < 3119990591 then (if q < 3119923327 then 37 else 29) else (if q < 3119990647 then 53 else (if q < 3119990767 then 827 else 5807))) else (if q < 3120556223 then (if q < 3120543487 then 43 else 53) else (if q < 3120562111 then 29 else (if q < 3120562163 then 41 else 1019)))) else (if q < 3209685013 then (if q < 3208896511 then (if q < 3208762861 then 29 else 67) else (if q < 3208904701 then 44699 else (if q < 3209280961 then 89 else 17))) else (if q < 3212215813 then (if q < 3210151807 then 3463 else 79) else (if q < 3212432407 then 281 else (if q < 3220308031 then 5167 else 953)))))

private def factor64 (q : ℕ) : ℕ :=
  (if q < 3343196671 then (if q < 3221200027 then (if q < 3220819933 then (if q < 3220701151 then 2141 else 79) else (if q < 3220819967 then 73 else (if q < 3220827391 then 79 else 971))) else (if q < 3221200847 then (if q < 3221200841 then 29 else 691) else (if q < 3221218303 then 73 else (if q < 3221225471 then 227 else 431)))) else (if q < 3455473663 then (if q < 3346821637 then (if q < 3344290321 then 23 else 23) else (if q < 3346834207 then 17 else (if q < 3451905607 then 1997 else 17))) else (if q < 3455681311 then (if q < 3455671423 then 269 else 137) else (if q < 3456079303 then 67 else (if q < 3456096607 then 887 else 71)))))

private def factor65 (q : ℕ) : ℕ :=
  (if q < 3664639711 then (if q < 3558494207 then (if q < 3558494063 then (if q < 3557664911 then 31 else 499) else (if q < 3558494111 then 3457 else (if q < 3558494143 then 17 else 44819))) else (if q < 3660147583 then (if q < 3660142327 then 269 else 43) else (if q < 3660154591 then 17 else (if q < 3660662143 then 67 else 2293)))) else (if q < 3673760767 then (if q < 3673743103 then (if q < 3673612141 then 991 else 23) else (if q < 3673756243 then 23 else (if q < 3673758287 then 137 else 89))) else (if q < 3673816063 then (if q < 3673812991 then 23 else 37) else (if q < 3673817087 then 173 else (if q < 3674182271 then 47 else 823)))))

private def factor66 (q : ℕ) : ℕ :=
  (if q < 3818929591 then (if q < 3674210207 then (if q < 3674202121 then (if q < 3674199791 then 53 else 23) else (if q < 3674202127 then 19 else (if q < 3674205631 then 293 else 17))) else (if q < 3813302551 then (if q < 3674210303 then 43 else 29) else (if q < 3813333703 then 653 else (if q < 3818870023 then 16903 else 6983)))) else (if q < 3942115327 then (if q < 3937335007 then (if q < 3872306653 then 23 else 2707) else (if q < 3941796097 then 15287 else (if q < 3941822263 then 23 else 109))) else (if q < 4155269983 then (if q < 3942121471 then 167 else 541) else (if q < 4159698943 then 2617 else (if q < 4160225281 then 79 else 383)))))

private def factor67 (q : ℕ) : ℕ :=
  (if q < 4294959103 then (if q < 4160737663 then (if q < 4160717761 then (if q < 4160717311 then 43 else 7823) else (if q < 4160724991 then 41 else (if q < 4160732671 then 67 else 151))) else (if q < 4294418431 then (if q < 4160741503 then 43 else 71) else (if q < 4294436863 then 37 else (if q < 4294443007 then 21407 else 33601)))) else (if q < 4744059391 then (if q < 4662330943 then (if q < 4294967293 then 59 else 9241) else (if q < 4667476991 then 23 else (if q < 4739965501 then 42227 else 107))) else (if q < 4744627207 then (if q < 4744079761 then 51769 else 31) else (if q < 4744656313 then 101 else (if q < 4744656607 then 109 else 317)))))

private def factor68 (q : ℕ) : ℕ :=
  (if q < 4814534623 then (if q < 4745845777 then (if q < 4745780191 then (if q < 4745272327 then 193 else 47) else (if q < 4745818183 then 13159 else (if q < 4745836141 then 23 else 41))) else (if q < 4812573631 then (if q < 4812181207 then 2543 else 29) else (if q < 4813357007 then 19 else (if q < 4813749887 then 89 else 109)))) else (if q < 4819218527 then (if q < 4814536703 then (if q < 4814534653 then 17 else 4229) else (if q < 4818648623 then 29 else (if q < 4819218511 then 17 else 257))) else (if q < 4819252127 then (if q < 4819241507 then 22469 else 443) else (if q < 4819252223 then 151 else (if q < 4819255003 then 1381 else 29)))))

private def factor69 (q : ℕ) : ℕ :=
  (if q < 5165596543 then (if q < 5021773727 then (if q < 4898422783 then (if q < 4898321023 then 67559 else 67) else (if q < 4898914303 then 1129 else (if q < 4898933047 then 71 else 23))) else (if q < 5164310407 then (if q < 5163886561 then 1201 else 17) else (if q < 5164331581 then 53 else (if q < 5165572183 then 1031 else 37)))) else (if q < 5183312671 then (if q < 5182817351 then (if q < 5177865151 then 27791 else 17) else (if q < 5183043583 then 269 else (if q < 5183144971 then 23 else 311))) else (if q < 5184094141 then (if q < 5183766527 then 811 else 46337) else (if q < 5184094207 then 53 else (if q < 5184159647 then 457 else 113)))))

private def factor70 (q : ℕ) : ℕ :=
  (if q < 6217238527 then (if q < 5911278727 then (if q < 5906002511 then (if q < 5906001781 then 47 else 19) else (if q < 5906005997 then 29 else (if q < 5906006003 then 49409 else 311))) else (if q < 5913153977 then (if q < 5913149503 then 19 else 29) else (if q < 5913154157 then 83 else (if q < 6216998911 then 23 else 19)))) else (if q < 6239503877 then (if q < 6217724041 then (if q < 6217252801 then 2551 else 17) else (if q < 6238758143 then 17 else (if q < 6238766021 then 71 else 3767))) else (if q < 6239551231 then (if q < 6239548031 then 59 else 23) else (if q < 6239846527 then 29 else (if q < 6239854591 then 1187 else 467)))))

private def factor71 (q : ℕ) : ℕ :=
  (if q < 6418284727 then (if q < 6417009601 then (if q < 6241124327 then (if q < 6240108541 then 113 else 23) else (if q < 6416634271 then 83 else (if q < 6417001501 then 131 else 37))) else (if q < 6417550207 then (if q < 6417547231 then 17 else 2879) else (if q < 6417743743 then 347 else (if q < 6417784831 then 163 else 19)))) else (if q < 6418598503 then (if q < 6418325503 then (if q < 6418321453 then 29 else 271) else (if q < 6418574167 then 17 else (if q < 6418592533 then 19 else 29))) else (if q < 6419382271 then (if q < 6418598623 then 41 else 29) else (if q < 6424889311 then 23 else (if q < 6425655343 then 19 else 193)))))

private def factor72 (q : ℕ) : ℕ :=
  (if q < 6442401683 then (if q < 6441658351 then (if q < 6440353951 then (if q < 6440222911 then 5179 else 79) else (if q < 6441132031 then 257 else (if q < 6441402367 then 19 else 29))) else (if q < 6441664511 then (if q < 6441658367 then 3109 else 47) else (if q < 6442400023 then 30431 else (if q < 6442400057 then 193 else 13789)))) else (if q < 6694466047 then (if q < 6442438271 then (if q < 6442438207 then 23 else 23) else (if q < 6442450943 then 59 else (if q < 6686394367 then 101 else 19))) else (if q < 6902975047 then (if q < 6696205303 then 1069 else 23) else (if q < 6903804631 then 5779 else (if q < 6903824383 then 6581 else 113)))))

private def factor73 (q : ℕ) : ℕ :=
  (if q < 7329282943 then (if q < 7116988127 then (if q < 6912199807 then (if q < 6912158401 then 25097 else 17) else (if q < 6912212863 then 37 else (if q < 7116984473 then 19 else 1627))) else (if q < 7320902527 then (if q < 7320862903 then 239 else 751) else (if q < 7320911287 then 277 else (if q < 7328424967 then 1033 else 79)))) else (if q < 7348371391 then (if q < 7346288783 then (if q < 7329283657 then 113 else 1567) else (if q < 7347515407 then 829 else (if q < 7348158463 then 827 else 113))) else (if q < 7348404247 then (if q < 7348399571 then 19 else 5407) else (if q < 7637280877 then 467 else (if q < 7637848447 then 29 else 4073)))))

private def factor74 (q : ℕ) : ℕ :=
  (if q < 7884234751 then (if q < 7883644927 then (if q < 7874670007 then (if q < 7746571787 then 1237 else 23) else (if q < 7874674663 then 193 else (if q < 7883644543 then 211 else 571))) else (if q < 7884205561 then (if q < 7884205543 then 6343 else 2383) else (if q < 7884209023 then 2243 else (if q < 7884230527 then 337 else 31)))) else (if q < 8321368063 then (if q < 8319378181 then (if q < 8318289943 then 317 else 181) else (if q < 8319401983 then 101 else (if q < 8320434181 then 353 else 17989))) else (if q < 8321434111 then (if q < 8321433661 then 17 else 71) else (if q < 8321464831 then 79 else (if q < 8321466367 then 50047 else 3089)))))

private def factor75 (q : ℕ) : ℕ :=
  (if q < 9489242551 then (if q < 8589867007 then (if q < 8588296201 then (if q < 8321499103 then 131 else 19) else (if q < 8588869633 then 61 else (if q < 8589866743 then 1447 else 17))) else (if q < 9324626347 then (if q < 8589868927 then 43 else 761) else (if q < 9334953983 then 61 else (if q < 9488227591 then 97 else 3769)))) else (if q < 9624951407 then (if q < 9489317503 then (if q < 9489312631 then 941 else 131) else (if q < 9490542097 then 307 else (if q < 9491560447 then 71 else 19))) else (if q < 9626676991 then (if q < 9625122691 then 283 else 659) else (if q < 9626714011 then 29 else (if q < 9627496447 then 317 else 101)))))

private def factor76 (q : ℕ) : ℕ :=
  (if q < 9795649663 then (if q < 9637297223 then (if q < 9627861251 then (if q < 9627506143 then 59 else 41) else (if q < 9629061163 then 59 else (if q < 9629073407 then 1483 else 109))) else (if q < 9637297247 then (if q < 9637297231 then 599 else 313) else (if q < 9638510191 then 18013 else (if q < 9638510207 then 109 else 83)))) else (if q < 9797874871 then (if q < 9796688767 then (if q < 9796100023 then 97 else 73) else (if q < 9796826881 then 3919 else (if q < 9797816761 then 1511 else 383))) else (if q < 9797875453 then (if q < 9797875447 then 389 else 1553) else (if q < 9797894143 then 257 else (if q < 10029591391 then 277 else 29)))))

private def factor77 (q : ℕ) : ℕ :=
  (if q < 10355730431 then (if q < 10354432943 then (if q < 10043515903 then (if q < 10042277887 then 139 else 41) else (if q < 10329504967 then 149 else (if q < 10331193343 then 61 else 101))) else (if q < 10355657567 then (if q < 10354462571 then 37 else 71) else (if q < 10355706947 then 79 else (if q < 10355729401 then 29 else 17)))) else (if q < 10368306271 then (if q < 10366419967 then (if q < 10366202563 then 41 else 71) else (if q < 10368187903 then 1237 else (if q < 10368188407 then 2833 else 8297))) else (if q < 10993893367 then (if q < 10979295647 then 853 else 109) else (if q < 10993893373 then 73 else (if q < 10993924351 then 19 else 31)))))

private def factor78 (q : ℕ) : ℕ :=
  (if q < 12433997791 then (if q < 11826307951 then (if q < 11812010863 then (if q < 11811994111 then 37 else 17) else (if q < 11812012007 then 3581 else (if q < 11825045527 then 523 else 71))) else (if q < 11826307967 then (if q < 11826307963 then 193 else 5119) else (if q < 11826308327 then 29 else (if q < 12433996831 then 31 else 43)))) else (if q < 12435520543 then (if q < 12434458111 then (if q < 12434432281 then 109873 else 17) else (if q < 12435472381 then 149 else (if q < 12435488503 then 1103 else 14449))) else (if q < 12463902271 then (if q < 12446597377 then 7549 else 29) else (if q < 12465403903 then 1229 else (if q < 12465435823 then 1171 else 31)))))

private def factor79 (q : ℕ) : ℕ :=
  (if q < 12835051447 then (if q < 12479007767 then (if q < 12479003897 then (if q < 12478914751 then 29 else 100151) else (if q < 12479003903 then 251 else (if q < 12479004623 then 31 else 19))) else (if q < 12482248447 then (if q < 12479087107 then 14633 else 31) else (if q < 12833235781 then 59 else (if q < 12833478781 then 107 else 619)))) else (if q < 12835594333 then (if q < 12835520881 then (if q < 12835094527 then 47 else 22147) else (if q < 12835567543 then 1471 else (if q < 12835586047 then 41 else 37))) else (if q < 12835618813 then (if q < 12835618687 then 69427 else 74713) else (if q < 12836667391 then 131 else (if q < 12837123847 then 21227 else 29)))))

private def factor80 (q : ℕ) : ℕ :=
  (if q < 12882542207 then (if q < 12851322943 then (if q < 12849760303 then (if q < 12849729631 then 2659 else 23) else (if q < 12849778687 then 37 else (if q < 12851216383 then 53549 else 97973))) else (if q < 12880658761 then (if q < 12851346943 then 29 else 569) else (if q < 12880691521 then 5003 else (if q < 12882280447 then 37273 else 8039)))) else (if q < 12883309567 then (if q < 12882804223 then (if q < 12882542591 then 59 else 17) else (if q < 12883259383 then 229 else (if q < 12883263487 then 367 else 55163))) else (if q < 12884800063 then (if q < 12883329013 then 163 else 101) else (if q < 12884800111 then 2837 else (if q < 12884800127 then 293 else 97)))))

private def factor81 (q : ℕ) : ℕ :=
  (if q < 13372782151 then (if q < 12884865017 then (if q < 12884803391 then (if q < 12884803367 then 41 else 6203) else (if q < 12884803583 then 47 else (if q < 12884862943 then 19 else 37))) else (if q < 12884877311 then (if q < 12884865023 then 31 else 84067) else (if q < 12884901881 then 23 else (if q < 13372683391 then 109 else 23)))) else (if q < 13807622431 then (if q < 13392201727 then (if q < 13389037567 then 29 else 1361) else (if q < 13805943511 then 337 else (if q < 13807543423 then 149 else 29))) else (if q < 13822718653 then (if q < 13821689983 then 97 else 29311) else (if q < 13823351041 then 59 else (if q < 13824386431 then 647 else 88747)))))

private def factor82 (q : ℕ) : ℕ :=
  (if q < 14693418437 then (if q < 14640618367 then (if q < 14233976101 then (if q < 14230659647 then 19571 else 31) else (if q < 14233976831 then 307 else (if q < 14640569311 then 43 else 271))) else (if q < 14658567607 then (if q < 14658558847 then 91493 else 31) else (if q < 14692577567 then 61 else (if q < 14692876543 then 37 else 50321)))) else (if q < 14695046143 then (if q < 14694448567 then (if q < 14694439807 then 9437 else 787) else (if q < 14694991097 then 29 else (if q < 14695033151 then 17 else 43))) else (if q < 14696725583 then (if q < 14695268351 then 17 else 131) else (if q < 14696729071 then 47 else (if q < 14696729087 then 43 else 41)))))

private def factor83 (q : ℕ) : ℕ :=
  (if q < 15496789631 then (if q < 15275712511 then (if q < 14696812307 then (if q < 14696808487 then 223 else 229) else (if q < 14696840831 then 17 else (if q < 15272927353 then 97 else 43991))) else (if q < 15493143571 then (if q < 15491104963 then 19 else 317) else (if q < 15493152127 then 19 else (if q < 15493152767 then 32803 else 19)))) else (if q < 15768411103 then (if q < 15749340031 then (if q < 15747426847 then 293 else 37) else (if q < 15765602431 then 62983 else (if q < 15768379903 then 19 else 17))) else (if q < 15768461311 then (if q < 15768461047 then 2437 else 1657) else (if q < 16634612503 then 3373 else (if q < 16638677023 then 563 else 233)))))

private def factor84 (q : ℕ) : ℕ :=
  (if q < 17176722943 then (if q < 16642899967 then (if q < 16640950783 then (if q < 16639852561 then 1009 else 76379) else (if q < 16642609153 then 2609 else (if q < 16642869247 then 17 else 29))) else (if q < 16642932223 then (if q < 16642930687 then 18671 else 337) else (if q < 16642998271 then 37 else (if q < 17176690693 then 227 else 263)))) else (if q < 17179738111 then (if q < 17177673727 then (if q < 17177640967 then 23 else 67) else (if q < 17179733503 then 73 else (if q < 17179737823 then 17 else 59))) else (if q < 17671851331 then (if q < 17179820023 then 61 else 29) else (if q < 18959862007 then 16603 else (if q < 18959862013 then 313 else 17891)))))

private def factor85 (q : ℕ) : ℕ :=
  (if q < 19250220811 then (if q < 18981084487 then (if q < 18978486271 then (if q < 18976604671 then 89 else 17) else (if q < 18978508831 then 23 else (if q < 18978626431 then 29 else 3187))) else (if q < 18981313543 then (if q < 18981089311 then 113 else 2593) else (if q < 18982993921 then 877 else (if q < 18983120887 then 461 else 859)))) else (if q < 19254999487 then (if q < 19251083647 then (if q < 19250294527 then 59 else 1193) else (if q < 19253428211 then 131 else (if q < 19253428223 then 149 else 47))) else (if q < 19258138621 then (if q < 19254999551 then 29851 else 19) else (if q < 19273879423 then 37 else (if q < 19274649643 then 283 else 59)))))

private def factor86 (q : ℕ) : ℕ :=
  (if q < 19595633527 then (if q < 19592199607 then (if q < 19277008511 then (if q < 19276966031 then 293 else 367) else (if q < 19591280641 then 1429 else (if q < 19592069143 then 17 else 50459))) else (if q < 19593368191 then (if q < 19593321463 then 41 else 449) else (if q < 19593396223 then 83 else (if q < 19593635077 then 17 else 5399)))) else (if q < 20708925143 then (if q < 20084301823 then (if q < 20084239423 then 19 else 23) else (if q < 20655757183 then 17 else (if q < 20708865887 then 132103 else 3793))) else (if q < 20711458303 then (if q < 20711446813 then 29 else 271) else (if q < 20711458813 then 43 else (if q < 20711460607 then 76541 else 4457)))))

private def factor87 (q : ℕ) : ℕ :=
  (if q < 20733250687 then (if q < 20731691263 then (if q < 20711473147 then (if q < 20711473141 then 127 else 29) else (if q < 20729834767 then 31 else (if q < 20729894083 then 683 else 19))) else (if q < 20732286493 then (if q < 20732024353 then 23 else 71) else (if q < 20732444671 then 269 else (if q < 20732579887 then 97 else 47)))) else (if q < 21958591261 then (if q < 20736376831 then (if q < 20736376567 then 25013 else 45119) else (if q < 20736524287 then 193 else (if q < 20736612607 then 43013 else 10321))) else (if q < 23623989247 then (if q < 21987852287 then 397 else 29) else (if q < 23624010023 then 479 else (if q < 23624023991 then 1039 else 67)))))

private def factor88 (q : ℕ) : ℕ :=
  (if q < 24930942961 then (if q < 24865678423 then (if q < 23652615871 then (if q < 23650091071 then 107 else 61) else (if q < 23652615911 then 59497 else (if q < 24864457801 then 41 else 37))) else (if q < 24868954111 then (if q < 24868947967 then 19 else 367) else (if q < 24869011207 then 41281 else (if q < 24870977023 then 5897 else 4643)))) else (if q < 24958008703 then (if q < 24955060223 then (if q < 24955060093 then 523 else 96557) else (if q < 24958007803 then 17 else (if q < 24958007807 then 48859 else 139))) else (if q < 24958009337 then (if q < 24958009247 then 17 else 17) else (if q < 24958009343 then 313 else (if q < 24958015531 then 23 else 1283)))))

private def factor89 (q : ℕ) : ℕ :=
  (if q < 25668601093 then (if q < 24964396921 then (if q < 24958205903 then (if q < 24958205897 then 19 else 193) else (if q < 24960041023 then 17 else (if q < 24960401407 then 15017 else 137))) else (if q < 25666537087 then (if q < 25666438801 then 53 else 46141) else (if q < 25668079453 then 19 else (if q < 25668087553 then 31 else 811)))) else (if q < 25671135103 then (if q < 25670187007 then (if q < 25668633853 then 251 else 1213) else (if q < 25670188927 then 503 else (if q < 25670189023 then 461 else 17))) else (if q < 25671172063 then (if q < 25671139327 then 73613 else 4909) else (if q < 25672827391 then 5059 else (if q < 25674296671 then 73 else 1381)))))

private def factor90 (q : ℕ) : ℕ :=
  (if q < 25762447873 then (if q < 25702498813 then (if q < 25699459327 then (if q < 25699295263 then 113 else 103) else (if q < 25702492687 then 31 else (if q < 25702498687 then 19 else 439))) else (if q < 25760891647 then (if q < 25702694911 then 563 else 29959) else (if q < 25761415807 then 1223 else (if q < 25762439683 then 29 else 761)))) else (if q < 25766633407 then (if q < 25765412887 then (if q < 25765085183 then 20399 else 39983) else (if q < 25765609213 then 277 else (if q < 25766526943 then 41 else 19))) else (if q < 25769600231 then (if q < 25766633471 then 23 else 181) else (if q < 25769601007 then 19 else (if q < 25769601023 then 139 else 4241)))))

private def factor91 (q : ℕ) : ℕ :=
  (if q < 26782688263 then (if q < 25769754623 then (if q < 25769607167 then (if q < 25769607103 then 37 else 311) else (if q < 25769725951 then 3259 else (if q < 25769754613 then 449 else 10667))) else (if q < 26745577471 then (if q < 26745573247 then 17 else 37) else (if q < 26776043647 then 17 else (if q < 26777948191 then 17 else 17)))) else (if q < 27615243217 then (if q < 27611821183 then (if q < 26784403423 then 30097 else 5927) else (if q < 27611900191 then 193 else (if q < 27615080263 then 17 else 19))) else (if q < 27645476863 then (if q < 27641692543 then 146647 else 41) else (if q < 27646675717 then 53 else (if q < 27648799231 then 23 else 4733)))))

private def factor92 (q : ℕ) : ℕ :=
  (if q < 29385734401 then (if q < 29313699871 then (if q < 28433813503 then (if q < 28393818367 then 113717 else 19) else (if q < 29280059383 then 23 else (if q < 29281138477 then 19 else 37))) else (if q < 29317117663 then (if q < 29317117111 then 19 else 733) else (if q < 29317136383 then 31 else (if q < 29384557183 then 1933 else 2131)))) else (if q < 29393598287 then (if q < 29390499331 then (if q < 29389982143 then 2861 else 17) else (if q < 29392615423 then 23 else (if q < 29393451167 then 23 else 151))) else (if q < 29393616991 then (if q < 29393616877 then 61 else 127669) else (if q < 29393644927 then 53 else (if q < 29393681663 then 29 else 19)))))

private def factor93 (q : ℕ) : ℕ :=
  (if q < 31533447181 then (if q < 30986302471 then (if q < 30549123511 then (if q < 30545854711 then 17 else 17) else (if q < 30985771807 then 137 else (if q < 30986287151 then 59 else 73))) else (if q < 30993579263 then (if q < 30986304247 then 39443 else 809) else (if q < 31494733537 then 1777 else (if q < 31495309057 then 59 else 2153)))) else (if q < 33273380863 then (if q < 31536822271 then (if q < 31534579711 then 2129 else 353) else (if q < 31536840703 then 137 else (if q < 31536922111 then 107 else 83))) else (if q < 33273513991 then (if q < 33273498121 then 69383 else 37) else (if q < 33277512727 then 31 else (if q < 33277589503 then 150889 else 68699)))))

private def factor94 (q : ℕ) : ℕ :=
  (if q < 34359670783 then (if q < 33285861241 then (if q < 33285736447 then (if q < 33285734653 then 26597 else 691) else (if q < 33285742033 then 101 else (if q < 33285742591 then 179209 else 19))) else (if q < 34353184807 then (if q < 33285861247 then 1249 else 1259) else (if q < 34355281951 then 89519 else (if q < 34355412991 then 53 else 131)))) else (if q < 37957271551 then (if q < 37297146883 then (if q < 34359738367 then 33773 else 31) else (if q < 37952910367 then 829 else (if q < 37953190657 then 191 else 41))) else (if q < 37966241791 then (if q < 37962552343 then 41 else 97) else (if q < 38500490767 then 37 else (if q < 38500564483 then 17 else 31)))))

private def factor95 (q : ℕ) : ℕ :=
  (if q < 38553932063 then (if q < 38509985791 then (if q < 38506783001 then (if q < 38506594303 then 52561 else 97) else (if q < 38506807483 then 59 else (if q < 38506856441 then 23 else 107))) else (if q < 38509999103 then (if q < 38509999097 then 211 else 79) else (if q < 38549188927 then 389 else (if q < 38549188991 then 37 else 29)))) else (if q < 39191267047 then (if q < 39184399207 then (if q < 38554042363 then 397 else 443) else (if q < 39184400383 then 167 else (if q < 39187307527 then 433 else 59))) else (if q < 39191276983 then (if q < 39191268223 then 101 else 17) else (if q < 39191464447 then 24109 else (if q < 40020529543 then 71 else 53)))))

private def factor96 (q : ℕ) : ℕ :=
  (if q < 41422942207 then (if q < 41314483057 then (if q < 40169111551 then (if q < 40168953367 then 55243 else 29) else (if q < 41310030703 then 251 else (if q < 41311408903 then 116167 else 73))) else (if q < 41422854127 then (if q < 41315072401 then 271 else 29) else (if q < 41422917631 then 43 else (if q < 41422921711 then 47 else 31)))) else (if q < 41464348543 then (if q < 41459669527 then (if q < 41459145313 then 19 else 44497) else (if q < 41459827711 then 263 else (if q < 41463356161 then 52747 else 241))) else (if q < 41466501343 then (if q < 41464572991 then 8111 else 829) else (if q < 41472753631 then 419 else (if q < 41473225201 then 17 else 94219)))))

private def factor97 (q : ℕ) : ℕ :=
  (if q < 49737319153 then (if q < 47300133403 then (if q < 43975675661 then (if q < 43975573471 then 347 else 113) else (if q < 47247978487 then 29 else (if q < 47248047983 then 1559 else 919))) else (if q < 47305231823 then (if q < 47305231807 then 61 else 23) else (if q < 47305231871 then 37 else (if q < 47305233263 then 557 else 53)))) else (if q < 49916017663 then (if q < 49738022911 then (if q < 49737895873 then 37 else 145063) else (if q < 49786389511 then 37967 else (if q < 49861885951 then 137 else 67))) else (if q < 49916031071 then (if q < 49916031023 then 47 else 17) else (if q < 49916348431 then 53 else (if q < 49916387263 then 71 else 19)))))

private def factor98 (q : ℕ) : ℕ :=
  (if q < 51346669567 then (if q < 51332943127 then (if q < 49916411903 then (if q < 49916411807 then 31 else 37) else (if q < 49928896111 then 139 else (if q < 49928993791 then 211943 else 23))) else (if q < 51337267711 then (if q < 51335914087 then 401 else 83) else (if q < 51342475231 then 95929 else (if q < 51346665463 then 263 else 19)))) else (if q < 51529056223 then (if q < 51354666367 then (if q < 51348495391 then 19 else 19) else (if q < 51399114463 then 193789 else (if q < 51522782473 then 3137 else 131))) else (if q < 51530825791 then (if q < 51530168831 then 223 else 19) else (if q < 51533053951 then 113 else (if q < 51533119487 then 283 else 151)))))

private def factor99 (q : ℕ) : ℕ :=
  (if q < 51539509247 then (if q < 51539202047 then (if q < 51533266943 then (if q < 51533266937 then 23 else 5051) else (if q < 51539200511 then 93893 else (if q < 51539202031 then 41 else 211))) else (if q < 51539213503 then (if q < 51539213471 then 73061 else 383) else (if q < 51539213567 then 499 else (if q < 51539492863 then 119653 else 1487)))) else (if q < 53555725087 then (if q < 53484625261 then (if q < 51539607527 then 211 else 1667) else (if q < 53491123207 then 313 else (if q < 53552061697 then 23 else 19))) else (if q < 55230158881 then (if q < 53565271063 then 19 else 8443) else (if q < 55286680837 then 347 else (if q < 55290742783 then 79 else 1217)))))

private def factor100 (q : ℕ) : ℕ :=
  (if q < 58634235391 then (if q < 56935904407 then (if q < 55297268863 then (if q < 55293404167 then 23 else 27617) else (if q < 55297545727 then 23 else (if q < 55297595167 then 97 else 2081))) else (if q < 58560114103 then (if q < 56944148983 then 89 else 32491) else (if q < 58560118783 then 114329 else (if q < 58562473471 then 23 else 3061)))) else (if q < 58787234047 then (if q < 58777758967 then (if q < 58777758847 then 19 else 31) else (if q < 58777759231 then 113 else (if q < 58787233951 then 59219 else 163))) else (if q < 58787289727 then (if q < 58787249231 then 17 else 19) else (if q < 58787364863 then 179 else (if q < 61956906463 then 37 else 107)))))

private def factor101 (q : ℕ) : ℕ :=
  (if q < 63067193311 then (if q < 63059494711 then (if q < 61972574303 then (if q < 61972574297 then 31039 else 6271) else (if q < 61972610047 then 19 else (if q < 61987158511 then 61 else 47))) else (if q < 63062409727 then (if q < 63061460551 then 43 else 140449) else (if q < 63066894367 then 83 else (if q < 63067185151 then 59 else 149)))) else (if q < 63073644511 then (if q < 63069156223 then (if q < 63067193341 then 6151 else 23497) else (if q < 63073222657 then 41 else (if q < 63073521661 then 64811 else 31))) else (if q < 63073941901 then (if q < 63073844191 then 17 else 9613) else (if q < 66484319743 then 113 else (if q < 66546996247 then 59 else 17)))))

private def factor102 (q : ℕ) : ℕ :=
  (if q < 66571484191 then (if q < 66563358781 then (if q < 66555183103 then (if q < 66555088927 then 80909 else 17) else (if q < 66555215743 then 317 else (if q < 66559803391 then 67 else 53))) else (if q < 66563802103 then (if q < 66563604511 then 17 else 113) else (if q < 66571469311 then 20411 else (if q < 66571476991 then 17 else 40343)))) else (if q < 66571864063 then (if q < 66571730941 then (if q < 66571722751 then 173 else 47) else (if q < 66571802623 then 17 else (if q < 66571862143 then 23 else 9043))) else (if q < 68706369631 then (if q < 66571993087 then 13451 else 263) else (if q < 68710301761 then 139 else (if q < 68710563871 then 151 else 373)))))

private def factor103 (q : ℕ) : ℕ :=
  (if q < 75924357247 then (if q < 74679590507 then (if q < 68719476703 then (if q < 68719345663 then 17 else 20897) else (if q < 74597295103 then 17 else (if q < 74599528447 then 2287 else 499))) else (if q < 75913963921 then (if q < 75913945087 then 37 else 47) else (if q < 75914501023 then 23 else (if q < 75914505727 then 101 else 449)))) else (if q < 75933378271 then (if q < 75932483071 then (if q < 75931975687 then 181 else 19) else (if q < 75932483551 then 7741 else (if q < 75933231103 then 9419 else 59))) else (if q < 77013712883 then (if q < 77000883247 then 47 else 23) else (if q < 77019998207 then 246073 else (if q < 77098377787 then 43 else 4201)))))

private def factor104 (q : ℕ) : ℕ :=
  (if q < 80348379647 then (if q < 78373472767 then (if q < 77107496447 then (if q < 77107496383 then 59359 else 31) else (if q < 77108081663 then 433 else (if q < 78365122567 then 31 else 1447))) else (if q < 78374540311 then (if q < 78373510141 then 541 else 171427) else (if q < 78374764543 then 431 else (if q < 78383151103 then 41 else 101)))) else (if q < 82649154943 then (if q < 82628966527 then (if q < 82622712343 then 523 else 23) else (if q < 82630143157 then 41 else (if q < 82636039741 then 19 else 1103))) else (if q < 82835463551 then (if q < 82649513983 then 139 else 877) else (if q < 82845835213 then 883 else (if q < 82845835231 then 17257 else 29)))))

private def factor105 (q : ℕ) : ℕ :=
  (if q < 82946097151 then (if q < 82929541423 then (if q < 82845892607 then (if q < 82845892603 then 23 else 19) else (if q < 82919339071 then 41 else (if q < 82928697343 then 739 else 47))) else (if q < 82933002751 then (if q < 82930319551 then 17 else 272359) else (if q < 82940158981 then 653 else (if q < 82945507327 then 617 else 202613)))) else (if q < 94238954311 then (if q < 82946554111 then (if q < 82946450407 then 673 else 19) else (if q < 87951351317 then 101 else (if q < 87951406853 then 17 else 23))) else (if q < 94496039023 then (if q < 94495956991 then 113 else 113) else (if q < 94610466527 then 593 else (if q < 94610466623 then 257 else 271)))))

private def factor106 (q : ℕ) : ℕ :=
  (if q < 102672006193 then (if q < 99832031231 then (if q < 99572787343 then (if q < 99475664863 then 7727 else 467) else (if q < 99595780093 then 8609 else (if q < 99832031183 then 199 else 73))) else (if q < 99835973953 then (if q < 99832823591 then 23 else 89) else (if q < 99841605631 then 69257 else (if q < 99857767423 then 19 else 17)))) else (if q < 102684167071 then (if q < 102672153631 then (if q < 102672024031 then 41 else 30307) else (if q < 102680755711 then 4817 else (if q < 102684142621 then 3259 else 19))) else (if q < 102684949501 then (if q < 102684656743 then 829 else 41) else (if q < 102684950527 then 81049 else (if q < 102693208063 then 29 else 43)))))

private def factor107 (q : ℕ) : ℕ :=
  (if q < 103060337647 then (if q < 102809994733 then (if q < 102710116351 then (if q < 102709332727 then 28229 else 1993) else (if q < 102798228991 then 43 else (if q < 102809970751 then 23 else 29959))) else (if q < 102810712063 then (if q < 102810577423 then 17 else 43) else (if q < 102810773503 then 41 else (if q < 102810779647 then 17 else 77617)))) else (if q < 103066517503 then (if q < 103061651533 then (if q < 103060337663 then 37 else 29) else (if q < 103061651551 then 23 else (if q < 103062437887 then 109 else 797))) else (if q < 103066533887 then (if q < 103066533631 then 103 else 3527) else (if q < 103078400927 then 233 else (if q < 103078404031 then 101 else 1531)))))

private def factor108 (q : ℕ) : ℕ :=
  (if q < 110586702871 then (if q < 106982309887 then (if q < 103079011327 then (if q < 103078920143 then 17 else 61) else (if q < 103079215103 then 109 else (if q < 106982250631 then 53 else 43))) else (if q < 107124535501 then (if q < 107111450167 then 71 else 149257) else (if q < 110460972871 then 983 else (if q < 110461190143 then 193 else 23)))) else (if q < 117120228223 then (if q < 110594562241 then (if q < 110594534431 then 114769 else 43) else (if q < 110594883583 then 306167 else (if q < 110595196927 then 97 else 67))) else (if q < 117124554493 then (if q < 117122054143 then 1061 else 43) else (if q < 117267650263 then 67 else (if q < 117555517927 then 257 else 251)))))

private def factor109 (q : ℕ) : ℕ :=
  (if q < 123945216991 then (if q < 117574579711 then (if q < 117574393151 then (if q < 117573942271 then 36469 else 127) else (if q < 117574467511 then 23 else (if q < 117574498463 then 19 else 1237))) else (if q < 122203840621 then (if q < 122190782407 then 149 else 47) else (if q < 122205700093 then 17 else (if q < 123913812991 then 1823 else 17)))) else (if q < 125994795007 then (if q < 125979414751 then (if q < 123945222143 then 142949 else 59) else (if q < 125994720127 then 167 else (if q < 125994794623 then 1583 else 109))) else (if q < 126124819423 then (if q < 126111290791 then 45341 else 17) else (if q < 126133788727 then 23 else (if q < 126134386591 then 17 else 47)))))

private def factor110 (q : ℕ) : ℕ :=
  (if q < 133127192641 then (if q < 126147288991 then (if q < 126147043327 then (if q < 126138318847 then 23 else 109) else (if q < 126147284863 then 101 else (if q < 126147288703 then 103 else 29))) else (if q < 133094117383 then (if q < 133094055967 then 653 else 41) else (if q < 133110169921 then 1889 else (if q < 133110431743 then 43 else 19)))) else (if q < 133143437311 then (if q < 133127604223 then (if q < 133127542783 then 3067 else 101) else (if q < 133127733247 then 4733 else (if q < 133142945791 then 4153 else 83))) else (if q < 133143986113 then (if q < 133143461887 then 59 else 23) else (if q < 137413787647 then 83 else (if q < 137421127807 then 19 else 619)))))

private def factor111 (q : ℕ) : ℕ :=
  (if q < 151829002111 then (if q < 149359181011 then (if q < 137437642753 then (if q < 137421914143 then 28627 else 7817) else (if q < 137437904893 then 89 else (if q < 137438953471 then 31 else 223))) else (if q < 151809898423 then (if q < 151793702911 then 809 else 109) else (if q < 151812762631 then 751 else (if q < 151827927697 then 23 else 19)))) else (if q < 154039996391 then (if q < 154008669181 then (if q < 151829086207 then 350459 else 1061) else (if q < 154026360703 then 73 else (if q < 154027083043 then 17 else 41))) else (if q < 154196755967 then (if q < 154064978623 then 246121 else 70249) else (if q < 154197111391 then 37 else (if q < 154197197177 then 113 else 379)))))

private def factor112 (q : ℕ) : ℕ :=
  (if q < 156765068077 then (if q < 154216169467 then (if q < 154216068091 then (if q < 154214992891 then 19 else 53) else (if q < 154216163323 then 557 else (if q < 154216163327 then 17 else 67))) else (if q < 156746945503 then (if q < 156737596831 then 41 else 331691) else (if q < 156749230111 then 17 else (if q < 156764061703 then 47387 else 2273)))) else (if q < 160675813471 then (if q < 156765997951 then (if q < 156765857791 then 3571 else 127) else (if q < 156766007263 then 359 else (if q < 156766306303 then 17 else 23))) else (if q < 165245952007 then (if q < 165245398321 then 88591 else 1877) else (if q < 165260198143 then 23 else (if q < 165260296183 then 199 else 45491)))))

private def factor113 (q : ℕ) : ℕ :=
  (if q < 165691785211 then (if q < 165691670527 then (if q < 165671401151 then (if q < 165272079487 then 19 else 97) else (if q < 165691311167 then 19 else (if q < 165691416493 then 1723 else 31))) else (if q < 165691686911 then (if q < 165691686847 then 9811 else 29) else (if q < 165691768831 then 133187 else (if q < 165691785151 then 401 else 79)))) else (if q < 165889749007 then (if q < 165853424647 then (if q < 165838678111 then 1109 else 47) else (if q < 165859149823 then 19 else (if q < 165880159771 then 2137 else 373))) else (if q < 165892900351 then (if q < 165891012541 then 62603 else 1613) else (if q < 165892900807 then 17 else (if q < 175880674483 then 31 else 421)))))

private def factor114 (q : ℕ) : ℕ :=
  (if q < 198952091647 then (if q < 188992080383 then (if q < 188991913951 then (if q < 188968843681 then 223051 else 31) else (if q < 188992080187 then 23 else (if q < 188992080191 then 201401 else 19))) else (if q < 189220927487 then (if q < 188992173823 then 17 else 19) else (if q < 189220933247 then 53 else (if q < 198952091551 then 2351 else 23)))) else (if q < 199662636031 then (if q < 199446462463 then (if q < 198967816063 then 43 else 90599) else (if q < 199446973183 then 419 else (if q < 199447543807 then 52057 else 227))) else (if q < 199665393727 then (if q < 199664062463 then 17 else 20341) else (if q < 199665537023 then 19 else (if q < 199665647183 then 137 else 397)))))

private def factor115 (q : ℕ) : ℕ :=
  (if q < 205369900927 then (if q < 205361496061 then (if q < 199683210751 then (if q < 199674167533 then 23 else 691) else (if q < 199699202047 then 7793 else (if q < 205344537703 then 37 else 107))) else (if q < 205369080703 then (if q < 205368334207 then 16189 else 23) else (if q < 205369376767 then 17 else (if q < 205369509343 then 73351 else 41)))) else (if q < 205594166017 then (if q < 205386678271 then (if q < 205382613013 then 121421 else 56687) else (if q < 205393981567 then 23 else (if q < 205418665471 then 37 else 19))) else (if q < 205596262903 then (if q < 205595674111 then 157 else 17) else (if q < 205596459007 then 29 else (if q < 205618873861 then 167 else 188677)))))

private def factor116 (q : ℕ) : ℕ :=
  (if q < 206156801791 then (if q < 206124867583 then (if q < 206090540191 then (if q < 205621551103 then 17 else 17) else (if q < 206120681471 then 28933 else (if q < 206124744703 then 31 else 31))) else (if q < 206132477951 then (if q < 206124873727 then 223211 else 167) else (if q < 206132953087 then 43 else (if q < 206156801023 then 2237 else 8329)))) else (if q < 206158036991 then (if q < 206156808191 then (if q < 206156808127 then 19 else 31) else (if q < 206158022647 then 1151 else (if q < 206158024703 then 23 else 53))) else (if q < 206158430207 then (if q < 206158168063 then 113 else 29) else (if q < 213938501047 then 23 else (if q < 213964514431 then 47 else 20219)))))

private def factor117 (q : ℕ) : ℕ :=
  (if q < 220920694783 then (if q < 214223585503 then (if q < 214222900327 then (if q < 214222900321 then 101 else 4271) else (if q < 214222900351 then 29 else (if q < 214222912711 then 397 else 47))) else (if q < 214262349823 then (if q < 214235992681 then 145589 else 3221) else (if q < 220895412223 then 213881 else (if q < 220920635527 then 73 else 1031)))) else (if q < 221163603967 then (if q < 221146723351 then (if q < 220921958911 then 55823 else 349313) else (if q < 221146828813 then 19 else (if q < 221150307901 then 17 else 53881))) else (if q < 221189345281 then (if q < 221189128183 then 3259 else 304961) else (if q < 221190182911 then 37 else (if q < 221190815743 then 101 else 47)))))

private def factor118 (q : ℕ) : ℕ :=
  (if q < 235148935807 then (if q < 235111035391 then (if q < 234536941567 then (if q < 234244089601 then 3863 else 83) else (if q < 234537058303 then 23 else (if q < 235086024703 then 67 else 101))) else (if q < 235123770421 then (if q < 235111035871 then 83 else 29) else (if q < 235123994653 then 23 else (if q < 235147609343 then 19 else 31)))) else (if q < 247890433663 then (if q < 235149453311 then (if q < 235149158911 then 61 else 3889) else (if q < 244053394303 then 17 else (if q < 244366837633 then 83 else 19))) else (if q < 247948634047 then (if q < 247890444287 then 8053 else 443) else (if q < 251989440511 then 1117 else (if q < 251989583431 then 821 else 91823)))))

private def factor119 (q : ℕ) : ℕ :=
  (if q < 252294692863 then (if q < 252274950271 then (if q < 252249638911 then (if q < 252245842207 then 5503 else 859) else (if q < 252268772551 then 163 else (if q < 252268773247 then 131 else 54167))) else (if q < 252294086647 then (if q < 252276629503 then 8933 else 79) else (if q < 252294569983 then 479 else (if q < 252294577663 then 43 else 61)))) else (if q < 266220101821 then (if q < 266172109057 then (if q < 266153800063 then 8011 else 59) else (if q < 266186785477 then 277 else (if q < 266188365823 then 23 else 71))) else (if q < 266253435127 then (if q < 266237182261 then 229153 else 8527) else (if q < 266283270151 then 107 else (if q < 266286889951 then 107 else 17)))))

private def factor120 (q : ℕ) : ℕ :=
  (if q < 298718362031 then (if q < 274844352511 then (if q < 274827567103 then (if q < 274825478527 then 73 else 23) else (if q < 274841993473 then 677 else (if q < 274842190087 then 4507 else 347))) else (if q < 274877120383 then (if q < 274875736063 then 23 else 79) else (if q < 298348547407 then 1511 else (if q < 298398113791 then 71 else 17)))) else (if q < 308394394303 then (if q < 308079992783 then (if q < 303658022911 then 79 else 15973) else (if q < 308130217951 then 29 else (if q < 308393511421 then 10301 else 2003))) else (if q < 308429984767 then (if q < 308394394367 then 6709 else 23) else (if q < 308429985763 then 19 else (if q < 308429985767 then 17 else 533711)))))

private def factor121 (q : ℕ) : ℕ :=
  (if q < 313498441537 then (if q < 313458995383 then (if q < 308432136191 then (if q < 308431946743 then 281767 else 23) else (if q < 308432338943 then 2927 else (if q < 313441654783 then 19 else 17))) else (if q < 313475193631 then (if q < 313460490271 then 2687 else 154619) else (if q < 313475193727 then 32423 else (if q < 313494339583 then 23 else 113)))) else (if q < 313532014591 then (if q < 313530220543 then (if q < 313530215287 then 79 else 2971) else (if q < 313531715071 then 12457 else (if q < 313531715437 then 17 else 7949))) else (if q < 330492114943 then (if q < 321000675343 then 29 else 409) else (if q < 330515866111 then 36943 else (if q < 330519087361 then 97 else 29)))))

private def factor122 (q : ℕ) : ℕ :=
  (if q < 331782025087 then (if q < 331383340927 then (if q < 330595664743 then (if q < 330520592383 then 631 else 31) else (if q < 331382622331 then 467 else (if q < 331382915323 then 19 else 113))) else (if q < 331383570431 then (if q < 331383373823 then 283 else 317) else (if q < 331719114751 then 19 else (if q < 331732011007 then 17 else 491)))) else (if q < 377984375147 then (if q < 331785801631 then (if q < 331782025207 then 17 else 19) else (if q < 376955817247 then 41411 else (if q < 377984160383 then 63667 else 41))) else (if q < 378441854971 then (if q < 378341571001 then 59 else 29) else (if q < 397836370951 then 223 else (if q < 397901147341 then 31 else 83)))))

private def factor123 (q : ℕ) : ℕ :=
  (if q < 410688614527 then (if q < 399328248511 then (if q < 399280431103 then (if q < 398895087391 then 191 else 283) else (if q < 399328124927 then 43 else (if q < 399328139263 then 19 else 503))) else (if q < 399331294367 then (if q < 399331074047 then 47 else 37) else (if q < 399331294463 then 31 else (if q < 399366692863 then 593 else 691)))) else (if q < 410739802111 then (if q < 410738161663 then (if q < 410723022847 then 29 else 236507) else (if q < 410738753023 then 41 else (if q < 410738753527 then 17 else 19))) else (if q < 410839657303 then (if q < 410839289983 then 53 else 47) else (if q < 410840465407 then 73 else (if q < 411192655903 then 157 else 23)))))

private def factor124 (q : ℕ) : ℕ :=
  (if q < 412266135551 then (if q < 412232974333 then (if q < 411239981023 then (if q < 411239718913 then 67 else 107) else (if q < 411243118591 then 17 else (if q < 412174266367 then 59 else 41))) else (if q < 412246606207 then (if q < 412246344193 then 751 else 191) else (if q < 412264955903 then 67 else (if q < 412266004543 then 17 else 43)))) else (if q < 412315940863 then (if q < 412313616383 then (if q < 412313190403 then 211 else 47293) else (if q < 412315680703 then 97 else (if q < 412315680767 then 109 else 23))) else (if q < 412316073823 then (if q < 412316049407 then 557 else 37) else (if q < 412316073853 then 239 else (if q < 412316860223 then 4903 else 1627)))))

private def factor125 (q : ℕ) : ℕ :=
  (if q < 442293657613 then (if q < 441790403071 then (if q < 428523012223 then (if q < 428445800647 then 359 else 23) else (if q < 428550455287 then 29021 else (if q < 441789138943 then 17 else 53))) else (if q < 441843496447 then (if q < 441841284223 then 67 else 191) else (if q < 442291548343 then 20509 else (if q < 442292392063 then 109 else 317)))) else (if q < 442378268677 then (if q < 442300628983 then (if q < 442300615807 then 97 else 95467) else (if q < 442327629823 then 29 else (if q < 442378248967 then 1997 else 37))) else (if q < 442380787711 then (if q < 442380365617 then 13291 else 1873) else (if q < 442381631281 then 863 else (if q < 468498215641 then 303469 else 70717)))))

private def factor126 (q : ℕ) : ℕ :=
  (if q < 488763049783 then (if q < 470152914943 then (if q < 469019197951 then (if q < 468538322431 then 17 else 170503) else (if q < 469073873791 then 131 else (if q < 469074163303 then 613009 else 149))) else (if q < 470295769087 then (if q < 470247989311 then 37 else 157) else (if q < 470297870047 then 43 else (if q < 470298918911 then 17 else 97)))) else (if q < 503924944927 then (if q < 495780258157 then (if q < 488785969663 then 31 else 193) else (if q < 495780594383 then 47 else (if q < 495780594431 then 71 else 31))) else (if q < 503979180031 then (if q < 503978880511 then 191 else 709) else (if q < 504537481087 then 61 else (if q < 504590753791 then 53777 else 2113)))))

private def factor127 (q : ℕ) : ℕ :=
  (if q < 532568735767 then (if q < 532437656833 then (if q < 532437499903 then (if q < 532376223871 then 23609 else 17) else (if q < 532437530623 then 3697 else (if q < 532437537823 then 55381 else 9439))) else (if q < 532510932991 then (if q < 532441432063 then 41 else 17) else (if q < 532563365953 then 67 else (if q < 532566032407 then 11003 else 17)))) else (if q < 549650956927 then (if q < 532573749247 then (if q < 532572798973 then 67 else 199931) else (if q < 532573847551 then 29 else (if q < 532575944701 then 7019 else 19))) else (if q < 549684511231 then (if q < 549655150591 then 17 else 18719) else (if q < 549751488511 then 19 else (if q < 549751611391 then 19 else 18583)))))

private def factor128 (q : ℕ) : ℕ :=
  (if q < 616864272383 then (if q < 607316008447 then (if q < 607174811647 then (if q < 565500052087 then 17 else 149) else (if q < 607311710791 then 17 else (if q < 607311983617 then 41 else 89))) else (if q < 616108919743 then (if q < 607401958663 then 47 else 47) else (if q < 616159772671 then 41 else (if q < 616159985663 then 431 else 17)))) else (if q < 626993164561 then (if q < 616864677887 then (if q < 616864677823 then 185723 else 17) else (if q < 626883290881 then 31 else (if q < 626988081151 then 547 else 107))) else (if q < 626996920447 then (if q < 626996322493 then 15551 else 19) else (if q < 627059834887 then 17 else (if q < 627060272767 then 66499 else 107)))))

private def factor129 (q : ℕ) : ℕ :=
  (if q < 662766298111 then (if q < 660982542463 then (if q < 627064028671 then (if q < 627063431167 then 131 else 18041) else (if q < 640291219417 then 421 else (if q < 641968738303 then 3461 else 17))) else (if q < 661031728927 then (if q < 660983808031 then 31793 else 907) else (if q < 661834506271 then 6521 else (if q < 662685235903 then 41 else 23)))) else (if q < 663564050167 then (if q < 663414094081 then (if q < 662766747647 then 24923 else 209717) else (if q < 663464443903 then 23 else (if q < 663520639087 then 1949 else 1993))) else (if q < 663571603327 then (if q < 663571602943 then 19 else 688573) else (if q < 703610810687 then 67 else (if q < 753933212497 then 43 else 1789)))))

private def factor130 (q : ℕ) : ℕ :=
  (if q < 821473116493 then (if q < 795808366207 then (if q < 756683142013 then (if q < 755968321243 then 43 else 17) else (if q < 756883709951 then 19 else (if q < 795805188223 then 577 else 379))) else (if q < 798635884093 then (if q < 797790174847 then 19 else 773713) else (if q < 798650544127 then 29 else (if q < 798656249471 then 166259 else 1151)))) else (if q < 822479962111 then (if q < 821479596031 then (if q < 821476327423 then 17 else 1987) else (if q < 821546647423 then 67 else (if q < 821577493501 then 89 else 17))) else (if q < 824465948671 then (if q < 824364257407 then 31 else 757) else (if q < 824482701311 then 29 else (if q < 824499494911 then 97 else 292661)))))

private def factor131 (q : ℕ) : ℕ :=
  (if q < 856891601311 then (if q < 824631885823 then (if q < 824627415551 then (if q < 824532271097 then 359 else 61) else (if q < 824627429363 then 43 else (if q < 824627429371 then 131 else 29))) else (if q < 824632147711 then (if q < 824632090621 then 89 else 8039) else (if q < 824633720447 then 233 else (if q < 855754004191 then 179 else 211)))) else (if q < 883687835647 then (if q < 856891650847 then (if q < 856891601407 then 167 else 211) else (if q < 857045918983 then 213449 else (if q < 857100910591 then 787 else 17))) else (if q < 884601231607 then (if q < 883688996863 then 17 else 31) else (if q < 884646003223 then 8539 else (if q < 884649800197 then 83 else 17)))))

private def factor132 (q : ℕ) : ℕ :=
  (if q < 1007957762047 then (if q < 940591538143 then (if q < 936976358407 then (if q < 884694466687 then 311 else 95189) else (if q < 937129508863 then 79 else (if q < 938047346497 then 107 else 23))) else (if q < 940596635647 then (if q < 940596635581 then 19 else 229) else (if q < 991561188767 then 821 else (if q < 991793299891 then 17 else 67)))) else (if q < 1009075093471 then (if q < 1008998555647 then (if q < 1007958333727 then 11243 else 1811) else (if q < 1009070309887 then 29 else (if q < 1009075090207 then 23 else 23))) else (if q < 1009176346621 then (if q < 1009106524417 then 53 else 21503) else (if q < 1009181171143 then 19 else (if q < 1009181507071 then 613 else 17)))))

private def factor133 (q : ℕ) : ℕ :=
  (if q < 1099301913847 then (if q < 1065147559807 then (if q < 1064875065343 then (if q < 1064752873543 then 2927 else 229) else (if q < 1064880407287 then 163 else (if q < 1065133080607 then 895861 else 29741))) else (if q < 1065148841983 then (if q < 1065147559933 then 33629 else 5563) else (if q < 1065149825023 then 764629 else (if q < 1099301619253 then 22159 else 577007)))) else (if q < 1194874107653 then (if q < 1099369006081 then (if q < 1099368760351 then 211 else 43) else (if q < 1099371118591 then 1171 else (if q < 1099373215741 then 1423 else 23))) else (if q < 1214789715967 then (if q < 1214632687327 then 73 else 907) else (if q < 1214911611007 then 3163 else (if q < 1232319967231 then 61 else 8209)))))

private def factor134 (q : ℕ) : ℕ :=
  (if q < 1322081500447 then (if q < 1253996232703 then (if q < 1233719943167 then (if q < 1233719943163 then 17 else 10691) else (if q < 1233728543743 then 23 else (if q < 1253992644991 then 17 else 941))) else (if q < 1254126861751 then (if q < 1254120861151 then 983 else 523) else (if q < 1254130417663 then 491 else (if q < 1254130449841 then 59 else 67)))) else (if q < 1322392748023 then (if q < 1322176635697 then (if q < 1322081585023 then 31 else 19) else (if q < 1322230062001 then 997 else (if q < 1322392723543 then 29 else 67))) else (if q < 1325531325511 then (if q < 1325523382277 then 19 else 229) else (if q < 1327143206461 then 89 else (if q < 1327143206527 then 199 else 53)))))

private def factor135 (q : ℕ) : ℕ :=
  (if q < 1642959208447 then (if q < 1513767419887 then (if q < 1407221621177 then (if q < 1407218518037 then 19 else 5701) else (if q < 1507999306531 then 1279 else (if q < 1513366284007 then 41 else 19))) else (if q < 1591721558017 then (if q < 1591345483807 then 397 else 17) else (if q < 1593164597503 then 19 else (if q < 1597375583263 then 17 else 46457)))) else (if q < 1644967768063 then (if q < 1643093425663 then (if q < 1643091329023 then 37 else 17) else (if q < 1643349323647 then 277 else (if q < 1643349323773 then 857 else 2459))) else (if q < 1648929800173 then (if q < 1644972474367 then 5171 else 571) else (if q < 1648929800191 then 131 else (if q < 1648994812417 then 137 else 4481)))))

private def factor136 (q : ℕ) : ℕ :=
  (if q < 1714098765823 then (if q < 1649264197631 then (if q < 1649064542207 then (if q < 1649064542011 then 1217 else 61) else (if q < 1649254858751 then 8713 else (if q < 1649264181247 then 43 else 53))) else (if q < 1711716010111 then (if q < 1649267441663 then 32839 else 577) else (if q < 1713579114487 then 181 else (if q < 1713783202591 then 1621 else 17)))) else (if q < 1769392308223 then (if q < 1767373985791 then (if q < 1767162249343 then 19 else 97) else (if q < 1767374622721 then 421 else (if q < 1769388827911 then 95723 else 29))) else (if q < 1876295494903 then (if q < 1769526493183 then 31 else 805061) else (if q < 1876295495167 then 52153 else (if q < 1880687001727 then 5519 else 97)))))

private def factor137 (q : ℕ) : ℕ :=
  (if q < 2018150187007 then (if q < 1983122377727 then (if q < 1952426074033 then (if q < 1881183076351 then 67 else 23) else (if q < 1952427076447 then 514561 else (if q < 1983122377507 then 19 else 31))) else (if q < 2015916713983 then (if q < 2015699779711 then 101 else 23) else (if q < 2015916720127 then 17417 else (if q < 2017997110783 then 23 else 17)))) else (if q < 2130295119487 then (if q < 2129504895487 then (if q < 2129234396161 then 47 else 19) else (if q < 2129766907903 then 23 else (if q < 2130037637863 then 523 else 17))) else (if q < 2130295128061 then (if q < 2130295119583 then 113 else 150979) else (if q < 2130303778807 then 23 else (if q < 2198603795461 then 330887 else 107)))))

private def factor138 (q : ℕ) : ℕ :=
  (if q < 2467155154943 then (if q < 2199023255551 then (if q < 2198746431487 then (if q < 2198738044927 then 41 else 3833) else (if q < 2199005886463 then 61 else (if q < 2199006478303 then 17 else 26627))) else (if q < 2429246843167 then (if q < 2428986263551 then 13367 else 29) else (if q < 2429608058887 then 29 else (if q < 2467153782271 then 17 else 101)))) else (if q < 2507952324313 then (if q < 2467458711551 then (if q < 2467439886271 then 852191 else 31) else (if q < 2507686313983 then 311 else (if q < 2507951128063 then 2837 else 67))) else (if q < 2508241089247 then (if q < 2507952324607 then 149531 else 109) else (if q < 2508241091071 then 29 else (if q < 2508256114687 then 61 else 41)))))

private def factor139 (q : ℕ) : ℕ :=
  (if q < 3194240501251 then (if q < 2651068301311 then (if q < 2644163170303 then (if q < 2508260900863 then 233 else 41) else (if q < 2644785496063 then 71 else (if q < 2651066990591 then 67 else 127))) else (if q < 3023874781183 then (if q < 3023873283007 then 41 else 83) else (if q < 3027529013503 then 677 else (if q < 3183485057023 then 89 else 19759)))) else (if q < 3195187232767 then (if q < 3194650354943 then (if q < 3194602176511 then 947 else 277) else (if q < 3194650355711 then 29 else (if q < 3194883219487 then 31 else 163))) else (if q < 3289919831551 then (if q < 3289540206583 then 19 else 839) else (if q < 3289919848447 then 41 else (if q < 3289944947203 then 5987 else 23)))))

private def factor140 (q : ℕ) : ℕ :=
  (if q < 3534108754303 then (if q < 3298530689023 then (if q < 3298127249407 then (if q < 3298103921687 then 79 else 1663) else (if q < 3298129084031 then 1063 else (if q < 3298129084391 then 23 else 57557))) else (if q < 3298534883323 then (if q < 3298534883263 then 113 else 31) else (if q < 3298534883327 then 74887 else (if q < 3427577368063 then 144899 else 31)))) else (if q < 3538404926431 then (if q < 3534745874437 then (if q < 3534321127681 then 23 else 421) else (if q < 3534747969937 then 67 else (if q < 3538352635903 then 83 else 271))) else (if q < 3538617663487 then (if q < 3538599200791 then 31 else 127) else (if q < 3539053051903 then 47 else (if q < 3747900948991 then 2441 else 37)))))

private def factor141 (q : ℕ) : ℕ :=
  (if q < 4036300299271 then (if q < 3762386542591 then (if q < 3752593306621 then (if q < 3752582714767 then 400199 else 157) else (if q < 3752593359103 then 6197 else (if q < 3762380580863 then 19 else 66733))) else (if q < 3967173199567 then (if q < 3966244755071 then 29761 else 277) else (if q < 4031831048191 then 79 else (if q < 4035933344263 then 30427 else 9283)))) else (if q < 4397484474367 then (if q < 4397241073663 then (if q < 4259525437501 then 229 else 17) else (if q < 4397459312767 then 401 else (if q < 4397476024327 then 211 else 151))) else (if q < 4397509640191 then (if q < 4397492862967 then 41 else 41) else (if q < 4398011777023 then 503 else (if q < 4398011908063 then 17 else 31)))))

private def factor142 (q : ℕ) : ℕ :=
  (if q < 5015970579967 then (if q < 4934879772671 then (if q < 4398012956671 then (if q < 4398012891133 then 2297 else 4421) else (if q < 4858528366591 then 311 else (if q < 4929279868927 then 1777 else 257))) else (if q < 5015904648631 then (if q < 5015066476543 then 53 else 31) else (if q < 5015904649087 then 43 else (if q < 5015909433343 then 31 else 17)))) else (if q < 5288329478143 then (if q < 5016521799391 then (if q < 5016507441151 then 53 else 19) else (if q < 5122329755341 then 241 else (if q < 5136010805503 then 29 else 47))) else (if q < 5288681472001 then (if q < 5288675143711 then 6073 else 10799) else (if q < 5302093529111 then 18947 else (if q < 5302137124663 then 43 else 70223)))))

private def factor143 (q : ℕ) : ℕ :=
  (if q < 6571836768127 then (if q < 6571786692607 then (if q < 5308572826111 then (if q < 5308512402943 then 809 else 289897) else (if q < 5308572827647 then 1277 else (if q < 6389300709887 then 105277 else 263))) else (if q < 6571820048383 then (if q < 6571810586623 then 229 else 19) else (if q < 6571820056441 then 29 else (if q < 6571820056447 then 599 else 827)))) else (if q < 6596258168063 then (if q < 6595996024831 then (if q < 6573397294591 then 5281 else 199) else (if q < 6596258152447 then 1457891 else (if q < 6596258168047 then 757487 else 773))) else (if q < 6597017862143 then (if q < 6596258168777 then 173 else 5843) else (if q < 6597019434911 then 79 else (if q < 6597019435001 then 3511 else 107)))))

private def factor144 (q : ℕ) : ℕ :=
  (if q < 7524761161711 then (if q < 7077515129863 then (if q < 6854316457951 then (if q < 6597056724991 then 4217 else 43) else (if q < 7076809852927 then 23789 else (if q < 7076809932823 then 29 else 277))) else (if q < 7505186613247 then (if q < 7078106100511 then 31 else 17) else (if q < 7522748006911 then 79 else (if q < 7524732305407 then 257 else 173)))) else (if q < 8072790553153 then (if q < 7932493889503 then (if q < 7524761161727 then 47 else 103) else (if q < 8063662088191 then 79 else (if q < 8071866950647 then 139 else 793901))) else (if q < 8516937584647 then (if q < 8073426495487 then 73 else 17) else (if q < 8517985501183 then 401 else (if q < 8518999998463 then 103 else 23)))))

private def factor145 (q : ℕ) : ℕ :=
  (if q < 9717061496287 then (if q < 8794952179711 then (if q < 8521180477951 then (if q < 8519067613183 then 193 else 42293) else (if q < 8794415181847 then 23 else (if q < 8794415310781 then 752299 else 17))) else (if q < 8796075720703 then (if q < 8796023816191 then 13553 else 20333) else (if q < 8796093022207 then 47 else (if q < 9560593013263 then 431 else 29)))) else (if q < 10031969828863 then (if q < 9869834845951 then (if q < 9869828357887 then 7351 else 431) else (if q < 10030687852543 then 29 else (if q < 10031890632991 then 97 else 47))) else (if q < 10033043598751 then (if q < 10033023868927 then 37 else 71) else (if q < 10576652680063 then 1663 else (if q < 10602963774463 then 107 else 17)))))

private def factor146 (q : ℕ) : ℕ :=
  (if q < 13194038870003 then (if q < 13143673536247 then (if q < 12776962005007 then (if q < 10604273205247 then 281 else 523) else (if q < 12778585198591 then 101 else (if q < 13143050836063 then 31 else 313))) else (if q < 13159679325943 then (if q < 13146894886933 then 59 else 33359) else (if q < 13192516304887 then 17 else (if q < 13192516337647 then 53 else 4721)))) else (if q < 14153552609281 then (if q < 13194139527167 then (if q < 13194110173183 then 197 else 491) else (if q < 13712734703743 then 29 else (if q < 14139023949823 then 4517 else 43))) else (if q < 14155110623293 then (if q < 14154470653951 then 17 else 379) else (if q < 14156033298961 then 49171 else (if q < 14991603795967 then 59 else 1672963)))))

private def factor147 (q : ℕ) : ℕ :=
  (if q < 17589988235263 then (if q < 17038093328401 then (if q < 15049546170367 then (if q < 15010373226487 then 167 else 53) else (if q < 15868692798271 then 37 else (if q < 17038086508801 then 1033 else 203821))) else (if q < 17038135230463 then (if q < 17038126874623 then 113 else 19) else (if q < 17042361024511 then 23 else (if q < 17588825908063 then 23 else 59)))) else (if q < 17592186036223 then (if q < 17590021783423 then (if q < 17590021781503 then 151 else 6947) else (if q < 17590038560767 then 23 else (if q < 17592152489983 then 587 else 67))) else (if q < 19434122992567 then (if q < 19434113466367 then 17 else 71) else (if q < 20063618596717 then 2399 else (if q < 20066029764607 then 19 else 725723)))))

private def factor148 (q : ℕ) : ℕ :=
  (if q < 26384999125021 then (if q < 26289492721663 then (if q < 21154725888007 then (if q < 20066087197567 then 19 else 199) else (if q < 21158283968383 then 17 else (if q < 21229251010621 then 37 else 17))) else (if q < 26319358651903 then (if q < 26290555019263 then 23 else 599) else (if q < 26319542288383 then 17 else (if q < 26319559589887 then 1235327 else 83)))) else (if q < 30020727918463 then (if q < 28274612762623 then (if q < 26388226899967 then 1097 else 101) else (if q < 28310276931583 then 29 else (if q < 29075268842533 then 23 else 53))) else (if q < 35177929637887 then (if q < 34067750338591 then 131 else 1430089) else (if q < 35180043567103 then 559201 else (if q < 35184103653343 then 149 else 17)))))

private def factor149 (q : ℕ) : ℕ :=
  (if q < 52638984175681 then (if q < 51114340794367 then (if q < 40132174395007 then (if q < 40127237189023 then 31 else 326023) else (if q < 40132174413823 then 23 else (if q < 50981295259903 then 59 else 101))) else (if q < 52574694144991 then (if q < 51114405691343 then 41 else 23) else (if q < 52632643305343 then 2663 else (if q < 52638717575167 then 29 else 48751)))) else (if q < 56549138042911 then (if q < 52767934644223 then (if q < 52639119155263 then 51151 else 17) else (if q < 52767966101503 then 19 else (if q < 52776558108671 then 225263 else 2715617))) else (if q < 60198184681471 then (if q < 60198089293567 then 59 else 53) else (if q < 68169450389503 then 46141 else (if q < 70355859243013 then 6967 else 53)))))

private def factor150 (q : ℕ) : ℕ :=
  (if q < 140736412516351 then (if q < 105138724241413 then (if q < 84834143698943 then (if q < 70368207306751 then 17 else 37) else (if q < 84917004042487 then 227 else (if q < 102237467640577 then 73 else 181))) else (if q < 105553116217343 then (if q < 105265286610943 then 31 else 47) else (if q < 120396178587647 then 853 else (if q < 136305081843583 then 221453 else 17)))) else (if q < 169668287397887 then (if q < 140737488355327 then (if q < 140737211531263 then 31 else 17) else (if q < 157897929916031 then 2351 else (if q < 157916152724983 then 4324081 else 4110269))) else (if q < 210528967001083 then (if q < 210298776579967 then 181 else 2311) else (if q < 210556476719101 then 7859191 else (if q < 211106232434687 then 2445721 else 41)))))

private def factor151 (q : ℕ) : ℕ :=
  (if q < 481584714350591 then (if q < 338452885798903 then (if q < 226222657242103 then (if q < 226196552171647 then 37 else 4127) else (if q < 272610163687423 then 3691 else (if q < 281474976579583 then 61 else 19))) else (if q < 421112953438207 then (if q < 408915245530751 then 509 else 37) else (if q < 422209243840127 then 347 else (if q < 422212465065983 then 29 else 23)))) else (if q < 842225906876407 then (if q < 562949953421311 then (if q < 562880697073663 then 19 else 308813) else (if q < 678673149591551 then 127 else (if q < 842225906484223 then 1759 else 29))) else (if q < 2180881309497343 then (if q < 963169428697087 then 37 else 349) else (if q < 8257166349203143 then 64763 else (if q < 9007199254740991 then 15643 else 6361)))))

private def factor152 (q : ℕ) : ℕ :=
  (if q < 72057594004373503 then (if q < 34894100951957503 then 17 else (if q < 36028797018963967 then 17 else 23)) else (if q < 115826884143022111 then (if q < 80843740117006303 then 31 else 73) else (if q < 144114088564097023 then 46810721 else 19)))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 9627500053 then (if q < 291433663 then (if q < 26127391 then (if q < 3145343 then (if q < 391927 then (if q < 78943 then (if q < 23783 then factor0 q else factor1 q) else (if q < 195847 then factor2 q else factor3 q)) else (if q < 1176563 then (if q < 632783 then factor4 q else factor5 q) else (if q < 1566973 then factor6 q else (if q < 2352127 then factor7 q else factor8 q)))) else (if q < 12186617 then (if q < 6093847 then (if q < 5043343 then factor9 q else factor10 q) else (if q < 7698871 then factor11 q else (if q < 10125263 then factor12 q else factor13 q))) else (if q < 18801967 then (if q < 14352287 then factor14 q else factor15 q) else (if q < 20246503 then factor16 q else (if q < 24363007 then factor17 q else factor18 q))))) else (if q < 97499707 then (if q < 50323423 then (if q < 39232607 then (if q < 33550207 then factor19 q else factor20 q) else (if q < 48572287 then factor21 q else factor22 q)) else (if q < 67108333 then (if q < 57402523 then factor23 q else factor24 q) else (if q < 78435523 then factor25 q else (if q < 92392303 then factor26 q else factor27 q)))) else (if q < 184562407 then (if q < 121037977 then (if q < 100663007 then factor28 q else factor29 q) else (if q < 134217463 then factor30 q else (if q < 153091657 then factor31 q else factor32 q))) else (if q < 201269251 then (if q < 194305021 then factor33 q else factor34 q) else (if q < 222425743 then factor35 q else (if q < 242112853 then factor36 q else factor37 q)))))) else (if q < 1610607871 then (if q < 777124801 then (if q < 401339401 then (if q < 343167743 then (if q < 313385231 then factor38 q else factor39 q) else (if q < 389922383 then factor40 q else factor41 q)) else (if q < 459276287 then (if q < 418512823 then factor42 q else factor43 q) else (if q < 593227903 then factor44 q else (if q < 647233151 then factor45 q else factor46 q)))) else (if q < 1073604607 then (if q < 805206911 then (if q < 780135871 then factor47 q else factor48 q) else (if q < 915001783 then factor49 q else (if q < 954660127 then factor50 q else factor51 q))) else (if q < 1295603233 then (if q < 1224381463 then factor52 q else factor53 q) else (if q < 1554081943 then factor54 q else (if q < 1560281081 then factor55 q else factor56 q))))) else (if q < 3674185727 then (if q < 2449454263 then (if q < 1970911231 then (if q < 1836534823 then factor57 q else factor58 q) else (if q < 2372310781 then factor59 q else factor60 q)) else (if q < 3119775583 then (if q < 2952683683 then factor61 q else factor62 q) else (if q < 3220635647 then factor63 q else (if q < 3456099697 then factor64 q else factor65 q)))) else (if q < 6240100351 then (if q < 4745271121 then (if q < 4160225791 then factor66 q else factor67 q) else (if q < 4897824823 then factor68 q else (if q < 5891378137 then factor69 q else factor70 q))) else (if q < 6911688703 then (if q < 6425673343 then factor71 q else factor72 q) else (if q < 7744613311 then factor73 q else (if q < 8321483263 then factor74 q else factor75 q))))))) else (if q < 175902702671 then (if q < 38500564573 then (if q < 18974194177 then (if q < 12837197311 then (if q < 10993926143 then (if q < 10042238341 then factor76 q else factor77 q) else (if q < 12477530111 then factor78 q else factor79 q)) else (if q < 13824425983 then (if q < 12884800507 then factor80 q else factor81 q) else (if q < 14696799167 then factor82 q else (if q < 16638772231 then factor83 q else factor84 q)))) else (if q < 25677333181 then (if q < 20711460863 then (if q < 19276874047 then factor85 q else factor86 q) else (if q < 23647944703 then factor87 q else (if q < 24958204927 then factor88 q else factor89 q))) else (if q < 28363180423 then (if q < 25769606783 then factor90 q else factor91 q) else (if q < 29393682431 then factor92 q else (if q < 33277607863 then factor93 q else factor94 q))))) else (if q < 77098377791 then (if q < 51533238271 then (if q < 41473225207 then (if q < 40123046143 then factor95 q else factor96 q) else (if q < 49916409343 then factor97 q else factor98 q)) else (if q < 61971629347 then (if q < 55290900991 then factor99 q else factor100 q) else (if q < 66554691583 then factor101 q else (if q < 68710694911 then factor102 q else factor103 q)))) else (if q < 117560264923 then (if q < 99459092737 then (if q < 82845892567 then factor104 q else factor105 q) else (if q < 102697186687 then factor106 q else (if q < 103078426943 then factor107 q else factor108 q))) else (if q < 137421651967 then (if q < 126134386687 then factor109 q else factor110 q) else (if q < 154197197183 then factor111 q else (if q < 165271309183 then factor112 q else factor113 q)))))) else (if q < 1064740064263 then (if q < 397934338687 then (if q < 234224973823 then (if q < 205619462143 then (if q < 199665647231 then factor114 q else factor115 q) else (if q < 214221897991 then factor116 q else factor117 q)) else (if q < 266286923767 then (if q < 252237978847 then factor118 q else factor119 q) else (if q < 308431456511 then factor120 q else (if q < 330520375111 then factor121 q else factor122 q)))) else (if q < 549754732543 then (if q < 428394778621 then (if q < 411192915967 then factor123 q else factor124 q) else (if q < 468500082103 then factor125 q else (if q < 532370413621 then factor126 q else factor127 q))) else (if q < 755968320703 then (if q < 627060431743 then factor128 q else factor129 q) else (if q < 824532271007 then factor130 q else (if q < 884654415871 then factor131 q else factor132 q))))) else (if q < 5307309588733 then (if q < 2198616277783 then (if q < 1327143206911 then (if q < 1233574047743 then factor133 q else factor134 q) else (if q < 1648995762703 then factor135 q else (if q < 1880888295277 then factor136 q else factor137 q))) else (if q < 3297986479621 then (if q < 2508260899687 then factor138 q else factor139 q) else (if q < 3752189385991 then factor140 q else (if q < 4398012882943 then factor141 q else factor142 q)))) else (if q < 20066029788031 then (if q < 8519000520703 then (if q < 6597019435007 then factor143 q else factor144 q) else (if q < 10604267962367 then factor145 q else (if q < 15010330859071 then factor146 q else factor147 q))) else (if q < 70368206258143 then (if q < 39479339383807 then factor148 q else factor149 q) else (if q < 211106232532991 then factor150 q else (if q < 20547614478958591 then factor151 q else factor152 q))))))))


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

private def state0 : State := ⟨1048573,[103,8191,9343,98047,131071,190207,1048573],0,913893941540349726545858663672887499613784481940283009039073280,457156116709706334723729981102096672443626280785819186582288385⟩
private def state1 : State := ⟨524287,[103,8191,9343,98047,131071,190207,524287],0,871558842332872764865291971451597597893696088154277150720,435979294440831811160243474800606798423787643574476156245⟩
private def state2 : State := ⟨210943,[743,8191,9343,98047,131071,210943],0,1843593607891712107212997437745671691135713458257920,922221828097825531457229564661836509215896827443115⟩
private def pick2 (s : State) : Option Offer :=
  if s.den=19151057474217680320166999206112561848375167747879641533191851574057382702179713481335 then some ⟨2147483647,23298512609,23298512609,29210651566614645727522425759,[(743,218383952803966281081812467430),(9343,29210651566614645727522425759),(98047,29210651566614645727522425759),(210943,29210651566614645727522425759),(1048447,79237910696394224121581550991),(1048573,29210651566614645727522425759),(536866807,29210651566614645727522425759)]⟩ else 
  if s.den=41126465084542471012404467998145586655081769842422706144233929038203367783992283764152722906505 then some ⟨2147483647,200092561981,200092561981,3401249537234175991680283242,[(743,218383952803966281081812467430),(9343,21582313216727005706540366098),(98047,3401249537234175991680283242),(210943,21582313216727005706540366098),(1048447,79237910696394224121581550991),(536866807,3401249537234175991680283242),(2147477503,3401249537234175991680283242)]⟩ else 
  if s.den=41126582748639592605832355104188709010661766259453349116751508968939438792551605956312352228745 then some ⟨2147483647,222324794485,222324794485,3061128361406374098089382588,[(743,218383952803966281081812467430),(9343,21582313216727005706540366098),(98047,3061128361406374098089382588),(210943,21582313216727005706540366098),(1048447,79237910696394224121581550991),(1048573,3061128361406374098089382588),(536866807,3061128361406374098089382588),(2147483647,3061128361406374098089382588)]⟩ else none
private def state3 : State := ⟨98047,[103,743,8191,9343,98047],0,66678848366848477287669980328699038269440,33355209002782441245043740265891084246955⟩
private def pick3 (s : State) : Option Offer :=
  if s.den=831566097272737663074315164786856813965991229182635 then some ⟨524287,19298553,19298553,35265065408887232474204113379047,[(103,54884475446127635757638224009268),(8191,649117583396643152748686355676436),(9343,44200379407886658205859303204826),(98047,35265065408887232474204113379047),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396)]⟩ else none
private def state4 : State := ⟨524221,[383,9343,131071,190207,210943,524221],0,491425152065160112658330888280070764179683283543667901967892480,245825677742509564745216140374352535567754191774061251168887265⟩
private def state5 : State := ⟨131071,[103,383,743,8191,9343,131071],0,89137259435578121073856475008600280924160,44589845678130869444543209689134907782315⟩
private def pick5 (s : State) : Option Offer :=
  if s.den=9405915816881959993240278281455184852324873045 then some ⟨262111,13682857,524286,49738496415030642133199902247282,[(383,740067324566937334239254173071475),(743,455718452192706980874794516281399),(8191,649117583396643152748686355676436),(9343,49738496415030642133199902247282),(131071,162260592151167408613834878265715),(210943,49738496415030642133199902247282)]⟩ else 
  if s.den=937986682991140827782341522992691259089100501785171640405 then some ⟨524287,10484205,10484205,64913337143052518233547437775543,[(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(9343,64913337143052518233547437775543),(131071,162260592151167408613834878265715),(190207,111813208351344461168567592149396),(210943,64913337143052518233547437775543),(524287,649039583206376793321535588270083)]⟩ else none
private def state6 : State := ⟨524287,[383,8191,23773,240607,524287],0,2594821913156936667993863513130163279186271938805760,1298005725264404084204878836256587473163320317196945⟩
private def state7 : State := ⟨262111,[73,103,383,23773,262111],0,5391560468552823997691803251477575833516769280,2697022117485174147378674242349401221593356655⟩
private def state8 : State := ⟨524287,[73,103,383,8191,23773,524287],0,10784437396748805808592663224540178544297246720,5394713060153711588627424955452615564648245135⟩
private def state9 : State := ⟨23773,[73,103,383,8191,23773],0,20569681924340831391511274766044957245440,10289618205589136462714934674048022485105⟩
private def pick9 (s : State) : Option Offer :=
  if s.den=10289618205589136462714934674048022485105 then some ⟨524287,3865843,3865843,176045621573839632630385976580926,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(23773,223653534586553712468640287873886)]⟩ else none
private def state10 : State := ⟨8191,[73,103,383,743,8191],0,72780749108348906100495608709120,36411872017171416028660351309355⟩
private def pick10 (s : State) : Option Offer :=
  if s.den=596462875513284965965485214798544255 then some ⟨98047,773681,131070,879645142948937516788895184014519,[(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(383,879645142948937516788895184014519),(743,3578040302839431600090161271797612),(16381,879645142948937516788895184014519)]⟩ else 
  if s.den=56731188652032713805767433755190693439835 then some ⟨149503,767825,524286,886353965867062060921107302918682,[(73,1414272158304192179178302317613727),(103,3226312132443405897956543575312344),(383,886353965867062060921107302918682),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(131071,886353965867062060921107302918682)]⟩ else 
  if s.den=71761990195252649275890763643026946100395 then some ⟨210943,2585241,524286,263250015701389900178261606892177,[(383,683178730790376153112670778518617),(743,512607045969268162001377910834256),(8191,2596485192636209709384415760037910),(9343,263250015701389900178261606892177),(210943,263250015701389900178261606892177)]⟩ else 
  if s.den=5562322853765851490514079577395181919695502245 then some ⟨210943,2033197,524286,334726410594682623930071318649170,[(73,1414272158304192179178302317613727),(103,1414272158304192179178302317613727),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(98047,334726410594682623930071318649170),(131071,334726410594682623930071318649170)]⟩ else 
  if s.den=6344530472847205677734406841019843310421349285 then some ⟨149503,1727433,524286,393974605001685696016429705154143,[(103,3226312132443405897956543575312344),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(98047,393974605001685696016429705154143),(149503,393974605001685696016429705154143)]⟩ else 
  if s.den=8481482897044846812103648648702274241335652005 then some ⟨149503,1829213,524286,372053300431320424098641992410691,[(103,3226312132443405897956543575312344),(383,433821700522497891289554474576538),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(131071,372053300431320424098641992410691),(149503,372053300431320424098641992410691)]⟩ else 
  if s.den=831583953606556095386326439059311882540236672134235 then some ⟨210943,2581801,524286,263600770873462721149596430888181,[(103,263600770873462721149596430888181),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(98047,263600770873462721149596430888181),(131071,263600770873462721149596430888181),(149503,263600770873462721149596430888181)]⟩ else 
  if s.den=1173333069741930010963511488294471859686328330067035 then some ⟨210943,2393685,524286,284316747542753924149062727494862,[(73,284316747542753924149062727494862),(8191,2596485192636209709384415760037910),(11887,1789161248013515168769156308299385),(98047,284316747542753924149062727494862),(131071,284316747542753924149062727494862),(210943,284316747542753924149062727494862)]⟩ else none
private def state11 : State := ⟨743,[73,103,383,743],0,8884368787640247326720655360,4445351241261313152076712405⟩
private def state12 : State := ⟨4632871,[383,823,131071,4632871],1,188106993051521218000855738789321874023624212480,94096523532066256132063567358060086273115246455⟩
private def state13 : State := ⟨131071,[73,383,823,7933,131071],1,40602674334952750259635003684393152675840,20310628880464458460437073978114237645105⟩
private def state14 : State := ⟨524287,[73,383,823,7933,524287],1,162410697339811001038540014737572610703360,81242980398807284089136210181989756027185⟩
private def state15 : State := ⟨7933,[73,383,823,7933],1,309773821525213243558006314730782720,154958983150082462638089844268482255⟩
private def state16 : State := ⟨1048447,[73,823,3967,98047,1048447],1,32879718889909278029571737900335052398987837440,16447391143154305085903245881181347934969952965⟩
private def state17 : State := ⟨1048447,[383,3967,120157,524287,1048447],1,21125741684964429692870682108676460822900065299333120,10567709754608253958095551753172868431018406657225105⟩
private def pick17 (s : State) : Option Offer :=
  if s.den=22159356610469765466952855802365915602923479790688722098765 then some ⟨12581357,167928425,167928425,16199343388684777575294118593285,[(383,27113823876025832013497743207530),(3967,13961306873977247981798345917150),(120157,13300463497717435593864060617903),(524287,40564901414425672137713545389419),(2096893,4052707180704380017419619191114)]⟩ else 
  if s.den=348766475263931751652465667048420308029123083112868322131610910745 then some ⟨16248823,631320181,631320181,9757691202031501985784595821470,[(383,27113823876025832013497743207530),(120157,19742115684370711183373583389718),(524287,40564901414425672137713545389419),(1048447,1078002500670696802779300373520),(16248823,1078002500670696802779300373520)]⟩ else none
private def state18 : State := ⟨524287,[383,3967,8191,120157,524287],1,20149536920252057987492638746677432569760317440,10079393383364398923451115557746713406608447215⟩
private def state19 : State := ⟨1048573,[73,383,823,8191,126943,786431,1048573],0,17554352662158912963945107436832407918828221113928578498560,8781189948036922202558396443035473609655438325564585665455⟩
private def state20 : State := ⟨1048573,[73,383,823,126943,1048447,1048573],1,23402946395791610691353251141779663617044589704457842851840,11706827754055304244753504217803231560839304841903756524335⟩
private def pick20 (s : State) : Option Offer :=
  if s.den=11706827754055304244753504217803231560839304841903756524335 then some ⟨10113023,206171413,206171413,9855958559621277734459024132695,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,6399943699250851446007103985339),(126943,41884252283159413405867694223424),(1048447,3300965560350876224177350983493),(1048573,3300965560350876224177350983493)]⟩ else none
private def state21 : State := ⟨1685503,[73,126943,524287,1048447,1568767,1685503],1,59014667205313432454541763224991951284009177480728179069440491520,29520827883678512913146937434775078952409494671833916584658602395⟩
private def state22 : State := ⟨2096893,[73,823,126943,524287,1568767,2096893],1,73418693503437846859653786675027927964413694778697668069393694720,36726138929144764487507539932244451436606640576080752658971553745⟩
private def state23 : State := ⟨2096893,[73,383,126943,524287,1685503,2096893],1,78881964429933874628583637641707551846883121152569426659413852160,39459025682902743350661647700657790245303988744603779177503434705⟩
private def pick23 (s : State) : Option Offer :=
  if s.den=39459025682902743350661647700657790245303988744603779177503434705 then some ⟨16777183,309397789,309397789,7774822600390749482262476239689,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(126943,6186593681685439303401635519456),(524287,2199643171470358913672615853320),(1685503,4205994384328783357759045358046),(2096893,2199643171470358913672615853320)]⟩ else none
private def state24 : State := ⟨1048447,[73,383,823,126943,524287,1048447],1,22318831475691377710446044954175540893675210051420160,11164532897619244673240207613397666696395296123306395⟩
private def pick24 (s : State) : Option Offer :=
  if s.den=18817853692535929754480389653004607409774360801721298691685 then some ⟨7157503,50732391,50732391,33647960897217849102915945889117,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(126943,41884252283159413405867694223424),(524287,40564901414425672137713545389419),(1048447,13414797142951076895365511451324),(1685503,33647960897217849102915945889117)]⟩ else 
  if s.den=23410830881287510820604678663080273512004421673888316530735 then some ⟨7157503,43583307,43583307,39363588894951835842468782823352,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,27932292973185791755567611724543),(126943,41884252283159413405867694223424),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841)]⟩ else none
private def state25 : State := ⟨1048573,[73,383,823,8191,126943,1048573],1,22321513700051514897594588517293812966446204012462080,11165874626047195752149135071017639957803594117684305⟩
private def state26 : State := ⟨524287,[73,383,823,8191,126943,524287],1,21287494921723707528123516811683117230110801920,10648638317072054832757600158517947684904717285⟩
private def pick26 (s : State) : Option Offer :=
  if s.den=14115108820259606611250513678995758879443844409549059372005 then some ⟨16248703,91876425,91876425,7407392416954370252507639635125,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(8191,7407392416954370252507639635125),(126943,7407392416954370252507639635125),(524287,40564901414425672137713545389419),(786431,7407392416954370252507639635125),(1685503,7407392416954370252507639635125)]⟩ else 
  if s.den=229352211033078730723046055367439424291695832988973029665075759515 then some ⟨16248703,217992029,217992029,3121970729681482651490661683156,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(8191,3121970729681482651490661683156),(524287,40564901414425672137713545389419),(786431,3121970729681482651490661683156),(1685503,3121970729681482651490661683156),(16248703,3121970729681482651490661683156)]⟩ else none
private def state27 : State := ⟨126943,[73,383,823,8191,126943],1,40602674334952750259635003684393152675840,20310704474976596468647134410195079574555⟩
private def pick27 (s : State) : Option Offer :=
  if s.den=5323659060640590676993569047390642502366185605 then some ⟨10113023,183448397,183448397,9696950703797473057904059701093,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,6445374515200509925022808108654),(126943,41884252283159413405867694223424),(262111,3709842903897802535318688093326)]⟩ else none
private def state28 : State := ⟨984333751,[383,131071,262111,519962623,984333751],1,9479459659470875539160845828321140270429172857708726533216420946247680,4741897062224010630687560885939085072312877872205417340462574576302515⟩
private def state29 : State := ⟨519962623,[73,383,131071,262111,1685503,519962623],1,9630330810266552293495718541937328864884004158082274652323840,4817367135289878555314884134191478183209099239964410547233765⟩
private def state30 : State := ⟨1685503,[73,383,3967,131071,262111,1685503],1,18521198189557856169092104862401280721446632591196160,9264833513407902312460801887660833234947926708886555⟩
private def state31 : State := ⟨25100287,[73,823,131071,262111,16248823,25100287],1,9102739034379839656646198277002644838153469958128755064738592849920,4553450633699421939801994071930225472933570370424180260743327693555⟩
private def state32 : State := ⟨16248823,[73,383,823,131071,262111,16248823],1,362654764534169474734560745956486429086131201288557129891840,181410301551509030147822376370844902009828428273516564202765⟩
private def state33 : State := ⟨25100287,[73,823,131071,262111,2031103,25100287],1,560209097863318579648976336810752878987025150751140825006080,280232644155174928042603090201070285086714919008237104973285⟩
private def state34 : State := ⟨6529681,[73,383,262111,4194271,6529681],1,300945541771041697421259242298666866218855693102837043036160,150541605085849522421332968508245778683235446735558564811435⟩
private def state35 : State := ⟨262111,[73,383,823,3967,131071,262111],1,10988522239969680385862095172957928739087319040,5496776637839210201619814315169319327789939685⟩
private def pick35 (s : State) : Option Offer :=
  if s.den=23054970845566502011558140207499536146288838112544635 then some ⟨10113023,100404911,100404911,14320627171676121635864798184862,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,7496842249715999997254348155484),(3967,13601986576278374327731893649437),(262111,6778201654318252689121443620059),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=233155450425543482872433737755667581536750384475440482281605 then some ⟨10113023,246470621,246470621,2761240796491833916898149150457,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,2761240796491833916898149150457),(262111,2761240796491833916898149150457),(4194271,20282570392060316055143472046468),(10113023,2761240796491833916898149150457)]⟩ else none
private def state36 : State := ⟨316031,[73,383,3967,8191,131071,316031],0,13249010577699983334241735066308448812993085440,6627542596964505263907701461736726640548402885⟩
private def state37 : State := ⟨11535151,[383,3967,131071,524287,1048447,11535151],0,191644545671863319475448683797358964439146037801962468410057031680,95866094723162295864348091017527079285380595660064072567316467055⟩
private def state38 : State := ⟨720947,[383,3967,8191,131071,524287,720947],0,15846240619267666467219810874827026650701745964974080,7926751995487742279203151140253053594393231433946815⟩
private def pick38 (s : State) : Option Offer :=
  if s.den=16100049758291139806516357890421397914732875545183677786945 then some ⟨4194271,102337525,102337525,6650197313662578090751649650151,[(383,27113823876025832013497743207530),(8191,6650197313662578090751649650151),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(720947,58999209706148331571479279841488),(2031103,41883942961642199473090985602744)]⟩ else 
  if s.den=778945351433944955537081426617479226521650482379462098139998459082231345 then some ⟨16777183,213141689,213141689,3193015580550630463131730249466,[(383,27113823876025832013497743207530),(8191,3193015580550630463131730249466),(524287,3193015580550630463131730249466),(2031103,3193015580550630463131730249466),(4194271,20282570392060316055143472046468),(11535151,29499604853074165785739639920744)]⟩ else 
  if s.den=1097250061323251665649188817527825050398317660171808628069581766367854185 then some ⟨16248823,196669917,196669917,3460441455527115145560107267771,[(383,27113823876025832013497743207530),(8191,3460441455527115145560107267771),(524287,40564901414425672137713545389419),(720947,3460441455527115145560107267771),(4194271,20282570392060316055143472046468),(16248823,3460441455527115145560107267771)]⟩ else none
private def state39 : State := ⟨33554167,[73,383,823,3967,524287,786431,1048447,33554167],0,2550547658193202888965942988829308022715887867944958995190120730863861760,1275856959001539674730075582181793156444266692285547829042962264029054605⟩
private def state40 : State := ⟨4194271,[73,383,823,3967,524287,786431,1048447,4194271],0,76012841629487069653044086470250373149347284305930607344819896320,38023800710103745824775670401288554010125380024649332795028476315⟩
private def pick40 (s : State) : Option Offer :=
  if s.den=224390991374583379472883436795086676294026259849870313782709584814423747909963444790004655 then some ⟨38553993343,512159463699,512159463699,1328814133251767814712355540,[(383,1328814133251767814712355540),(823,2053709537702184219892954290),(524287,1328814133251767814712355540),(786431,2053709537702184219892954290),(1048447,4952369417443509103303116746),(4194271,4951799117043592163441359179),(74135293,4482439948684175983338174110),(2147483647,1328814133251767814712355540)]⟩ else none
private def state41 : State := ⟨16777183,[73,383,131071,786431,1048447,6529681,16777183],0,1985370095428129221102792784162336147472425899011007393553282145483489280,993139016563862045450525930498318462166278313926377148212025610605563595⟩
private def state42 : State := ⟨2147477503,[73,823,3967,8191,786431,4194271,25100287,2147477503],0,4097759683920227382334549934680671932327456014373703233288436092747493035810488320,2049816688559964230231382833978489170167958455218454836753821612606313181170607185⟩
private def state43 : State := ⟨492167167,[3967,786431,1048573,33554167,200777791,492167167],0,252065811633887676257379820481800885407716295950366611333250189336564674234175376882401280,126090534575205276240185875414637184434771930387849328953903009863997247786156193457485415⟩
private def state44 : State := ⟨519962623,[73,823,786431,1048573,33554167,200777791,519962623],0,266301389770570725002220608958552336067487287347686705080711330374514106476332487582679040,133211578279044213847947776224060803739146592302528673985400686219442351024749924933228135⟩
private def state45 : State := ⟨519962623,[383,823,8191,1048573,33554167,459275701,519962623],0,139886145836557281001619185860235163550647277079586200648895725048021941375851307522160186600980480,69975054405105797682240366150089374893304945863708119249586370399109083907648242502703979914716735⟩
private def pick45 (s : State) : Option Offer :=
  if s.den=150269855106165748857480728945799654022705396560946090246927972487511888934613930412045213535418047030112705 then some ⟨2147483647,14990826249,14990826249,45398747376401329066378215406,[(383,105926296598577202409333514664),(823,45398747376401329066378215406),(8191,105926296598577202409333514664),(33554167,45398747376401329066378215406),(459275701,185227721804819685675137804160),(519962623,163609051897441633684896732047),(2147477503,45398747376401329066378215406)]⟩ else none
private def state46 : State := ⟨33554167,[73,383,823,3967,8191,786431,1048573,33554167],0,2550854176976139518692939185890671574185166460561246178563443924014202880,1276010288618424642686506369358784369102333316161841031299689989174214695⟩
private def pick46 (s : State) : Option Offer :=
  if s.den=256194527042079741658561054347286812073695136164679040757513615011212740621838745 then some ⟨1073733343,5676675385,2147483646,119887907566494913629229693018,[(73,119887907566494913629229693018),(823,119887907566494913629229693018),(3967,119887907566494913629229693018),(786431,119887907566494913629229693018),(1048573,316913557049165736464488099147),(33554167,119887907566494913629229693018),(200777791,423705188768417683497414675373)]⟩ else 
  if s.den=628010368812182400394005108934768509504977721305088613879126749950133915887919065 then some ⟨519962623,3874909041,2147483646,175633731434956004926451953551,[(383,175633731434956004926451953551),(3967,175633731434956004926451953551),(8191,175633731434956004926451953551),(786431,175633731434956004926451953551),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(492167167,691395912666263607400772052787)]⟩ else 
  if s.den=134577085563140175331872587599607856608002659959864305957211794431441438258242347744106945 then some ⟨1073733343,7515114039,2147483646,90559468600217861168606707668,[(383,105926296598577202409333514664),(823,90559468600217861168606707668),(3967,90559468600217861168606707668),(8191,105926296598577202409333514664),(1048573,316913557049165736464488099147),(33554167,90559468600217861168606707668),(459275701,185227721804819685675137804160)]⟩ else 
  if s.den=275084605979196182683623125453916951707701440916941024954598346214004438472078814475774535 then some ⟨1073733343,13307678621,2147483646,51140755140263236368003451116,[(73,118979818912002650071847939233),(823,118979818912002650071847939233),(3967,118979818912002650071847939233),(786431,51140755140263236368003451116),(1048573,316913557049165736464488099147),(200777791,423705188768417683497414675373),(1073733343,51140755140263236368003451116)]⟩ else 
  if s.den=321426421679843538331006725763783584052370955357088578645017859357439544606915574944327936336125835 then some ⟨984334333,11336064573,2147483646,60035361430706004053277124436,[(383,105926296598577202409333514664),(8191,105926296598577202409333514664),(786431,60035361430706004053277124436),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(519962623,163609051897441633684896732047),(984334333,60035361430706004053277124436)]⟩ else none
private def state47 : State := ⟨4194271,[73,383,823,3967,8191,786431,1048573,4194271],0,76021976672946845789558518807281157267412097971293646099746652160,38028370324866793524825288297539449246417987851161408098722581585⟩
private def state48 : State := ⟨1685503,[73,3967,8191,131071,524287,786431,1568767,1685503],0,45705871151180172141904505786762886581663790822717671870394531840,22863385077097921001232353557850089833155850214783428285279351995⟩
private def state49 : State := ⟨16248823,[73,823,8191,131071,524287,786431,1568767,16248823],0,894944904239806593372740446277726509706668138026831866383377008594780160,447677076476570774439535003830371975226063913465728806565066756146603885⟩
private def state50 : State := ⟨2031103,[73,823,8191,131071,524287,786431,1568767,2031103],0,55077518486249010597489421159200598745279543801251823909433507840,27551354118176484194549660848073240457235820309306637567845175995⟩
private def state51 : State := ⟨16777183,[73,383,8191,131071,786431,1685503,16248823,16777183],0,16131933857944706822447720004357738195022006165272788376197836939668855529144320,8069655284477567404381276878066338948038766034793195255540774472174556175012595⟩
private def state52 : State := ⟨2031103,[73,383,8191,131071,524287,786431,1685503,2031103],0,59175976128176156294691636571830408312487029436593017072407019520,29601521462555509288100805924914274083017010708918064658751584955⟩
private def state53 : State := ⟨786431,[73,383,823,3967,8191,131071,524287,786431],0,17285561098292677800824206885811415279555079537950720,8646743101175843228941951841647651202227436121975995⟩
private def pick53 (s : State) : Option Offer :=
  if s.den=9065651864198509305854502582519954960021748719777366029765 then some ⟨16777183,143148193,143148193,4754267026213016373365951010388,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,4754267026213016373365951010388),(3967,4754267026213016373365951010388),(131071,10141282475904666512092000695347),(524287,4754267026213016373365951010388),(786431,4754267026213016373365951010388),(1048447,4754267026213016373365951010388)]⟩ else 
  if s.den=9066741353829257462101349268452002564073229376728735005135 then some ⟨7157503,143089505,143089505,4756216983501878260930102559678,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,4756216983501878260930102559678),(3967,4756216983501878260930102559678),(8191,4756216983501878260930102559678),(131071,10141282475904666512092000695347),(786431,4756216983501878260930102559678),(1048573,4756216983501878260930102559678)]⟩ else 
  if s.den=56894133674460724315388240062128310738456366459276491668971762715 then some ⟨6529681,223864917,223864917,3040068729670030998768552979043,[(73,17781839485836183171706410193153),(823,3040068729670030998768552979043),(3967,3040068729670030998768552979043),(8191,3040068729670030998768552979043),(524287,40564901414425672137713545389419),(786431,3040068729670030998768552979043),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=61127772952072917275643753845814868705550550869702068272424721435 then some ⟨7157503,199249377,199249377,3415642970075017734819563400008,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,3415642970075017734819563400008),(8191,3415642970075017734819563400008),(524287,40564901414425672137713545389419),(786431,3415642970075017734819563400008),(1685503,3415642970075017734819563400008),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=73661573445003751697452840705413231108132017874251472690542033435 then some ⟨7157503,159217229,159217229,4274441516890593083533373231006,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,4274441516890593083533373231006),(8191,4274441516890593083533373231006),(524287,40564901414425672137713545389419),(786431,4274441516890593083533373231006),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=152096100339949538951523961200909885516042562251720589139350851995 then some ⟨16777183,363924265,363924265,1870072427959363816883024315138,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,1870072427959363816883024315138),(3967,1870072427959363816883024315138),(131071,10141282475904666512092000695347),(786431,1870072427959363816883024315138),(1048447,1870072427959363816883024315138),(16777183,1870072427959363816883024315138)]⟩ else none
private def state54 : State := ⟨402650111,[73,383,3967,1048447,1048573,1685503,402650111],0,16399322143802642118676843522368386764895282014700765697026861866061660160,8203410358023080456232937287295082880430581647565091646887408433155968335⟩
private def state55 : State := ⟨2147483647,[383,131071,1048447,1685503,519962623,612366631,2147483647],1,27849126833854051221763360236277719827065984929849423047290155359462276168041098557018603520,13930930386999329217009152314919076356102872266392808346296274741483500844254646715623673335⟩
private def state56 : State := ⟨4159700983,[383,131071,1048447,1685503,612366631,4159700983],1,53944084930384299428926525539714332512543856792908076206988253529308412171472006952423260160,26984375366889897515635699369013918029585431257832345552766492592242305135526549527805328815⟩
private def state57 : State := ⟨2147477503,[383,131071,1048447,519962623,984333751,2147477503],1,44765269113389496704517182319952779390029143140045158476330469826545472019254470578337218560,22392868971412877729089530017804627588831973379621846147069407714032672730270718016493518215⟩
private def pick57 (s : State) : Option Offer :=
  if s.den=48088319925522865408430261912151056587941702663477237644781510039860817111959208823368106648209130105 then some ⟨25699532863,256843643763,256843643763,14103598781406977290327334089,[(383,3548628898927074219096408367),(131071,9903595873011468038156846017),(1048447,4952369417443509103303116746),(519962623,2649723870409896085315993209),(984333751,2649723870409896085315993209),(2147477503,2649723870409896085315993209),(2147483647,2649723870409896085315993209)]⟩ else none
private def state58 : State := ⟨2147483647,[383,131071,1048447,1048573,519962623,984333751,2147483647],1,44765397188218183089242054647913693754921401559277219701896480959208128445098029170263326720,22392933038108229908860778371633100450664745642961568033144377969234920135020948260601222535⟩
private def pick58 (s : State) : Option Offer :=
  if s.den=22392933038108229908860778371633100450664745642961568033144377969234920135020948260601222535 then some ⟨6442432511,386225032189,386225032189,40324741539723866707610935717,[(383,30284169192600900798480398554),(131071,25271830515412380111188550707),(1048447,79237910696394224121581550991),(1048573,6812071522615403454167812365),(519962623,1762093797972269179875400567),(984333751,19890531164420964347710309772),(2147483647,1762093797972269179875400567)]⟩ else none
private def state59 : State := ⟨519962623,[73,383,131071,1048447,1048573,1685503,519962623],1,21177281017900045025096456364398252239705876256117412197901676218490552320,10593482159261220242313343782727669158673299367061658691436363901998520655⟩
private def pick59 (s : State) : Option Offer :=
  if s.den=10593482159261220242313343782727669158673299367061658691436363901998520655 then some ⟨2147483647,38041323345,38041323345,146164490408671080607191744880,[(73,19306619786294350309184702026),(383,60580729924100138843544419342),(131071,26478543538503517193616482478),(1048447,79237910696394224121581550991),(1048573,48949065569127390610951393419),(1685503,116710152316531217272457739849),(519962623,163609051897441633684896732047)]⟩ else 
  if s.den=10427522029977176309953422603004855594443902949525728348023307657455200232787126905 then some ⟨4159700983,33116826605,33116826605,60778352375304316612719450813,[(383,34139637117129496216632593078),(131071,26478543538503517193616482478),(1048447,79237910696394224121581550991),(1048573,44859499908828796785894827394),(519962623,20550421148719751462634117774),(984333751,28808180036569292266442630593)]⟩ else 
  if s.den=22749264615445333570696114450112589493877847717549051253724010235663119845893324465 then some ⟨3873285893,24430261207,24430261207,41207632394206365380113045362,[(73,36304463540989421687607659452),(383,46295309203852550567690990771),(131071,27857448108122347466751308521),(1048447,79237910696394224121581550991),(1685503,32945124917768532654329253930),(519962623,163609051897441633684896732047),(2147477503,27857448108122347466751308521)]⟩ else 
  if s.den=22749329701799720071633283223296790572677158606300362480555010420682933724804228785 then some ⟨3873285893,26873265459,26873265459,56866124673004897485285821517,[(73,26431665133191773208060004297),(383,40509615332851666942065869770),(131071,26478543538503517193616482478),(1048447,79237910696394224121581550991),(1048573,49878419310027054467326432846),(1685503,32368339865663241384552026762),(519962623,163609051897441633684896732047),(2147483647,25324973434292934654062028141)]⟩ else 
  if s.den=48853673742944597465530024188057183246926684588992862487737159832347166070057074395052523855 then some ⟨4159700983,37553801453,37553801453,37496085411423957570820689890,[(73,29814426540690037083485960280),(383,56496893186934342981105045415),(131071,26478543538503517193616482478),(1048447,79237910696394224121581550991),(1685503,28767049452353409337805392573),(519962623,18122392607673270560568759763),(2147477503,18122392607673270560568759763),(2147483647,18122392607673270560568759763)]⟩ else none
private def state60 : State := ⟨1685503,[73,383,3967,131071,1048447,1048573,1685503],1,40728467855989674029140325986966040543148494181222941512622407680,20373545502445125257230929429186430499780941690998544507758519985⟩
private def state61 : State := ⟨492167167,[131071,1048447,1048573,16248823,25100287,492167167],1,9851757767926547177274267326140413535936359025707983313896145628431697990605289165946880,4928131236832616955607304757880459791548956399936471559876212054422353483019885025495495⟩
private def state62 : State := ⟨25100287,[73,823,131071,1048447,1048573,16248823,25100287],1,20017096646167480999614885579162431119209396401078064829176385915347563351900160,10013124741481621336206087794313308574582254488212277597697231303571197960508985⟩
private def state63 : State := ⟨121040251,[73,131071,1048447,1048573,16248823,121040251],0,2920936010160152523061590628112999972678083146518637330709543706686703529025000660008960,1461135803341990743066003055706855002757577156700224039492515423479433049969448277736515⟩
private def state64 : State := ⟨2147483647,[383,823,1048447,1048573,16248823,38273023,536866807,2147483647],1,2361501104148812571657905815170818863878452209331364735685292598926919755399464176540485487147935323914240,1181290447250832906451899939044639672243384813383294617923812060345923564296496898582075922860785722779135⟩
private def state65 : State := ⟨536866807,[383,823,1048447,1048573,16248823,38273023,536866807],1,1099659644136583698754154990972401045206213467443066060396513249225411450210709207011612824698880,550081230607309442506734925113327148070890438488770768238502940435161117805008784116750912264705⟩
private def state66 : State := ⟨67108351,[383,823,1048447,1048573,16248823,38273023,67108351],1,2048291359700865877992880109236332310576021804356111470382637716029953280722672665231360,1024613970234351706729253844731226134587401374748748004155345257609046256057712996431815⟩
private def state67 : State := ⟨16248823,[73,383,823,131071,1048447,1048573,16248823],1,797484739863043842350131025554863399145435956793725427739171196575416320,398924711158944968884462866672134409243298870973558095080635185708083655⟩
private def state68 : State := ⟨536866807,[823,1048447,1048573,2031103,38273023,50200573,536866807],1,85275395109356414327841930887878781455478410756647952015025586234438272286779607237869370854824413757440,42657193628971665668251523302176599095004601234593047573943150998863487212101646993651913744909168224085⟩
private def state69 : State := ⟨25100287,[73,823,131071,1048447,1048573,2031103,25100287],1,1231910484485983785633648661537747662182161392176939379069918285492387840,616236926298084565030100198292104515790605540365125375400866346046799695⟩
private def state70 : State := ⟨2031103,[73,383,823,131071,1048447,1048573,2031103],1,49079535839827167944592853338485505113812295387883174052421959680,24550991241577618814880491139089545700836231090310854828108791985⟩
private def state71 : State := ⟨12581357,[73,383,823,3967,131071,1048573,12581357],0,637488394272221085331098418334393495895612939179455412021203232977059840,318889955138240728579436474860340858802451724335488539706742180449113495⟩
private def state72 : State := ⟨25100287,[73,823,131071,1048573,2096893,24373247,25100287],0,30998228441469029810309808917838406156125613563449653468025246800071301288427520,15506201763325466907601318508069366030130520910167605002608315858609542214948115⟩
private def state73 : State := ⟨25100287,[73,823,3967,131071,1048573,2096893,25100287],1,1271813606519288270907094898383605096707899314996903714598286071682826240,636197621241251397796991041368815818020903038079727539076279654434616045⟩
private def pick73 (s : State) : Option Offer :=
  if s.den=5889756084151070628617821462544171668019138789159369529847282522445686778056196123772942760381950038485 then some ⟨1204813751,6796719153,2147483646,158250581020636222302569435034,[(823,128677624482691427609132396935),(1048573,316913557049165736464488099147),(2096893,105650598020524586450775456189),(50200573,124185078962911279109849792436),(67108351,100131360222745535433594105263),(74135293,100131360222745535433594105263)]⟩ else none
private def state74 : State := ⟨2096893,[73,383,823,3967,131071,1048573,2096893],1,50669283416958732541518842269204444853696472128005213111430676480,25346228959105184645776800933344539766453787483773693068779638035⟩
private def pick74 (s : State) : Option Offer :=
  if s.den=25346228959105184645776800933344539766453787483773693068779638035 then some ⟨39178091,332157585,332157585,6087362908051343831557003731943,[(73,3939937629034194931160834922080),(383,3350092112142222059088820743816),(823,4722479512529625623207836349474),(3967,4260059059908041195716219097094),(131071,10141282475904666512092000695347),(1048573,2048921248755698073029851824289),(2096893,2048921248755698073029851824289)]⟩ else none
private def state75 : State := ⟨6291437,[73,383,823,3967,1048447,4194271,6291437],0,637638890885662680654693412281296366518061531891975115055665383598981120,318965288574440919157181173161755185313070036345929788123655565380490365⟩
private def pick75 (s : State) : Option Offer :=
  if s.den=8006120286256287935389045557356752575096242763383268963752946180197572362234755 then some ⟨33554167,224839929,224839929,3026885557510903354389287388823,[(73,17781839485836183171706410193153),(823,3026885557510903354389287388823),(3967,3026885557510903354389287388823),(1048447,3026885557510903354389287388823),(4194271,3026885557510903354389287388823),(6291437,3026885557510903354389287388823),(25100287,13556911938012916006748871603765)]⟩ else none
private def state76 : State := ⟨4194271,[73,383,823,3967,1048447,1048573,4194271],1,101350262195330015277062797452871087105692137773904012891117322240,50698320363764418074468706141658127596774796655506490508234536145⟩
private def pick76 (s : State) : Option Offer :=
  if s.den=50698320363764418074468706141658127596774796655506490508234536145 then some ⟨10113023,222903177,222903177,15800485854881516333254392533958,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,7883911248358635181087710882317),(3967,12122127893072979630342299300342),(1048447,3053185436840484902226176950648),(1048573,3053185436840484902226176950648),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=362873380098604913661263987615036473248298397386177672332160217161445935 then some ⟨10113023,328487017,328487017,14227972417735250326147035299112,[(823,5612574447396295725430049694327),(3967,13694641330219245637449656535188),(1048447,2071816232060936907368698881830),(1048573,2071816232060936907368698881830),(4194271,20282570392060316055143472046468),(7157503,12418844052248657549479535202208)]⟩ else 
  if s.den=512713279900117926568717737990829902523118244397460215159057553428716335 then some ⟨10113023,276904057,276904057,2457763678926079898232582467593,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,2457763678926079898232582467593),(1048447,2457763678926079898232582467593),(1048573,2457763678926079898232582467593),(4194271,20282570392060316055143472046468),(10113023,2457763678926079898232582467593)]⟩ else 
  if s.den=8005158244208277321330738350522866818162370142624431554853103866380835523781815 then some ⟨33554167,224866757,224866757,3026524431274103032164728621330,[(73,17781839485836183171706410193153),(823,3026524431274103032164728621330),(3967,3026524431274103032164728621330),(1048573,3026524431274103032164728621330),(4194271,3026524431274103032164728621330),(6290681,3026524431274103032164728621330),(25100287,13556911938012916006748871603765)]⟩ else none
private def state77 : State := ⟨1048573,[73,383,823,3967,131071,1048447,1048573],1,24163969860640896746101062938424376651226276639641876561920,12087516606286150340421185503191884262312758678565712732495⟩
private def state78 : State := ⟨3145721,[73,3967,131071,1048447,1568767,1685503,3145721],0,191680551184515626842039232753762224472381930759066254532620887754014720,95884098533306731633905200067173321245014130100995350265911107436118115⟩
private def state79 : State := ⟨4159700983,[73,1048447,1685503,4194271,16777183,50200543,4159700983],1,465560399049250142062824980594360989180587169995299222831476132574383968882860902725490045992644294737920,232886637693954574654650236747823309763884444825658281427252631608124570537495918333740454276340179497165⟩
private def state80 : State := ⟨50200543,[73,3967,1048447,1685503,4194271,16777183,50200543],1,215249321957787773970461293380177645207589456995426350888544371571879002734096149381120,107673872321363483048018261603733879026685920173463337847092606499902689977526813643685⟩
private def state81 : State := ⟨50200543,[3967,524287,1048447,1685503,33554167,38273023,50200543],1,16476386722857817375354520745159497837737214325841078785330047839988035605745337453676079349760,8241960303041121731535860062995020508440296268585166923222856440378380908575216112487963094995⟩
private def state82 : State := ⟨33554167,[73,3967,524287,1048447,1568767,1685503,33554167],1,8575526152441827087232703184702905093677357855648667519092082831518581349416960,4289723867837356015695448463085464194128070610997510423566646293030765085507955⟩
private def state83 : State := ⟨4194271,[73,3967,524287,1048447,1568767,1685503,4194271],1,255572605836682557208174650156812265280347820147072861979235570124062720,127844743332098097255564367402876196990021257598125157556933131227211365⟩
private def state84 : State := ⟨16248823,[73,823,131071,1048447,1568767,3145721,16248823],0,3753205621156402687427791046092955834851761825202137155470572359127668128481280,1877460960712242237601641334186666915509433682867281213952412345530505333632645⟩
private def state85 : State := ⟨50200543,[73,823,1048447,16248823,16777183,33554167,50200543],1,141420567372043320879897026300916439168784683744030578065711534489899009250310985291337803289686179840,70742616620597468277508341334346359766651008028625361124755789674609255784775129656479440885466732085⟩
private def pick85 (s : State) : Option Offer :=
  if s.den=70742616620597468277508341334346359766651008028625361124755789674609255784775129656479440885466732085 then some ⟨402603647,3355633431,2147483646,282435829002395884997504224728,[(73,691395912666263607400772052787),(823,691395912666263607400772052787),(1048447,202812597930002243718482376410),(16248823,202812597930002243718482376410),(16777183,202812597930002243718482376410),(33554167,633830307042730286126058675436),(50200543,282435829002395884997504224728)]⟩ else none
private def state86 : State := ⟨16248823,[73,823,524287,1048447,1568767,4194271,16248823],1,5004245526800813108279477972458594260826407665430771762841684188832682244833280,2503267155970760586252777598642869355032015847073988584660050424338515124577395⟩
private def state87 : State := ⟨4194271,[73,823,524287,1048447,1568767,2031103,4194271],1,307975858856050943026983243369402872529507837947581422682754406647070720,154058368164313229718409610261793691458883874055000081215731774808459365⟩
private def state88 : State := ⟨2031103,[73,823,131071,524287,1048447,1568767,2031103],1,73427726875140892871750626418459001354587360559253530215196917760,36730666226458240232548066222185855768233353079712799009823584315⟩
private def pick88 (s : State) : Option Offer :=
  if s.den=596830094185797862430152367036576643481552776888758161945198682760011245 then some ⟨16248823,111213665,111213665,6119434458363339855104579233708,[(73,17781839485836183171706410193153),(823,6119434458363339855104579233708),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,6119434458363339855104579233708),(1568767,13556920039665645979016505735407),(16248823,6119434458363339855104579233708)]⟩ else 
  if s.den=6035756469593140056106966781345341436791743308389879733189519018321697200943635 then some ⟨16248823,828266377,828266377,821673742578925097338279632790,[(73,17781839485836183171706410193153),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,821673742578925097338279632790),(1568767,13556920039665645979016505735407),(10113023,821673742578925097338279632790),(16248823,821673742578925097338279632790)]⟩ else none
private def state89 : State := ⟨6529681,[73,524287,1568767,2096893,4194271,6529681],1,2076122723700868636261850507512792456768278563547443449929096571285912619581440,1038536059507552140895516740989856352286562662495481022977936852738372258298015⟩
private def pick89 (s : State) : Option Offer :=
  if s.den=7281317742947614989106100120805237868913468495257490992986521262675209177994716671218824342455 then some ⟨602406527,3427713345,2147483646,382903997547419839566378443031,[(73,411069462383590736024008865421),(524287,462198016607737937056852805768),(1568767,331775443323272638533534502684),(2096893,198547738781778709948322477026),(33554167,633830307042730286126058675436),(208949791,198547738781778709948322477026)]⟩ else none
private def state90 : State := ⟨12581357,[73,823,3967,524287,1568767,4194271,12581357],0,4000262683361259127746515523650329599251730122801713165865204244237404979855360,2001046134112486916393127905922190708372279007156116452979958234982365751181955⟩
private def state91 : State := ⟨16777183,[73,823,3967,1568767,2096893,4194271,16777183],1,5334332199042868254594042733633200116179234275710693336835582518449270979297280,2668386024134577500776204571578676074072244912064451815567720925545324878748145⟩
private def state92 : State := ⟨2096893,[73,823,3967,131071,524287,1568767,2096893],1,75806142825833481405884020726219912513798460754611960779489935360,37920419050927844986664099371050097242443214568329725402456697265⟩
private def pick92 (s : State) : Option Offer :=
  if s.den=37920419050927844986664099371050097242443214568329725402456697265 then some ⟨12581357,91604835,91604835,13961306873977247981798345917150,[(73,17781839485836183171706410193153),(823,7429353852794745243815451606496),(3967,13961306873977247981798345917150),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(2096893,7429353852794745243815451606496)]⟩ else 
  if s.den=159048513933154183320060618733113662411159544010722885693487454094368815 then some ⟨33554167,201777835,201777835,6383510246855690377704456402476,[(73,17781839485836183171706410193153),(823,5676335701610109384469937837489),(3967,5311208481239092102813133606941),(524287,3372841887424735858260889828973),(1568767,13556920039665645979016505735407),(2096893,3372841887424735858260889828973),(4194271,3372841887424735858260889828973)]⟩ else 
  if s.den=247608239788881581780365823045257770012133851745745809695638849454022465 then some ⟨12581357,253958037,253958037,2679831447279130319182413647589,[(73,17781839485836183171706410193153),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(2096893,2679831447279130319182413647589),(6529681,3257073069285577778885296868993)]⟩ else 
  if s.den=383490070031671467690568730213715167565064805123453584578728835944982095 then some ⟨10113023,106579565,106579565,6385508646445281766037881791538,[(73,17781839485836183171706410193153),(3967,6385508646445281766037881791538),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(2096893,6385508646445281766037881791538),(10113023,6385508646445281766037881791538)]⟩ else 
  if s.den=5336740397614882303869928451094224258525670003379645497281188847087284978102105 then some ⟨33554167,474959881,474959881,6971284191058267437641948724342,[(73,17781839485836183171706410193153),(823,5070280912223570836391337879336),(3967,5329489326423053590954241243229),(524287,1432888884023189585831038253237),(1568767,13556920039665645979016505735407),(2096893,1432888884023189585831038253237),(33554167,1690214165756555139517569141596)]⟩ else none
private def state93 : State := ⟨1568767,[73,823,3967,131071,524287,1048447,1568767],1,36151633237461446027259375402962625919001370958480476733440,18084098259151919047211326172127093391242764684859802289605⟩
private def pick93 (s : State) : Option Offer :=
  if s.den=30480801868095337009831831897098732292219853604625251338536096315 then some ⟨16777183,124898661,124898661,13961306873977247981798345917150,[(73,17781839485836183171706410193153),(3967,13961306873977247981798345917150),(131071,10141282475904666512092000695347),(524287,5448935388041325174228642970509),(1048447,5448935388041325174228642970509),(1568767,13556920039665645979016505735407),(1685503,5448935388041325174228642970509)]⟩ else 
  if s.den=191745001176391842716345918110272950354753880893397580715553588902940515 then some ⟨16777183,446388741,446388741,1524601028953543716118837358543,[(73,17781839485836183171706410193153),(3967,1524601028953543716118837358543),(131071,10141282475904666512092000695347),(524287,1524601028953543716118837358543),(1568767,13556920039665645979016505735407),(1685503,1524601028953543716118837358543),(6290681,1524601028953543716118837358543)]⟩ else 
  if s.den=308252867465679900801158483116501730349668347241086445415888297147232355 then some ⟨16777183,325236729,325236729,2092521148931727593800604281885,[(73,17781839485836183171706410193153),(3967,2092521148931727593800604281885),(131071,10141282475904666512092000695347),(524287,2092521148931727593800604281885),(1048447,2092521148931727593800604281885),(1568767,13556920039665645979016505735407),(10113017,16823979616810595704228041526076)]⟩ else 
  if s.den=511381990927777330460621442962862600734581960158007488127615039982380645 then some ⟨16777183,306919229,306919229,15246351171436641480309799231676,[(73,17781839485836183171706410193153),(3967,12676262576517854483286892602624),(131071,10141282475904666512092000695347),(1048447,2217406631898833966270484847542),(1568767,13556920039665645979016505735407),(1685503,3624493541839945752224699239499),(16777183,3380408316876509177339177084637)]⟩ else none
private def state94 : State := ⟨3145721,[73,383,131071,1048447,1685503,2031103,3145721],0,248171261928516152637849098020292018434053237376375924194160268185436160,124142387099738139916137803492829677256540923343314819161253932576872035⟩
private def state95 : State := ⟨10113017,[73,383,524287,1048447,2031103,4194271,10113017],0,3346328103965308402482125991266402105736781798771532100363365360434651468922880,1673929316204234115793098013243510060890481999332403112781391554655976119446845⟩
private def state96 : State := ⟨33554167,[73,1048447,1685503,16248823,16777183,25100287,33554167],1,75972063406435916078152446290079999733785597092907524014741849563658191333523769607752786996405207040,38003402090117411233346871481016128675501800064324137504869923194282927541771756781351252888893012885⟩
private def state97 : State := ⟨4194271,[73,383,524287,1048447,1685503,2031103,4194271],1,330893122504608258630818811087491598031050849387545053352358846828380160,165522248820923975090034755527802441238898540300328093266469497149661285⟩
private def pick97 (s : State) : Option Offer :=
  if s.den=165522248820923975090034755527802441238898540300328093266469497149661285 then some ⟨16777183,1057552321,1057552321,4306832480349590813528275608898,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(524287,643528192721801919175920578273),(1048447,845204384763416830714381079977),(1685503,4105156288307975901989815107194),(2031103,643528192721801919175920578273),(4194271,20282570392060316055143472046468)]⟩ else none
private def state98 : State := ⟨2031103,[73,383,131071,524287,1048447,1685503,2031103],1,78891669997703596388316926295550598061129762063009993951836897280,39463889868090062633061801568807175606654539084462614186462795835⟩
private def pick98 (s : State) : Option Offer :=
  if s.den=39463889868090062633061801568807175606654539084462614186462795835 then some ⟨10113017,171910117,171910117,4205994384328783357759045358046,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,3958840501759864004552735048535),(1685503,4205994384328783357759045358046),(2031103,41883942961642199473090985602744)]⟩ else 
  if s.den=248254742179286663294611846954665492252445182582386362273111966966113635 then some ⟨16248823,704974081,704974081,965375539589344032815228018098,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1685503,965375539589344032815228018098),(2031103,965375539589344032815228018098),(6290681,965375539589344032815228018098)]⟩ else 
  if s.den=399098989122122560939218761315973636632082666888334853132139424146884195 then some ⟨16248823,589395697,589395697,1154682223344899864321115352262,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,1154682223344899864321115352262),(2031103,1154682223344899864321115352262),(10113017,16823979616810595704228041526076)]⟩ else 
  if s.den=4033847364581863258134744754869448607817853088983878918189674010414227453001605 then some ⟨16777183,147027987,147027987,4628810798054909960283610594924,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,4628810798054909960283610594924),(1685503,4628810798054909960283610594924),(6290681,4628810798054909960283610594924),(16248823,4628810798054909960283610594924)]⟩ else 
  if s.den=6484888833724294877008079410902502694301027375636513793275129114284647286052485 then some ⟨16777183,118058273,118058273,5764650935067269084367761460170,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,5764650935067269084367761460170),(1048447,5764650935067269084367761460170),(10113017,16823979616810595704228041526076),(16248823,5764650935067269084367761460170)]⟩ else 
  if s.den=67676595429657638362702851410734880402455351940997820660310189583063399782631826378715 then some ⟨16777183,1166013325,1166013325,583668058717834058137156549960,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(1685503,583668058717834058137156549960),(6290681,583668058717834058137156549960),(16248823,583668058717834058137156549960),(16777183,583668058717834058137156549960)]⟩ else 
  if s.den=108798166698049066697527040755243482860281393369063533391801010498981441608555888449755 then some ⟨16777183,293482949,293482949,2318924271957881024722663580921,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(1048447,2318924271957881024722663580921),(10113017,16823979616810595704228041526076),(16248823,2318924271957881024722663580921),(16777183,2318924271957881024722663580921)]⟩ else none
private def state99 : State := ⟨3145721,[73,383,3967,131071,1685503,2096893,3145721],0,256209839629252834600980524160339505856054455672923896160506552789237760,128163516332126537858084965252618946666663318587060056085535417181164585⟩
private def state100 : State := ⟨7157503,[3967,524287,1685503,2096893,4194271,7157503],1,2445083278328827393147306672825754060504511582781360170927335311582501577687040,1223100768693938865932450094812318143537612973069929458914148219265704056631505⟩
private def state101 : State := ⟨10113017,[73,383,3967,524287,2096893,4194271,10113017],0,3454719858380580904431459491158784078563590703948804705253565865708136096071680,1728150007972734562337673998947480035286652361316053769980897315998860586112695⟩
private def state102 : State := ⟨12581357,[73,383,3967,524287,1685503,4194271,12581357],0,4297932360843754911403893310658252297890566437422728375335591505231572191150080,2149949139792588086721206058525944391699724295194031841469815813908300226046595⟩
private def state103 : State := ⟨16777183,[73,383,3967,1685503,2096893,4194271,16777183],1,5731273367901149573800126853498855999498054580822324564250240747628916469923840,2866947512815416681566348051692554253676289095843659210382957012207307853304305⟩
private def pick103 (s : State) : Option Offer :=
  if s.den=2866947512815416681566348051692554253676289095843659210382957012207307853304305 then some ⟨25100287,437680733,437680733,6578463415275130496875244552783,[(73,17781839485836183171706410193153),(383,1922680602137058044449822021966),(3967,3014666149954352425884453657254),(1685503,3293257318372615394235404484006),(2096893,1554934184964173250291895336557),(4194271,20282570392060316055143472046468),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=2667432558928035954470912027220502788051374764780684596362223300342540897774134946715907436145 then some ⟨37067647,620883621,620883621,5348137109977303485929192560726,[(1685503,3063851658680263229588898155366),(2096893,1096122865579468920998882679277),(4194271,1096122865579468920998882679277),(16777183,3380408316876509177339177084637),(25100287,13556911938012916006748871603765),(37067647,9180037138612429380149325032180)]⟩ else none
private def state104 : State := ⟨2096893,[73,383,3967,131071,524287,1685503,2096893],1,81447069902951638638436748117074396865347432377344182404073390080,40742175269875026379670976940618365922045635511560006779220222385⟩
private def pick104 (s : State) : Option Offer :=
  if s.den=40742175269875026379670976940618365922045635511560006779220222385 then some ⟨12581357,83193515,83193515,13961306873977247981798345917150,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,13961306873977247981798345917150),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1685503,8180502216331127815993220323286),(2096893,8180502216331127815993220323286)]⟩ else 
  if s.den=170883724211353996768488968123704334254224269702706301193886781362956335 then some ⟨24373247,990154633,990154633,6566349127752264860392233517203,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,3669227160490947030812537202565),(524287,687331767342118700086665367210),(1685503,4205994384328783357759045358046),(2096893,687331767342118700086665367210),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=412026311121225729653061044207081525081868186704210045078369355723285545 then some ⟨10113017,188519029,188519029,3610058557228601718114881733576,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,3610058557228601718114881733576),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2096893,3610058557228601718114881733576),(10113017,16823979616810595704228041526076)]⟩ else 
  if s.den=512591852026869052267058103428687462421890310662814072211789799445076445 then some ⟨12581357,89703067,89703067,7586861370546861312186228982155,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(3967,7586861370546861312186228982155),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1685503,7586861370546861312186228982155),(12581357,7586861370546861312186228982155)]⟩ else none
private def state105 : State := ⟨1685503,[73,383,3967,131071,524287,1048447,1685503],1,38841767825627637180723845896394570667543248431892209336320,19429782668870097987675564247016116665011345601115558485445⟩
private def state106 : State := ⟨4194271,[73,383,823,524287,2031103,2096893,4194271],1,411655981368883152975853026783973581173181635745537772146634568509685760,205922175692866602372388686714268823263297470764499307609542684460748335⟩
private def pick106 (s : State) : Option Offer :=
  if s.den=205922175692866602372388686714268823263297470764499307609542684460748335 then some ⟨16777183,116503381,116503381,7496842249715999997254348155484,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,7496842249715999997254348155484),(524287,5841587840629937829244193478502),(2031103,5841587840629937829244193478502),(2096893,5841587840629937829244193478502),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2082495698992000885723821353681195037844662377683209081339380187433290509066705 then some ⟨16777183,294532365,294532365,2310661966951838813798100642908,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(524287,2310661966951838813798100642908),(2031103,2310661966951838813798100642908),(2096893,2310661966951838813798100642908),(4194271,20282570392060316055143472046468),(10113023,2310661966951838813798100642908)]⟩ else 
  if s.den=2590780406608677077824069010313373059445450476885228715288473119939027289790595 then some ⟨16777183,272877125,272877125,2494033656510698457874580783800,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,2494033656510698457874580783800),(524287,2494033656510698457874580783800),(2031103,2494033656510698457874580783800),(4194271,20282570392060316055143472046468),(12581357,2494033656510698457874580783800)]⟩ else 
  if s.den=3345992984608291784560323857622605683623602998800023932970012190747550142959705 then some ⟨16777183,283894545,283894545,8036363716944004972258192254886,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,8036363716944004972258192254886),(524287,2397244842594199641725237146997),(2096893,2397244842594199641725237146997),(4194271,20282570392060316055143472046468),(16248823,2397244842594199641725237146997)]⟩ else 
  if s.den=3454794025357374782589799144134956759082998850453154787138590163509231133240305 then some ⟨16777183,281955285,281955285,8643179231760754398111820044857,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,7676503765615796242867331537750),(2031103,2413732850731551022094688577530),(2096893,2413732850731551022094688577530),(4194271,20282570392060316055143472046468),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=43465996994488184722559647590656347165586201168140752153249611323798009682810843993885 then some ⟨16777183,1057526113,1057526113,643544140873500044652560948028,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,691395912666263607400772052787),(2031103,643544140873500044652560948028),(4194271,20282570392060316055143472046468),(12581357,643544140873500044652560948028),(16777183,643544140873500044652560948028)]⟩ else 
  if s.den=56136336619489494586965127898600400490993290630216781927817628036402555550111132411015 then some ⟨30260063,180026077,180026077,4916593349871721461975225001166,[(73,17781839485836183171706410193153),(383,3780367517767311715217508266114),(823,4916593349871721461975225001166),(2096893,3780367517767311715217508266114),(4194271,20282570392060316055143472046468),(16248823,3780367517767311715217508266114),(16777183,3780367517767311715217508266114)]⟩ else none
private def state107 : State := ⟨2096893,[73,383,823,131071,524287,2031103,2096893],1,98147182960209340971652059471577804485064782576222470108432302080,49096058812810760766862390797892845565605434356649655592006974385⟩
private def pick107 (s : State) : Option Offer :=
  if s.den=49096058812810760766862390797892845565605434356649655592006974385 then some ⟨12581357,68757115,68757115,9898099038068670084932289769045,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,9898099038068670084932289769045),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(2096893,9898099038068670084932289769045)]⟩ else 
  if s.den=496509571983307918282776995974078698740415766573788169944045148115915855 then some ⟨10113023,149106713,149106713,4564279636704733253202015222907,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(2096893,4564279636704733253202015222907),(10113023,4564279636704733253202015222907)]⟩ else 
  if s.den=617695043216968354649489508501804737806748890781074640930086091227540445 then some ⟨12581357,143347669,143347669,4747651207651496076484851768769,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,4747651207651496076484851768769),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(12581357,4747651207651496076484851768769)]⟩ else 
  if s.den=2509508898574980071821512373836702676983467222072252862642008520358025073549455 then some ⟨16248823,355866381,355866381,1912416486012138715982696929339,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(823,1912416486012138715982696929339),(131071,10141282475904666512092000695347),(2096893,1912416486012138715982696929339),(3145721,3380409156411872865108343529792),(16248823,1912416486012138715982696929339)]⟩ else none
private def state108 : State := ⟨2031103,[73,383,823,131071,524287,1048447,2031103],1,46805982066909124148217344067739143936252754109755891384320,23413716776588390903523637495042830304457802261083257749445⟩
private def pick108 (s : State) : Option Offer :=
  if s.den=23413716776588390903523637495042830304457802261083257749445 then some ⟨4194271,75567689,75567689,66414053949482764260250855586839,[(73,42876064645537349131186415681789),(383,52208049035726997972977748696166),(823,33647940934068813799018197273948),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,41772141158498714201020297112637),(2031103,41883942961642199473090985602744)]⟩ else 
  if s.den=617766723485546363633499866768787589731466220110559417620501181427104195 then some ⟨6290681,108881697,108881697,6250497122963439180478140553445,[(73,42876064645537349131186415681789),(383,52208049035726997972977748696166),(823,6250497122963439180478140553445),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468),(6290681,6250497122963439180478140553445)]⟩ else none
private def state109 : State := ⟨2096893,[73,383,823,3967,131071,524287,2096893],1,48322086392528073880831340724836248899645110529161712107520,24172116733031638851827007688872915635300343880467733833295⟩
private def pick109 (s : State) : Option Offer :=
  if s.den=24172116733031638851827007688872915635300343880467733833295 then some ⟨4194271,37240455,37240455,38033781131525809666360248891246,[(73,43122583393124769990424834933835),(383,51961530288139577113739329444120),(823,57606788468527425021894224087661),(3967,46619564712926631980401327128256),(131071,18274876981011024890183248697245),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841)]⟩ else none
private def state110 : State := ⟨3587657,[3967,131071,1048573,1568767,1685503,3587657],0,218635628694838136866700999859760037288810639772059946576270700094423040,109367804184787358039359308575100054105049487587686049980246072859556345⟩
private def state111 : State := ⟨519962623,[8191,1048573,1685503,33554167,38273023,50200543,519962623],1,8568134848897926217295694757433563309071314476875388632034930481325536997750008795611030968660519813120,4286026320930565233320853662161548467751620746544606051567781163707133750116832431287676638149523582215⟩
private def state112 : State := ⟨33554167,[73,3967,8191,1048573,1568767,1685503,33554167],1,8576556738885034256508615123684402093091542771915198364787249022342324006420480,4290239397193963938516513930873868155881464093831631448581138582515042189072345⟩
private def state113 : State := ⟨4194271,[73,823,8191,1048573,1568767,2031103,4194271],1,308012870666093846841785121849465350365260033562033827818019128459919360,154076882552154201619654517835465022489564317957391837794970574865711535⟩
private def state114 : State := ⟨1568767,[73,823,3967,8191,131071,1048573,1568767],1,36155977855208745027495376312212081581910541630503093534720,18086271565366399265858476316195117825255448767460346079695⟩
private def pick114 (s : State) : Option Offer :=
  if s.den=30484464982239762061802259406375819679821534663900715698364161585 then some ⟨10113017,124853981,124853981,17371306918230216121614950102785,[(73,21191839530089151311523014378788),(3967,13961306873977247981798345917150),(8191,8860885377591894088255118251627),(131071,10141282475904666512092000695347),(1048573,5450885333338925948438514065992),(1568767,13556920039665645979016505735407),(1685503,5450885333338925948438514065992)]⟩ else 
  if s.den=191791090914467581906819021512870867838957356581247527071169125669847645 then some ⟨6291437,446018993,446018993,1525864917241039838244622051025,[(73,17781839485836183171706410193153),(3967,1525864917241039838244622051025),(8191,1525864917241039838244622051025),(131071,10141282475904666512092000695347),(1568767,13556920039665645979016505735407),(1685503,1525864917241039838244622051025),(6291437,1690205913068550438734848285489)]⟩ else 
  if s.den=308289912601295411806961300015088572810969737022117224169723638299851945 then some ⟨10113017,325068437,325068437,2093604473330878712554763398526,[(73,17781839485836183171706410193153),(3967,2093604473330878712554763398526),(8191,2093604473330878712554763398526),(131071,10141282475904666512092000695347),(1048573,2093604473330878712554763398526),(1568767,13556920039665645979016505735407),(10113017,16823979616810595704228041526076)]⟩ else none
private def state115 : State := ⟨6291437,[73,383,8191,1685503,2031103,4194271,6291437],0,2082043749889225481566267652127633772103640775055526696962203895684916093911040,1041497950393804952125128270207612385111946695204390214097661786804699706673155⟩
private def state116 : State := ⟨16248823,[73,383,8191,1048573,4194271,10113017,16248823],0,54380430933806999127192189114903233925749706000857938422988587163130162583131715010560,27202649933906730283101069218462059563937908170220430651699457185159181304600486363665⟩
private def pick116 (s : State) : Option Offer :=
  if s.den=7014005668076957813800363112017467134690624179850162636664258920635520022584936875045848001918090588011176615 then some ⟨1073733343,11194408489,2147483646,60795059829255166545740763960,[(1048573,316913557049165736464488099147),(10113017,262874668718893688715639562720),(16248823,60795059829255166545740763960),(33554167,60795059829255166545740763960),(38273023,60795059829255166545740763960),(200777791,423705188768417683497414675373)]⟩ else 
  if s.den=7413342479464683483194567965840040534629395582238665311053147235401179011478852340985065941757637722483993835 then some ⟨612366631,8982975053,2147483646,75761619043413915504141077221,[(73,143438152120864708677923142869),(1048573,316913557049165736464488099147),(16248823,143438152120864708677923142869),(33554167,633830307042730286126058675436),(40452067,75761619043413915504141077221),(200777791,423705188768417683497414675373)]⟩ else none
private def state117 : State := ⟨4194271,[73,383,8191,1048573,1685503,2031103,4194271],1,330932888457173937272570698801710161032126641803595091767923946112942080,165542140912132626000248952696754713607073661423358481392670988647696815⟩
private def pick117 (s : State) : Option Offer :=
  if s.den=4155155247488970694669910784137967280140354131867126386840201511630931945485905 then some ⟨25100287,1281958393,1281958393,4222990561182506122326050090230,[(73,17781839485836183171706410193153),(8191,530878956413897379060062220650),(1048573,555684046534244466363842535692),(1685503,4188998207475060593192040625863),(2031103,530878956413897379060062220650),(4194271,20282570392060316055143472046468),(25100287,13556911938012916006748871603765)]⟩ else none
private def state118 : State := ⟨1685503,[73,383,3967,8191,131071,1048573,1685503],1,38846435737384852686199340345888437522078819532511809372160,19432117696407281681602340823319090521295727577072130978255⟩
private def pick118 (s : State) : Option Offer :=
  if s.den=39468632549525919045347559253265874715075316168973936446326665265 then some ⟨10113017,85933895,85933895,12520607760820853447662675346049,[(73,22382816304269554626067732041102),(383,27113823876025832013497743207530),(8191,12520607760820853447662675346049),(131071,10141282475904666512092000695347),(1048573,7919630942387481993301353498100),(1685503,7919630942387481993301353498100),(2031103,41883942961642199473090985602744)]⟩ else 
  if s.den=248314415161491699540904312145689295019789301932180875794068095934835805 then some ⟨7157503,704666569,704666569,965796823322658474133954856121,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(8191,1330405771526365163364985018723),(131071,10141282475904666512092000695347),(1685503,965796823322658474133954856121),(2031103,41883942961642199473090985602744),(6291437,1690205913068550438734848285489)]⟩ else 
  if s.den=399146951940108961246223637636785096513426828697208291838621153378254505 then some ⟨10113017,589211437,589211437,1155043319096124277924953474492,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(8191,1425029019413098065260484327909),(131071,10141282475904666512092000695347),(1048573,1155043319096124277924953474492),(2031103,41883942961642199473090985602744),(10113017,16823979616810595704228041526076)]⟩ else none
private def state119 : State := ⟨1048573,[73,383,823,3967,8191,131071,1048573],1,23047370838268466100465700672254967963338455163863040,11528972476707120474779541076651356017340655921153585⟩
private def pick119 (s : State) : Option Offer :=
  if s.den=11528972476707120474779541076651356017340655921153585 then some ⟨3587657,51575949,51575949,65331854180741715084648602024438,[(73,43290313979829533786021399447622),(383,52414176578359331866172309631062),(823,62178266477143106244639773631857),(3967,42668463581235469305685322284787),(8191,14023888128929091748548391559569),(131071,162260592151167408613834878265715),(1048573,43461717788984657750184339367211)]⟩ else none
private def state120 : State := ⟨1685503,[73,3967,8191,131071,524287,1568767,1685503],1,58118020567805191220479972568210457587768288704831024005120,29072334479563904527202454580058631759373486313209204984645⟩
private def pick120 (s : State) : Option Offer :=
  if s.den=247667113088267162412662302744043382579208244547721345847104864275430885 then some ⟨10113017,147251793,147251793,11421322623824345030858340119022,[(73,24581386578262571459676402495156),(8191,11421322623824345030858340119022),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(1685503,4621775531397956742888347817019),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2504661725002568314021014882909657376761036823651263281814650893200125222330045 then some ⟨16248823,81007243,81007243,8401282510526582504810702110471,[(73,17781839485836183171706410193153),(8191,8401282510526582504810702110471),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(2031103,8401282510526582504810702110471),(4194271,20282570392060316055143472046468),(10113017,16823979616810595704228041526076)]⟩ else 
  if s.den=40697805044441407079935889112764747705634400643991590792605381170400738315476548787035 then some ⟨16248823,188057409,188057409,3618920081164560375958116145605,[(73,17781839485836183171706410193153),(8191,3618920081164560375958116145605),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(10113017,16823979616810595704228041526076),(16248823,3618920081164560375958116145605)]⟩ else none
private def state121 : State := ⟨524287,[73,383,823,3967,8191,131071,524287],1,21979727552150316620921080126204700825443368960,10994916402298285836827327307351377555344888645⟩
private def pick121 (s : State) : Option Offer :=
  if s.den=10994916402298285836827327307351377555344888645 then some ⟨2031103,15969435,15969435,124939964507625256964646220039155,[(73,65428493914670225179787650614577),(383,63189296145921245683294853520128),(823,64663962161226464513698871701651),(3967,52113176590727028501147775607958),(8191,57406690432635058613621432397484),(131071,162260592151167408613834878265715),(524287,94502741863087769324389555519863)]⟩ else 
  if s.den=37640328856003272109187971894437368418865750089859205268805 then some ⟨3587657,28185893,28185893,33647960897217849102915945889117,[(73,46057934894440288848594548000769),(383,49026178786824058255569616377186),(8191,24145579983642062606522674831113),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1685503,33647960897217849102915945889117),(2031103,41883942961642199473090985602744)]⟩ else none
private def state122 : State := ⟨720947,[383,3967,8191,131071,720947],0,30224305380378086981238958120016148854640476160,15119108418648073057701509173893408752063719745⟩
private def state123 : State := ⟨1048447,[73,383,823,3967,131071,786431,1048447],0,34566902088895342740857196924238599256551673949061120,17291391669445378782717295264845313654585653887617595⟩
private def pick123 (s : State) : Option Offer :=
  if s.den=402115376728206194777190442089488222660181821125067263677130832729876390520785 then some ⟨4194271,149546885,149546885,4550845267301133867995640396412,[(73,17781839485836183171706410193153),(3967,4550845267301133867995640396412),(786431,4550845267301133867995640396412),(1568767,13556920039665645979016505735407),(1685503,4550845267301133867995640396412),(2096893,4550845267301133867995640396412),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=484566178772028164192253492577162898855572062127796565450439106753384672952785 then some ⟨4194271,210724425,210724425,3229643330818802456937534483075,[(73,17781839485836183171706410193153),(823,3229643330818802456937534483075),(786431,3229643330818802456937534483075),(1568767,13556920039665645979016505735407),(2031103,41883942961642199473090985602744),(2096893,3229643330818802456937534483075),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=520623998349525319458234293874925847821737248063343692502718036362410814618065 then some ⟨7157503,186612125,186612125,3646948095370956881428520332554,[(73,17781839485836183171706410193153),(383,27113823876025832013497743207530),(786431,3646948095370956881428520332554),(1685503,3646948095370956881428520332554),(2031103,41883942961642199473090985602744),(2096893,3646948095370956881428520332554),(4194271,20282570392060316055143472046468)]⟩ else none
private def state124 : State := ⟨1048447,[73,383,823,3967,131071,1048447],1,43954088959878721543448380691831714956349276160,21987169464893142288029458738077865260379682245⟩
private def pick124 (s : State) : Option Offer :=
  if s.den=21987169464893142288029458738077865260379682245 then some ⟨1685503,62457685,62457685,97013591717872254652936611306277,[(73,73557607049544154287520081816389),(383,82986555800800318887272031051196),(823,61287234525585189967919375199084),(3967,335071667420876414343912425305838),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218)]⟩ else none
private def state125 : State := ⟨131071,[73,383,823,3967,8191,131071],1,41923003296185143701402817013177301073920,20971178767160516733825800195983073307835⟩
private def pick125 (s : State) : Option Offer :=
  if s.den=20971178767160516733825800195983073307835 then some ⟨1568767,8159327,8159327,84519251522738909275909574724620,[(73,84519251522738909275909574724620),(383,84519251522738909275909574724620),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(8191,83409420144808135147267564452747),(131071,162260592151167408613834878265715)]⟩ else none
private def state126 : State := ⟨1048447,[383,823,3967,149503,524287,786431,1048447],0,20671560519592837284516457475845470173006005848321734737920,10340518884064894116571672601830159428005672489359778696645⟩
private def state127 : State := ⟨1048573,[383,823,3967,149503,1048447,1048573],1,27562028122293522851021524914140304617804971792091515453440,13787336597642486395495483335624938185170971158544679987535⟩
private def state128 : State := ⟨1685503,[3967,149503,524287,1048447,1568767,1685503],1,69502527144750278907894912474706931282805867706065553973386936320,34767197333398365534564383914915975111838200467321443727942580795⟩
private def state129 : State := ⟨1048447,[383,823,3967,149503,524287,1048447],1,26285248463430833542526826827806434851336168732098560,13148666423455960048080089164631301955296361014964795⟩
private def state130 : State := ⟨524287,[383,823,3967,8191,149503,524287],1,25070626739171454895738107018952236879021342720,12541088317727038227092155506793669069868444485⟩
private def state131 : State := ⟨149503,[383,823,3967,8191,149503],1,47818425634711179534412588155655359037440,23920273281098021173693331146478301140155⟩
private def state132 : State := ⟨524287,[73,383,823,3967,524221,524287],1,23041700422725543164949597023033405277847330247147520,11526168936852320372847824271990578720252157550531345⟩
private def pick132 (s : State) : Option Offer :=
  if s.den=11526168936852320372847824271990578720252157550531345 then some ⟨1048573,48963589,48963589,122644628060983747728571841153340,[(73,55441181379278438178937619619426),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(524221,13899404593112586720853923001101),(524287,106266741308680731489553463105858)]⟩ else none
private def state133 : State := ⟨262111,[73,383,823,3967,262111],1,83835771484143679701706658729232244408320,41937397577184962361009028047160083678235⟩
private def pick133 (s : State) : Option Offer :=
  if s.den=41937397577184962361009028047160083678235 then some ⟨524287,3889937,3889937,865385010543693560681496401286239,[(73,174955207203067023174603911287905),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(262111,174955207203067023174603911287905)]⟩ else 
  if s.den=21987232363549572361366340287761418791410793445 then some ⟨786431,34182517,34182517,122634311014172970851747770667332,[(73,55834680245560765148340160905733),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(262111,19909731452539815219772997256567),(524287,649039583206376793321535588270083)]⟩ else none
private def state134 : State := ⟨8191,[73,383,823,3967,8191],1,319847132081490659342978035073679360,159998617292616343308785316324610885⟩
private def pick134 (s : State) : Option Offer :=
  if s.den=83885195064493944784333127139881267063995 then some ⟨786431,3552343,3552343,191581931655213735533632088698512,[(73,191581931655213735533632088698512),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=16490403301363413147538559132539279123241329085 then some ⟨1048573,12680045,12680045,53672107144878186704128354028991,[(73,53672107144878186704128354028991),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(196583,216373353300063944699770139840366),(524287,53672107144878186704128354028991)]⟩ else 
  if s.den=26510322081427085864137582503143816711501403845 then some ⟨524287,9182285,9182285,74117143373558643292682509295185,[(73,74117143373558643292682509295185),(383,433821700522497891289554474576538),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(316031,74117143373558643292682509295185),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=28144070140503169932757254487320144268839770465 then some ⟨524287,7828201,7828201,86937565072981254176630009227349,[(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(335507,86937565072981254176630009227349),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=65969917839765037490687885509743964738404651845 then some ⟨786431,8124025,8124025,83771866019845695566760222286802,[(73,83771866019845695566760222286802),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(3967,335071667420876414343912425305838),(8191,649117583396643152748686355676436),(524287,649039583206376793321535588270083),(786431,83771866019845695566760222286802)]⟩ else none
private def state135 : State := ⟨131071,[823,9343,98047,126943,131071],1,595177070516473138778805406537848274636667910881280,297725019768690372924488508006412166224548330886555⟩
private def state136 : State := ⟨98047,[823,3967,9343,98047],1,35770423863465589378281291530500004904960,17893692189791938901675040378236118949435⟩
private def state137 : State := ⟨63487,[73,383,4937,8191,63487],0,25270482211494414013370008595101258874880,12641597592808197607663887351832699846445⟩
private def state138 : State := ⟨8191,[31,73,383,4937,8191],0,398035569107459898144058855139573760,199121041989827801087842981269121235⟩
private def pick138 (s : State) : Option Offer :=
  if s.den=26098994094648719716384667397924989392685 then some ⟨131071,593397,524286,1146896148517564003402021268836103,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(383,1146896148517564003402021268836103),(4937,2153917617217918785333704306360610),(8191,2596485192636209709384415760037910),(131071,1146896148517564003402021268836103)]⟩ else 
  if s.den=1239467328548962348050824239394855671248003335 then some ⟨149503,851805,524286,798967761215157139165359694840412,[(73,798967761215157139165359694840412),(4937,2153917617217918785333704306360610),(8191,2596485192636209709384415760037910),(47491,1791308659691300218797211074955482),(131071,798967761215157139165359694840412)]⟩ else 
  if s.den=382567423846926435862905036014923632584500589911085 then some ⟨149503,863939,524286,787746280515032805472086819629091,[(31,2679916258483468899101197932126547),(4937,2153917617217918785333704306360610),(8191,2596485192636209709384415760037910),(98047,787746280515032805472086819629091),(131071,787746280515032805472086819629091),(149503,787746280515032805472086819629091)]⟩ else none
private def state139 : State := ⟨524287,[6143,16381,47491,120157,131071,524287],0,3181573203037274730280834006105358792853051805392405119631360,1591516142181938999003345029993955225482031882628200756588135⟩
private def pick139 (s : State) : Option Offer :=
  if s.den=10144450854551744236656867171352516340426467557518851999277934023706144935 then some ⟨4194271,69672069,69672069,9768114304770781630250555855655,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(120157,11062426983009906000368287941768),(524287,40564901414425672137713545389419),(1519711,9768114304770781630250555855655),(4194271,20282570392060316055143472046468)]⟩ else none
private def state140 : State := ⟨149503,[823,6143,16381,47491,131071,149503],0,7550437621120506935090831006287398411046314468295311360,3776963514005008779447753029934238980683974500847835795⟩
private def pick140 (s : State) : Option Offer :=
  if s.den=3776963514005008779447753029934238980683974500847835795 then some ⟨524287,13070093,13070093,52070381889545615851910863592443,[(823,403775690471964392167288567360666),(6143,432762391750938840960004740452178),(16381,52070381889545615851910863592443),(47491,447825396846685832775167114030662),(131071,162260592151167408613834878265715),(149503,52070381889545615851910863592443)]⟩ else none
private def state141 : State := ⟨47491,[73,823,6143,16381,47491],0,385309205741124351909043803519551395300638720,192746397252024534948458318107485464399917715⟩
private def pick141 (s : State) : Option Offer :=
  if s.den=13245305243822157668744601063558138314721837950582993555 then some ⟨524287,3719741,3719741,182960247458593737286211382691305,[(73,182960247458593737286211382691305),(823,403775690471964392167288567360666),(6143,432762391750938840960004740452178),(16381,182960247458593737286211382691305),(47491,447825396846685832775167114030662),(131071,182960247458593737286211382691305),(524287,649039583206376793321535588270083)]⟩ else none
private def state142 : State := ⟨98047,[73,823,6143,16381,63487,98047],0,50503248214900651053422189414914640484845318307840,25263532143854615568513920490787149884692368055985⟩
private def state143 : State := ⟨98047,[31,73,823,6143,16381,98047],0,795477069917159952328348497588751267717447680,397932366371928356490524367048169702217656655⟩
private def state144 : State := ⟨16381,[31,73,383,823,6143,16381],0,8113139175884872229197418586699894620160,4058587885115591058273321642152944018865⟩
private def pick144 (s : State) : Option Offer :=
  if s.den=2647191561964485345378118499924605454949358540950768598377905 then some ⟨524287,4822433,4822433,141124767071284749197500351972446,[(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(6143,432762391750938840960004740452178),(16381,141124767071284749197500351972446),(63487,141124767071284749197500351972446),(131071,162260592151167408613834878265715),(149503,141124767071284749197500351972446),(524287,649039583206376793321535588270083)]⟩ else none
private def state145 : State := ⟨63487,[73,383,823,8191,24571,63487],0,772599027745396013273152514735844481491271680,386493488763237723811265403588559171333919705⟩
private def pick145 (s : State) : Option Offer :=
  if s.den=742562497926845719755475489390046128250870027096977055849255 then some ⟨149503,10614505,524286,64116483419799314892851735890043,[(823,403775690471964392167288567360666),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(63487,64116483419799314892851735890043),(98047,64116483419799314892851735890043),(131071,162260592151167408613834878265715),(149503,64116483419799314892851735890043)]⟩ else none
private def state146 : State := ⟨24571,[31,73,383,823,8191,24571],0,12169213516655053132452629075350373007360,6087757946717244850304241869808924210215⟩
private def pick146 (s : State) : Option Offer :=
  if s.den=797928521834175999774227286117725505157090265 then some ⟨131071,679409,524286,1001701087035757440550168182734607,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(383,1001701087035757440550168182734607),(823,1001701087035757440550168182734607),(8191,2596485192636209709384415760037910),(24571,1001701087035757440550168182734607),(131071,1001701087035757440550168182734607)]⟩ else 
  if s.den=78234497780275454249863662721984632604137229212455 then some ⟨131071,1682689,524286,404450694003393928959391316436690,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(823,404450694003393928959391316436690),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(98047,404450694003393928959391316436690),(131071,404450694003393928959391316436690)]⟩ else 
  if s.den=5665329986119105715146251126214161894535494625501017845 then some ⟨149503,7605985,524286,89477527741887070106863110414173,[(823,403775690471964392167288567360666),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(47491,1791308659691300218797211074955482),(131071,162260592151167408613834878265715),(149503,89477527741887070106863110414173)]⟩ else 
  if s.den=9400422549784557756300868121685507499815317050480955435 then some ⟨131071,928435,524286,733023565291998822671214694473535,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(98047,733023565291998822671214694473535),(120157,733023565291998822671214694473535),(131071,733023565291998822671214694473535)]⟩ else none
private def state147 : State := ⟨524287,[383,823,9343,11903,16381,131071,524287],0,10093535409957440080330301501877670982913088793125847040,5049087812762991872882390408286420209699927135679636815⟩
private def state148 : State := ⟨9343,[31,383,823,8191,9343],1,753188407804800584904432147108986880,376825581387676958793542024305732165⟩
private def pick148 (s : State) : Option Offer :=
  if s.den=6172779848711536261997011900152198594865 then some ⟨39503,1999717,131070,2835549423955876026718470342488691,[(31,10719918310208186480905226583239399),(383,6941279948614700517377039500474639),(823,714592085447424982561711828030604),(9343,379387337328763424701006111353410),(16381,603018454872867941244115345241841)]⟩ else none
private def state149 : State := ⟨823,[31,73,383,823],1,9839677259429521232819650560,4923989329149476075584299205⟩
private def pick149 (s : State) : Option Offer :=
  if s.den=464916016381584859857453218635339235 then some ⟨23801,521169,131070,1305842699473447052542935621388718,[(73,4552211568018333714109170545300641),(383,6941279948614700517377039500474639),(823,1305842699473447052542935621388718),(23801,7148639039535691759907871839494301)]⟩ else 
  if s.den=15729660525140927264306108973528109207355 then some ⟨63487,748009,131070,909834953646115122848453982323123,[(73,4653193091973705948842637380591328),(383,6941279948614700517377039500474639),(823,1010816477601487357581920817613810),(6143,909834953646115122848453982323123),(8191,2596485192636209709384415760037910),(63487,909834953646115122848453982323123)]⟩ else 
  if s.den=1592025839030948112124402647680783862773667432512155 then some ⟨524287,7439009,7439009,865385010543693560681496401286239,[(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(9343,371883928192320011815241223751210),(126943,91485940377525679418689937713954),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state150 : State := ⟨8191,[73,103,991,2297,8191],0,223000215267981048291918545084743680,111554949385237897623515923977079595⟩
private def state151 : State := ⟨79087,[383,7927,8191,9343,79087],0,2810870155333991570335848125329485597174807920640,1406108286381573704586579322583932604858660292635⟩
private def pick151 (s : State) : Option Offer :=
  if s.den=18070063982925889213929610536563414519871304579935434547995 then some ⟨524287,16336289,16336289,41659689899087664703210699496290,[(7927,41659689899087664703210699496290),(8191,649117583396643152748686355676436),(9343,41659689899087664703210699496290),(79087,268914799394762933720387301183404),(98047,41659689899087664703210699496290),(131071,162260592151167408613834878265715)]⟩ else none
private def state152 : State := ⟨210943,[383,6143,7927,9343,16381,131071,210943],0,20005387182535646239214657576721543888133741987975428833280,10007272181350082996059662915403821682971353735112441637265⟩
private def pick152 (s : State) : Option Offer :=
  if s.den=1053539654945219499899016513027399024621493118957871424158530464338729905 then some ⟨25161727,343088869,343088869,1983639795209668917958248347788,[(6143,6761903905861361535359100591003),(7927,1983639795209668917958248347788),(9343,2222967737324038713518532064384),(16381,20286125313283573620623992977273),(210943,1983639795209668917958248347788),(4194271,20282570392060316055143472046468),(25100287,13556911938012916006748871603765)]⟩ else none
private def state153 : State := ⟨16381,[103,383,6143,7927,9343,16381],0,723552182408489006208514761314285896940346408960,361946166298348547971736801371048615184349487505⟩
private def state154 : State := ⟨98047,[103,7927,8191,9343,24571,98047],0,106409936034959784467327425958842311209220149272903680,53230520452493025994690277844350919906702244786195385⟩
private def pick154 (s : State) : Option Offer :=
  if s.den=53230520452493025994690277844350919906702244786195385 then some ⟨210943,2781929,524286,244637707807020569873188429634091,[(103,244637707807020569873188429634091),(7927,244637707807020569873188429634091),(8191,2596485192636209709384415760037910),(9343,244637707807020569873188429634091),(24571,865561109850149346823291254738877),(98047,244637707807020569873188429634091)]⟩ else 
  if s.den=771616547748772003710151480894402667190184633239278948894570731121735 then some ⟨524287,9165373,9165373,74253904761091220938498543906892,[(7927,74253904761091220938498543906892),(8191,649117583396643152748686355676436),(9343,74253904761091220938498543906892),(24571,865561109850149346823291254738877),(98047,74253904761091220938498543906892),(131071,162260592151167408613834878265715),(210943,74253904761091220938498543906892),(524287,649039583206376793321535588270083)]⟩ else none
private def state155 : State := ⟨786271,[73,383,7927,13183,16381,524287,786271],0,10341117121447185285882929476521132575682115867316922604868075520,5172923588387258393997477113538957392426752660340001348558810635⟩
private def state156 : State := ⟨13183,[73,383,6143,7927,8191,13183],0,62318544399779216112135287490088058046382080,31176795471716673475621360778617823923380005⟩
private def state157 : State := ⟨7927,[73,103,383,6143,7927],0,577005778930990127564729185845903360,288722278172878327877820109241938085⟩
private def pick157 (s : State) : Option Offer :=
  if s.den=71159520905572974289371927823767370986275662961349305 then some ⟨210943,1407609,524286,483489899426528906057540989623921,[(103,483489899426528906057540989623921),(383,483489899426528906057540989623921),(7927,483489899426528906057540989623921),(8191,2596485192636209709384415760037910),(9343,483489899426528906057540989623921),(24571,865561109850149346823291254738877),(131071,483489899426528906057540989623921)]⟩ else 
  if s.den=15010602818384279915522982570928960537957947172055906444615 then some ⟨210943,10367269,524286,65645517044255042183891361829576,[(383,433821700522497891289554474576538),(7927,65645517044255042183891361829576),(8191,2596485192636209709384415760037910),(9343,65645517044255042183891361829576),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,65645517044255042183891361829576)]⟩ else none
private def state158 : State := ⟨9343,[103,383,991,6143,8191,9343],0,5571078714723632567116029688037517557760,2787370583895891934201591855908045778115⟩
private def state159 : State := ⟨991,[73,103,383,991],1,11845825050186996435627540480,5929129313714618214950231485⟩
private def state160 : State := ⟨149503,[1487,1531,13183,16381,131071,149503],0,943804702640063366886353875785924801380789308536913920,472119062232419456363179612182593669022015536893621955⟩
private def state161 : State := ⟨8191,[73,103,1487,1531,8191],0,223000215267981048291918545084743680,111568181155688282929475194898820545⟩
private def pick161 (s : State) : Option Offer :=
  if s.den=136625987754099196480267479877059843408472385 then some ⟨131071,4982017,524286,136604257641408475106919389248077,[(103,3226312132443405897956543575312344),(1487,555434277964844825303153566735171),(1531,3472871487104277920285912938282848),(8191,2596485192636209709384415760037910),(9343,136604257641408475106919389248077),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=8691198427303372446265430017711573466948845131580647809286252076035403359751145 then some ⟨6090751,119084623,119084623,5714967362678529258364022488979,[(73,17781839485836183171706410193153),(13183,5714967362678529258364022488979),(16381,20286125313283573620623992977273),(195967,5714967362678529258364022488979),(1048573,5714967362678529258364022488979),(4194271,20282570392060316055143472046468),(6090751,5714967362678529258364022488979)]⟩ else none
private def state162 : State := ⟨126943,[73,3061,8191,79087,126943],0,90381685253722458582043531456714672589916820136263680,45212589812667665039825414105295449118796940112703835⟩
private def state163 : State := ⟨4943,[73,3061,3967,4943],0,1098924154570429232759297222814015160320,549804891196192124688479047895493647285⟩
private def state164 : State := ⟨524287,[73,103,3967,6121,24571,524287],0,107707070514945126707495680963147129315830579792445440,53878166078964680391903141586667963499543632724185345⟩
private def state165 : State := ⟨6143,[73,103,3967,6121,6143],0,8360529614639431783086499539345896154071040,4182354906888539859725931881260361919105485⟩
private def state166 : State := ⟨524287,[73,6121,7933,13183,524287],1,74626296732522609945278912883944598502322580467220480,37330272811100596807944431696522902238335603388725735⟩
private def state167 : State := ⟨7933,[73,103,6121,7933],1,10796295892342000613119838435086318373437440,5401045332304539590949994727989329497682535⟩
private def state168 : State := ⟨1048447,[73,103,3967,12241,1048447],1,143077649513118520758796202668589760126680007463403520,71571591314277168372363234516507113455367053477844515⟩
private def state169 : State := ⟨12241,[73,103,3967,8191,12241],1,136466138056554565184726569814229947624183562240,68264386577745149132348353819036263593073425245⟩
private def state170 : State := ⟨196583,[73,3967,6121,13183,196583],0,28891353504037655882678011190716703727589689466552320,14452317854985501718470102571097187103946232337353605⟩
private def state171 : State := ⟨2031103,[73,13183,262111,524287,783487,2031103],1,32139643339728740713672488867612949144571355274592892308186757605621760,16077170785500100780300991814402873651176035612658297281303504070414995⟩
private def state172 : State := ⟨524287,[73,3967,6121,13183,262111,524287],1,20196519927899859369889985508211305551907390814719710330880,10102896009763024385306071344020208305130494382514103947795⟩
private def state173 : State := ⟨262111,[73,3967,6121,13183,262111],1,38521804672050207843570681587622271636786252622069760,19269781645860043039987776435464179552669614891298285⟩
private def state174 : State := ⟨524287,[73,3967,6121,8191,316391,524287],0,24378957594570612203020969260903702944462989846519039918080,12195082890168413566356899247287972369982725822945316534395⟩
private def state175 : State := ⟨524287,[73,3967,6121,8191,13183,524287],1,77053015229748578355397637300891624770736901838602240,38544341938198032075365289301174724849893725873824845⟩
private def pick175 (s : State) : Option Offer :=
  if s.den=40411699672077912135320511471948736744696527211234037265715 then some ⟨1048573,7648703,7648703,154370210781670557293154387082963,[(73,88977795822622074216602372305937),(3967,335071667420876414343912425305838),(6121,135174880286330936424569709228120),(13183,88977795822622074216602372305937),(524287,108173126317961695085187050160780),(1048447,324558791698321576374343177838218)]⟩ else none
private def state176 : State := ⟨67108351,[73,3967,79103,12535807,16777183,33548287,67108351],0,470041357949333018931933202770749808140318448679843502616865691829156018423389114547799326720,235128144672885100902393714387526377085005977914759348659692320079307212203487133513701055815⟩
private def state177 : State := ⟨38273023,[3967,16381,79103,131071,12535807,16777183,38273023],0,7990646413504000375539707876210725066008272192943701989492116381487670763365628641280,3997150184935878092201417616210302227907628534699082114437864320434956545213438515385⟩
private def state178 : State := ⟨16777183,[73,3967,16381,79103,131071,12535807,16777183],0,208780116603903584298426690198577595175345229918171660266304444129830733086720,104437796432643381532768331788432343792326739769134048137192202466864364103495⟩
private def state179 : State := ⟨12535807,[73,3967,16381,79103,131071,524287,12535807],0,12444288421936815159112917292829213482748072019605415322756455679918080,6224990001756753892043040347621668297492298901975024540007234973050265⟩
private def pick179 (s : State) : Option Offer :=
  if s.den=230745731963648733136127528412397290002535520916897812465325563427081736276455 then some ⟨37067647,2120006113,2120006113,321020175210163144905398305738,[(16381,321020175210163144905398305738),(79103,8401881272548225691789904737082),(131071,10141282475904666512092000695347),(524287,321020175210163144905398305738),(12535807,321020175210163144905398305738),(37067647,9180037138612429380149325032180)]⟩ else none
private def state180 : State := ⟨524287,[73,3967,6121,16381,79103,131071,524287],0,992699347496133887748832567699602090487352073325103202183413760,496576726313411963987882100260610928159016719224779429039329895⟩
private def pick180 (s : State) : Option Offer :=
  if s.den=496576726313411963987882100260610928159016719224779429039329895 then some ⟨20250367,364898857,364898857,1865077735340445111141439434171,[(73,17781839485836183171706410193153),(3967,1865077735340445111141439434171),(6121,1865077735340445111141439434171),(16381,20286125313283573620623992977273),(79103,8401881272548225691789904737082),(131071,10141282475904666512092000695347),(524287,1865077735340445111141439434171)]⟩ else 
  if s.den=8331158610901027874214107778496617233523676598493742615628351845785785 then some ⟨33548287,522837089,522837089,1301676465117563469042168917102,[(73,17781839485836183171706410193153),(3967,1308872417067465528179349043408),(6121,1301676465117563469042168917102),(16381,2223136917148706425048190655177),(79103,8401881272548225691789904737082),(131071,10141282475904666512092000695347),(16777183,1301676465117563469042168917102)]⟩ else none
private def state181 : State := ⟨4194271,[73,16381,79103,783487,2031103,4194271],0,12637725576544757322245300365100690571984336321588494963179039518379349114880,6321752688401683842523035662108630260812840287576971276901258079138562760135⟩
private def state182 : State := ⟨131071,[73,3967,6121,16381,79103,131071],0,1893423743240611815927186141394809895491317888879972843520,947146746559445425860038681601128634047795805016678706585⟩
private def state183 : State := ⟨79103,[73,3967,6121,16381,79103],0,14445676752018827941339005595358351863794844733276160,7226211340109142570515512062936337054327775060972135⟩
private def pick183 (s : State) : Option Offer :=
  if s.den=1150433721707818343520282366137389573333462538184752348987941309175705 then some ⟨5062591,99134345,99134345,6865075205186224077303877025299,[(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(79103,33607527579594212120746322059737),(149503,6865075205186224077303877025299),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744)]⟩ else none
private def state184 : State := ⟨1048573,[3967,6121,16381,90227,131071,1048573],0,1187297921389109530476580286586595422772499750691252560222152745287680,593920881569237865349131181427095353460841832324842319956019480152015⟩
private def state185 : State := ⟨131071,[3967,6121,16381,90227,131071],0,2159686457133822852541946692528455037044784467003719024640,1080340941580206596956799490851485193535396534887929277765⟩
private def state186 : State := ⟨33548287,[103,131071,149503,12535807,16248703,33548287],1,3104243546937788618541010638440197507063467011614878983405015247901751009163167662080,1552831490860519076282183643594804354693445921749294406514558187620706260767833584185⟩
private def state187 : State := ⟨54001663,[16381,131071,149503,12535807,16248703,54001663],1,4996806901022868585171196417458709960701391744231800807913035959750526256615249674240,2499545889339665275978525342456940746723906796642993039507029847508582221082545003065⟩
private def state188 : State := ⟨12535807,[103,16381,126943,131071,149503,12535807],1,5694645543204364252665271085766372057169196444284662957518527439831040,2848624987978672374966149790457182940501422419751766814532119598214585⟩
private def state189 : State := ⟨149503,[103,6121,16381,126943,131071,149503],1,454270322519646460177538702392887004744265103955378301703290880,227239059119103570672885263027516532481827649368865268469123655⟩
private def state190 : State := ⟨67108351,[73,16381,210943,12535807,16248703,16777183,67108351],1,77066448926692265006913038325165780164336346301575805360497247390313020387404714596347735273635840,38550843872968420582873661030825421409769421510160902039690868396441263769592379154092732954780505⟩
private def state191 : State := ⟨67108351,[524287,12535807,16248703,30797677,33548287,67108351],1,4746075219891786323361235748174803338620871435030169198459929372541221553821411551214168827021081853296640,2374122680758105496652965582993419609491679199613673593757307331928554115377292835663022095626620845437765⟩
private def state192 : State := ⟨16248703,[73,16381,131071,210943,524287,12535807,16248703],1,68449409603052994317413649554228903571251941701805490519356656982883921323496570880,34240356681277396540049030067383927341622324529853590261963210980520913609571772985⟩
private def state193 : State := ⟨67108351,[126943,12535807,16777183,30797677,33548287,67108351],1,4900438659105671396051952858179110147852817449677537001947647745329635003088721705709300496704036342333440,2451339696437882743665921586392605525759836887240300421808066938943194131807809887872739629210486375160165⟩
private def pick193 (s : State) : Option Offer :=
  if s.den=2826180640213706258756044290351097985059879945317099325388966084168313562921197144885394193256231726989972430562181380486285 then some ⟨2147483647,40592208713,40592208713,133124632702050299277909510849,[(126943,163610340421490694294788690209),(12535807,106034497515725403942850222522),(16777183,16765895609516815575572033665),(30797677,97062078533186949499687589664),(33548287,52828449778380165353793954850),(536866807,16765895609516815575572033665),(2147483647,16765895609516815575572033665)]⟩ else none
private def state194 : State := ⟨33548287,[73,126943,131071,210943,12535807,16777183,33548287],1,2371048346551365400054142430936368442666752225782132298374044346812366230370797274519306240,1186066312371482568651182480814810126062347631828663823184434253923140051403486739819737895⟩
private def state195 : State := ⟨16777183,[73,16381,126943,131071,210943,12535807,16777183],1,70675688325775830947145274028181957978504066311286355308922003614979286882561556480,35354005179801954378510666753709664104827397948177318954748248514838926094899770585⟩
private def state196 : State := ⟨16777183,[73,6121,16381,131071,210943,16248703,16777183],1,91608641389672452498810064950166458622623363112171456890014763773242889384220426240,45825269169114007220753271521570368805861581589660932641350870341878173695157893465⟩
private def pick196 (s : State) : Option Offer :=
  if s.den=128303951363842067789982240208973493956816840272033074454199694101158178594639479182793583158201895293998673266676023722765 then some ⟨536866807,8684619005,2147483646,78364374240257984342831768803,[(16248703,327220701138576226478229171882),(16777183,78364374240257984342831768803),(30797677,690560134639981527874967922311),(33548287,78364374240257984342831768803),(75214847,565517283254022551420926839838),(536866807,78364374240257984342831768803)]⟩ else none
private def state197 : State := ⟨524287,[73,6121,16381,126943,131071,210943,524287],1,336045935916131253990367470597488767399537124256485069061256736931840,168099833143991125448599384356711045832144988149616961692924622521785⟩
private def pick197 (s : State) : Option Offer :=
  if s.den=168099833143991125448599384356711045832144988149616961692924622521785 then some ⟨16777183,1086688789,1086688789,7988602826754180496012434892685,[(73,19594602176685472053063594678099),(6121,4414721800270407598041025942781),(16381,20286125313283573620623992977273),(126943,5972813455322008289651676866461),(131071,10141282475904666512092000695347),(210943,2503322804468200935987566677828),(524287,626273815218201286630508539151)]⟩ else none
private def state198 : State := ⟨2350463,[16381,126943,131071,240607,524287,2350463],0,900938482099276059685667207936926190420624231057387957183091189200789176320,450675388121925865319901314252712614528564286075730351341832667381076400295⟩
private def pick198 (s : State) : Option Offer :=
  if s.den=3469940448839882811738950536687563316691362021190058008919387301385209401188529785 then some ⟨16777183,128007163,128007163,5316614460410132883944543125791,[(16381,20286125313283573620623992977273),(126943,5316614460410132883944543125791),(131071,10141282475904666512092000695347),(524287,5316614460410132883944543125791),(2350463,18096561454993118295017455201870),(7699423,11048957109185180910587569939311)]⟩ else 
  if s.den=56382031780885950362751120802326820126612884147796959139702475202179756152720267483118855 then some ⟨16777183,1018877605,1018877605,667955336835455252671638822471,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,667955336835455252671638822471),(2350463,18096561454993118295017455201870),(7699423,11048957109185180910587569939311),(16248703,667955336835455252671638822471)]⟩ else 
  if s.den=58215825909288851631098921381955463588217935148755480996256193003215811617060381703895655 then some ⟨16777183,1008502597,1008502597,674826952222391676128474277855,[(16381,20286125313283573620623992977273),(126943,2617765465623473178898204637813),(131071,10141282475904666512092000695347),(2350463,18096561454993118295017455201870),(7699423,11048957109185180910587569939311),(16777183,674826952222391676128474277855)]⟩ else none
private def state199 : State := ⟨7699423,[6121,16381,126943,3145721,4194271,7699423],0,38938274368029140242791800729802640799967623648900995245108861047739422806127404992430080,19478041716058145544343527835633598801565315083979560951819653191283895679104801063857745⟩
private def state200 : State := ⟨524287,[6121,16381,126943,131071,240607,524287],1,383302395654337211582762896150260625315097032355053281897995965562880,191738984243498351312018659409959916207387347120856763685211240245465⟩
private def pick200 (s : State) : Option Offer :=
  if s.den=191738984243498351312018659409959916207387347120856763685211240245465 then some ⟨4194271,268218505,268218505,7933894567557871049207950712371,[(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(131071,10141282475904666512092000695347),(240607,88391665483704741333407782410620),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=804205261181962073455811814622071987711074735795943019078734633835586731015 then some ⟨7699423,381024085,381024085,7933894567557871049207950712371,[(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(240607,1786146232309374686712387787412),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=77620670011883988860359964105726641775241379571473938100914693710239718793049898229981415 then some ⟨16248703,201544013,201544013,6980708141038094392832055879573,[(16381,20286125313283573620623992977273),(126943,6980708141038094392832055879573),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(7699423,11048957109185180910587569939311),(12535807,3376754901877819247981081010150)]⟩ else 
  if s.den=1261235213684109405447297529844612801393289929967147292442146886433653249471786260519193707854745 then some ⟨16248703,730473241,730473241,1131034647333992133265927999835,[(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(7699423,11048957109185180910587569939311),(12535807,1131034647333992133265927999835),(16248703,931676474432109864140456877960)]⟩ else none
private def state201 : State := ⟨240607,[6121,16381,126943,131071,240607],1,731091300305056021848226349163552523260301651678186954303733760,365713786997385690112512153476931368138800594180013549230118695⟩
private def state202 : State := ⟨524287,[73,103,6121,126943,131071,393143,524287],0,626301025057889798803421898042035440545944057089519332102447657123840,313294457278639741694385249873901720804136553837315583692473629710785⟩
private def state203 : State := ⟨783487,[73,103,16381,126943,131071,524287,783487],1,1248141488921504493734853936606328122119275932993898730415019712839680,624358399996616028521196654316504776958181974895488091408126525771065⟩
private def state204 : State := ⟨131071,[73,103,6121,16381,126943,131071],1,3038516176956111275802244103120230928565557469735781662720,1519963205548407528095658702685006538208782762679446355385⟩
private def pick204 (s : State) : Option Offer :=
  if s.den=1057585055286345958573285405420359087542832174289508532994115115185294902055 then some ⟨4194271,58231917,58231917,11687142874617659022400880514780,[(73,17781839485836183171706410193153),(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(210943,11687142874617659022400880514780),(786431,11687142874617659022400880514780),(4194271,20282570392060316055143472046468)]⟩ else none
private def state205 : State := ⟨210943,[6121,16381,126943,149503,210943],1,731091300305056021848226349163552523260301651678186954303733760,365713917249132641915072258843019584128557574450614905865388615⟩
private def state206 : State := ⟨126943,[73,103,6121,16381,126943],1,23182038703583612638872101616823050907635173566709760,11596487442290113969494844036323874375024092001124935⟩
private def pick206 (s : State) : Option Offer :=
  if s.den=6079887611655956982724543295272135124458256122993788796345 then some ⟨524287,2859231,2859231,865385010543693560681496401286239,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6121,868636751444029538404960924462641),(16381,238023697225539638779360329705273),(126943,238023697225539638779360329705273),(524287,649039583206376793321535588270083)]⟩ else none
private def state207 : State := ⟨783487,[3967,16381,131071,149503,210943,524287,783487],1,310078482705540268924669597824523122087461293203181335402230191661745438720,155110153302581431088949824134885588813105250614312276647677387136724190695⟩
private def state208 : State := ⟨1048573,[3967,6121,16381,131071,149503,210943,1048573],1,414990701739502305009670216862608627343032232860276948195834679014258114560,207590322212044001931408413850631071758081770281320898574303110150029668405⟩
private def state209 : State := ⟨1265657,[3967,6121,16381,131071,149503,524287,1265657],0,500905326264255082000821293808444144205108547205511868213062433525748203520,250567337171497812124192191529772529321390593815543376118645770473926088145⟩
private def state210 : State := ⟨2031103,[6121,16381,131071,149503,210943,524287,2031103],1,803843385651284591945214373187311370900806371597464700238946035172124917760,402105839284293233236874708386786920644585696812431486464903034824524100455⟩
private def pick210 (s : State) : Option Offer :=
  if s.den=945134897321677725873644237698932345859034830686838148970755381942755390727760665 then some ⟨4194271,146407885,146407885,4648415854391154731364019191068,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,4648415854391154731364019191068),(210943,4648415854391154731364019191068),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(2350463,18096561454993118295017455201870)]⟩ else 
  if s.den=1686540860640771863661659720020157164438887095155173823166635316776491523339493305 then some ⟨4194271,117854301,117854301,5774627892807042544223729389932,[(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(149503,5774627892807042544223729389932),(210943,5774627892807042544223729389932),(524287,40564901414425672137713545389419),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else none
private def state211 : State := ⟨210943,[3967,6121,16381,131071,149503,210943],1,754865128825185143809008098354905756308090639090963893326970880,377606396947929893798401140975189021145822690820419765774263655⟩
private def state212 : State := ⟨149503,[103,3967,6121,16381,131071,149503],1,3578509598875460519422254713833556566236018275423637995520,1790087355105075275303760451758005817428512398232791634585⟩
private def state213 : State := ⟨131071,[73,103,3967,6121,16381,131071],1,23935878631176828174645860403959469754896312308858880,11973588189568605815961956962455641809385178880910695⟩
private def pick213 (s : State) : Option Offer :=
  if s.den=6277596631144355637433246529974981077317127279936025549465 then some ⟨524287,3115535,3115535,865385010543693560681496401286239,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(3967,335071667420876414343912425305838),(6121,868636751444029538404960924462641),(16381,218442332967492558076461736062518),(131071,218442332967492558076461736062518),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1324215066163483811227081322772512433392506779811545037480795495 then some ⟨783487,9878569,9878569,865385010543693560681496401286239,[(73,68893048562183138765012342867023),(3967,335071667420876414343912425305838),(6121,125132506656111468698774694508663),(16381,68893048562183138765012342867023),(131071,162260592151167408613834878265715),(210943,221098726737944713294187461916824),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2467993172357985408367418840533953985679687370215888892593318495 then some ⟨524287,3496735,3496735,194628627517348877431875510973390,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(3967,335071667420876414343912425305838),(6121,868636751444029538404960924462641),(131071,194628627517348877431875510973390),(393143,194628627517348877431875510973390),(524287,649039583206376793321535588270083)]⟩ else none
private def state214 : State := ⟨16381,[73,103,3967,6121,16381],1,182616261529364228627364047271419294394655703040,91351925212812947303079681717966917238635387545⟩
private def pick214 (s : State) : Option Offer :=
  if s.den=19270049160166401542953537300633095423069464554904935 then some ⟨210943,3629149,524286,1204474523182298855827206010576323,[(73,187527360778484687987941309343744),(3967,335071667420876414343912425305838),(6121,868636751444029538404960924462641),(16381,526616873417089983133650918633828),(210943,268858494662798156421155991384522)]⟩ else 
  if s.den=1510434230582198352266194192448817254232285868744157118954546535 then some ⟨524287,23896585,23896585,865385010543693560681496401286239,[(3967,335071667420876414343912425305838),(6121,868636751444029538404960924462641),(16381,28479581238987785364592857718521),(149503,28479581238987785364592857718521),(210943,198751812718206479451428974863988),(524287,649039583206376793321535588270083)]⟩ else none
private def state215 : State := ⟨149503,[103,6121,8191,95203,131071,149503],0,494998532518470214199377303854219735071339903823188207735930880,247616541091905129517632605675951620776511036803065304423539855⟩
private def pick215 (s : State) : Option Offer :=
  if s.den=247616541091905129517632605675951620776511036803065304423539855 then some ⟨262111,3859173,524286,176349889948410430661374655881853,[(103,176349889948410430661374655881853),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(95203,893572840387852408316394766516115),(131071,176349889948410430661374655881853),(149503,176349889948410430661374655881853)]⟩ else 
  if s.den=27385070302555972494031284262039708025931612337358510528066399478141607055 then some ⟨524287,21739105,21739105,31306014384763168811537973383152,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(95203,893572840387852408316394766516115),(131071,162260592151167408613834878265715),(149503,31306014384763168811537973383152),(210943,31306014384763168811537973383152),(524287,649039583206376793321535588270083)]⟩ else none
private def state216 : State := ⟨95203,[73,103,6121,8191,95203],0,25260455218410155860905027953638388230342362015989760,12636393234538751831810350688817165059820720594312335⟩
private def pick216 (s : State) : Option Offer :=
  if s.den=1656264697644228741347214475133954641555761669017112060785 then some ⟨240607,2750025,524286,247475835253089308979645354083522,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(95203,893572840387852408316394766516115),(131071,247475835253089308979645354083522)]⟩ else 
  if s.den=1889178697743247015111142859030232627938377191011477019505 then some ⟨210943,1156399,524286,588520686927156567003905412287227,[(103,588520686927156567003905412287227),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(95203,893572840387852408316394766516115),(149503,588520686927156567003905412287227)]⟩ else 
  if s.den=349377444115166543386005463028181793953697033747476669438170255 then some ⟨262111,1726741,524286,394132492274103022356421266920480,[(73,394132492274103022356421266920480),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(95203,893572840387852408316394766516115),(131071,394132492274103022356421266920480),(210943,394132492274103022356421266920480)]⟩ else 
  if s.den=91575671254470417853449277919779758194997483212584857303108243708305 then some ⟨524221,4348733,524286,156497245023292284655496029501820,[(73,156497245023292284655496029501820),(6121,868636751444029538404960924462641),(95203,893572840387852408316394766516115),(131071,162260592151167408613834878265715),(210943,156497245023292284655496029501820),(262111,156497245023292284655496029501820)]⟩ else none
private def state217 : State := ⟨8191,[73,103,3967,6121,8191],1,11147372819519242377448666052461194872094720,5576700153398018881819161328244119238058445⟩
private def pick217 (s : State) : Option Offer :=
  if s.den=5576700153398018881819161328244119238058445 then some ⟨79103,767237,131070,887033255489342832692830526764920,[(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(3967,5361225865685722037834201563419014),(6121,887033255489342832692830526764920),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=17397190189849361273775138127306436158059742539805595 then some ⟨149503,1894837,524286,359167956843716333872913192461165,[(73,1414272158304192179178302317613727),(103,3226312132443405897956543575312344),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(23801,359167956843716333872913192461165),(131071,359167956843716333872913192461165)]⟩ else 
  if s.den=548648425233971027549950891664151998796882111239656360734585755 then some ⟨210943,2863925,524286,237633574148023054698272201563776,[(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(23801,237633574148023054698272201563776),(131071,237633574148023054698272201563776),(149503,237633574148023054698272201563776),(210943,237633574148023054698272201563776)]⟩ else none
private def state218 : State := ⟨97927,[103,3967,9343,97927],1,15243148213046345445889421212500897698417132741591040,7625109153709980253192153326183944302200412034720395⟩
private def state219 : State := ⟨786431,[103,9343,12241,126943,131071,786431],0,2036812582695218641982698862664042013946756221201956233470279680,1018871958888022332985672151159280580666216425349360335390407555⟩
private def pick219 (s : State) : Option Offer :=
  if s.den=2835745860020337482459571068027626477867072976882291923046369129251511955742365395 then some ⟨2147483647,12162606577,12162606577,55955500125183151924519346793,[(9343,55955500125183151924519346793),(12241,131087785968594742770653182118),(126943,163610340421490694294788690209),(131071,81000134795825976843103299844),(1296038287,262555798387068993935087043742),(2147483647,55955500125183151924519346793)]⟩ else none
private def state220 : State := ⟨524287,[103,9343,126943,146891,524287],0,1521766529832285851837781785758699846967910333479806289911480320,761231321241412717516706657590337411751792181385707243454715935⟩
private def state221 : State := ⟨210943,[9343,12241,126943,210943],1,4168186505985409421209851560083952097823538199738691092480,2085054881830247069439051285928038767314155299409562250365⟩
private def state222 : State := ⟨126943,[103,9343,12241,126943],1,19759682692967846543205076039536332381217470986321920,9884446897172445018033550702929411107807110448839555⟩
private def state223 : State := ⟨33554167,[103,3967,9343,9401023,16777183,33554167],0,34877317121615524818733332500804062458545717015856082545438558471669102157331243458111733760,17446632405434725680977663761541840805076252997579596456898419046272775362727749600187716535⟩
private def state224 : State := ⟨146891,[103,3967,9343,131071,146891],0,2996924883870615885425427325747376494690395634058731192320,1499151125766180884026380394530317740520176517616025345985⟩
private def state225 : State := ⟨391711,[3967,9343,131071,210943,391711],1,1685822193875208526227150244806545566122588844349026647020666880,843298083889663985785977001077958693090356911219524293700725955⟩
private def state226 : State := ⟨786431,[3967,9343,12241,131071,210943,524287,786431],0,1774499923919204017317041557566172793047216227432441105723298771107840,887656749535738404578807084288309749004266475895242119307500929368285⟩
private def pick226 (s : State) : Option Offer :=
  if s.den=40103563273477578303648195081880400297093432821104945089232949232744021689024505946357342885623855 then some ⟨519962623,4355035871,2147483646,156270752756304203338386053644,[(3967,156270752756304203338386053644),(12241,424172605588365978538876031354),(210943,156270752756304203338386053644),(786431,156270752756304203338386053644),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(306151423,156270752756304203338386053644)]⟩ else 
  if s.den=22389867717574236005835316360920237047879460059810198516289804265828458730102019078089804712550562671839685925326095 then some ⟨1073733343,13304390493,2147483646,51153394377589164086086721784,[(12241,424172605588365978538876031354),(210943,51153394377589164086086721784),(786431,51153394377589164086086721784),(1048573,316913557049165736464488099147),(306151423,51153394377589164086086721784),(519962623,163609051897441633684896732047),(1073733343,51153394377589164086086721784)]⟩ else none
private def state227 : State := ⟨1048573,[3967,9343,12241,131071,210943,1048573],1,2365995385772266938850656552865844815949365880920085271190264747130880,1183540451522050664463142323730175715914874555337851273371248300245655⟩
private def state228 : State := ⟨524287,[3967,9343,12241,131071,210943,524287],1,2256393335875452699428611192787390127877828251434887066807173120,1128715360324985160273192542369654488447513482931423251763347235⟩
private def state229 : State := ⟨783421,[103,3967,9343,131071,524287,783421],1,3282541843312102186336749356953683362803301399903945702803199722782720,1642026998040436339707886142211526238400630459593939633401498813861495⟩
private def pick229 (s : State) : Option Offer :=
  if s.den=1642026998040436339707886142211526238400630459593939633401498813861495 then some ⟨1048573,10537881,10537881,123305117657745547586021474185810,[(103,64582693033056354206955764148745),(3967,335071667420876414343912425305838),(9343,94846675712624059208624612198804),(131071,162260592151167408613834878265715),(524287,93041134978177842584352626135751),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=1721785175416254454036517295797166702378464282907796063214709815747189396635 then some ⟨2031103,14618853,14618853,98613020615302775043798210743063,[(103,46553907741043495473054501256942),(3967,46553907741043495473054501256942),(9343,91080330809945343373451013654544),(131071,162260592151167408613834878265715),(783421,108588637370448275547773851864330),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=3497123035143480670356932389045512680701005940406873307383586750893563625073538405 then some ⟨2031103,36543929,36543929,99789784781881193677395809769121,[(103,44200379407886658205859303204826),(9343,89903566643366924739853414628486),(131071,162260592151167408613834878265715),(783421,108588637370448275547773851864330),(1048573,54086597546400927143401698345461),(2031103,41883942961642199473090985602744)]⟩ else none
private def state230 : State := ⟨131071,[103,3967,9343,12241,131071],1,20402233504007133713377361093506634089605939289128960,10205874599302754314603211868190139222417823540012835⟩
private def state231 : State := ⟨12241,[103,3967,9343,12241],1,155656688720757550913828743694356034008834375680,77865237919164073781410166003083361097556465885⟩
private def pick231 (s : State) : Option Offer :=
  if s.den=8611480497783530760223028300460471717218251809564459352285 then some ⟨524287,3157573,3157573,865385010543693560681496401286239,[(3967,335071667420876414343912425305838),(9343,352725152523215202025161471764640),(12241,434353302010457266972471586144099),(210943,268858494662798156421155991384522),(524287,649039583206376793321535588270083)]⟩ else none
private def state232 : State := ⟨131071,[6121,9343,13183,126943,131071],1,2789232466674765069314744647950313313622808767542832660480,1395263841553403645001079930995278236857609562445399354515⟩
private def state233 : State := ⟨9343,[103,3967,6121,9343],1,12714972122264135836777384716088550400983040,6361019354559600831746602892172482729969485⟩
private def state234 : State := ⟨1048573,[73,9887,126943,131071,783421,1048573],0,462378000452596321566520987821974358349692424117544829072729306011776733298032640,231294820314093126406147547928900183795910370696358769596264363350539435768614245⟩
private def pick234 (s : State) : Option Offer :=
  if s.den=12838248824865672296068912434681821548737112289433303423533913675472462687108093062839193841255978452623954211422952035 then some ⟨647954431,4277349645,2147483646,159108978766190372292267730866,[(73,159108978766190372292267730866),(1048573,316913557049165736464488099147),(4194271,159108978766190372292267730866),(16248703,327220701138576226478229171882),(200555743,424174299692221682172916247037),(647954431,159108978766190372292267730866)]⟩ else none
private def state235 : State := ⟨126943,[73,9887,12241,126943],0,20910075178517344458391672932249064060945885393059840,10459972864427267889681870469855837270993139356488995⟩
private def state236 : State := ⟨12241,[73,3967,9887,12241],0,164718893201075627508126992471082241468252815360,82398973274834121532356021756661157141340123965⟩
private def state237 : State := ⟨783421,[3967,13183,28031,131071,783421],0,247633161519394427631361218578781288844292024553300591349167166586880,123873297554927275624914161938558061025420948868200487883541216767735⟩
private def state238 : State := ⟨524287,[3967,12241,13183,28031,131071,524287],0,423073750476647381142864598647635648977092797144041325026344960,211634180924531001931494379647534916816829182883889912449458595⟩
private def state239 : State := ⟨28031,[3967,12241,13183,28031],0,6156533352283402653743754470599169857117417226895360,3079712030616467741626213887669176995419485669155235⟩
private def pick239 (s : State) : Option Offer :=
  if s.den=632477333995536490128156456776217086931792509835367102528323395 then some ⟨524287,7159453,7159453,95058202608757530348582386791776,[(3967,335071667420876414343912425305838),(13183,95058202608757530348582386791776),(28031,379359845216884521097061851715088),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else none
private def state240 : State := ⟨13183,[73,3967,12241,13183],1,219625190934767503344169323294776321957670420480,109868075723893822611616206616573686112499934685⟩
private def state241 : State := ⟨23801,[73,103,12241,23801],0,396504762942152314517439186366980128582863421440,198359255882909570809305722042105006687674349195⟩
private def state242 : State := ⟨6121,[73,103,3967,6121],1,1360763283632720016778401617732079452160,680832639897206553756459690910037753395⟩
private def pick242 (s : State) : Option Offer :=
  if s.den=204026425077497130497988041734077251742403921795 then some ⟨79103,337523,131070,2016350689706707178256738695921572,[(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(3967,5361225865685722037834201563419014),(24481,2016350689706707178256738695921572)]⟩ else none
private def state243 : State := ⟨63463,[73,103,3061,24571,63463],0,16896650009864135617099448469792818762302113227735040,8452387289028867208372182041889105493763263136131565⟩
private def state244 : State := ⟨7933,[73,103,3061,6143,7933],0,10835093427401053865894852555565230331002880,5420457682788235044470808301590990214713905⟩
private def state245 : State := ⟨13183,[73,3061,3967,6143,8191,13183],0,147495103270763827605736044122806881375706152960,73781874037732018848480994818405159534690129605⟩
private def pick245 (s : State) : Option Offer :=
  if s.den=9366092435971815668682722925232806166812169122447515 then some ⟨16248703,116234845,116234845,5855083592548146185653271313465,[(73,17781839485836183171706410193153),(3061,6785927433297606424996452457794),(6143,27047617235871534684335614133289),(8191,6785927433297606424996452457794),(13183,5855083592548146185653271313465),(126943,5855083592548146185653271313465)]⟩ else 
  if s.den=40556946754709134822296014045447000461145362956806190315845 then some ⟨1048573,6803149,6803149,100036723264752385538924579612109,[(73,100036723264752385538924579612109),(3061,100036723264752385538924579612109),(3967,335071667420876414343912425305838),(6143,432762391750938840960004740452178),(13183,100036723264752385538924579612109),(524287,100036723264752385538924579612109),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=40561385616273462902202839454330177601069841326718360104805 then some ⟨24285973,252648461,252648461,2693722064041692013024964418302,[(73,18313984668009495356713433104590),(3061,6785927433297606424996452457794),(3967,3253366609846332018757635314097),(6143,27047617235871534684335614133289),(8191,6785927433297606424996452457794),(13183,3785511792019644203764658225534),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=152186854262652549171171966043399073261099392856420304323045 then some ⟨16248703,299399301,299399301,2273100610351381304416436212267,[(73,18804117667756970713884032655505),(3061,6785927433297606424996452457794),(6143,27047617235871534684335614133289),(8191,6785927433297606424996452457794),(13183,3295378792272168846594058674619),(16248703,2273100610351381304416436212267)]⟩ else 
  if s.den=5315185587392591720607189596785576380804767622653173328532183185 then some ⟨2031103,68871365,68871365,9881679183240769613419876531612,[(73,17781839485836183171706410193153),(3061,14011478186705414280448590133917),(3967,14011478186705414280448590133917),(6143,27047617235871534684335614133289),(13183,9881679183240769613419876531612),(524221,9881679183240769613419876531612),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=985072715919405680659399799511197426304786937574966272109571400265 then some ⟨24285973,262504937,262504937,2592578797258494711384225184548,[(73,18644378574303414010400138169365),(6143,27047617235871534684335614133289),(8191,2592578797258494711384225184548),(13183,3455117885725725550077953160760),(4194271,20282570392060316055143472046468),(24285973,2592578797258494711384225184548)]⟩ else none
private def state246 : State := ⟨149503,[103,3061,6143,16381,126943,131071,149503],0,455902786925956852553217541245001267093885135364561301154037760,228055798099763639053019795912111429347470552209269620030358865⟩
private def pick246 (s : State) : Option Offer :=
  if s.den=956527820351693738134548392420087516880644660485325498474353307062415 then some ⟨4194271,68366423,68366423,9954663473352656272900941663477,[(103,12602662744748058438030096460060),(3061,9954663473352656272900941663477),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(149503,9954663473352656272900941663477),(4194271,20282570392060316055143472046468)]⟩ else none
private def state247 : State := ⟨33548287,[73,3061,131071,210943,1572607,16248703,16777183,33548287],0,4850485016564243957555362212473189806510875643651455412050540375798810827074499353859845961809920,2426351490149744923274506174078279537530243444807306740872354944630481581037962135730297582595855⟩
private def state248 : State := ⟨16248703,[73,3061,16381,131071,210943,524287,1572607,16248703],0,8617786631556912988227495314984532572275780488435274306814995405826166569576693760,4310864013281364421201242973074625319568055871365312906521891287126801782708478255⟩
private def state249 : State := ⟨524287,[73,3061,6143,16381,126943,131071,210943,524287],0,337253549537522120959950627139982193221619747048651464278399443271680,168704014867429747366565270070785158396808799575738767469308275796655⟩
private def pick249 (s : State) : Option Offer :=
  if s.den=707590357142029433916911081865062137094141640605333415972263091233911963505 then some ⟨4194271,140987913,140987913,4827114036661262777375456397199,[(73,18374523100429192545062717286136),(3061,5419797651254272150731763490182),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(210943,4827114036661262777375456397199),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state250 : State := ⟨7699423,[3061,6143,16381,126943,1048573,4194271,7699423],0,13026067609559568640515780446689939294076068806427513600454581415512959475163169785118720,6516012317587499726609187014909906560995094740876741853606114340618796692654804053102355⟩
private def state251 : State := ⟨240607,[3061,6143,16381,126943,131071,240607],0,733718547708961809577834480441173914229221389727340844044779520,367028229623417790289358300736609932115120413338968017141091185⟩
private def pick251 (s : State) : Option Offer :=
  if s.den=1269244383392097236474637120200186387729162670727206340629461215792573006266447215 then some ⟨7699423,69767785,69767785,9754713208135773938168586187215,[(3061,9754713208135773938168586187215),(16381,20286125313283573620623992977273),(126943,41884252283159413405867694223424),(240607,9754713208135773938168586187215),(524287,40564901414425672137713545389419),(1572607,9754713208135773938168586187215),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1553550621213436071872605993964125484737417954366024954898268218867783386589661005 then some ⟨16248703,117360135,117360135,5798943004299346851694991786296,[(3061,5798943004299346851694991786296),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(126943,5798943004299346851694991786296),(131071,10141282475904666512092000695347),(1048573,5798943004299346851694991786296),(7699423,11048957109185180910587569939311)]⟩ else 
  if s.den=25243182639562622341344628631942867656229337327361092782730355502721608517029584540926515 then some ⟨16248703,293632145,293632145,2317746014632958278211498999415,[(3061,2317746014632958278211498999415),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(1048573,2317746014632958278211498999415),(7699423,11048957109185180910587569939311),(16248703,2317746014632958278211498999415)]⟩ else 
  if s.den=158789627852417037981044942558582024532651208037059740595255457204634384050554987746098708592335 then some ⟨16248703,221829009,221829009,3067969950863716507549962569880,[(3061,3067969950863716507549962569880),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(1572607,3067969950863716507549962569880),(4194271,20282570392060316055143472046468),(7699423,11048957109185180910587569939311),(16248703,3067969950863716507549962569880)]⟩ else none
private def state252 : State := ⟨126943,[73,103,3061,6143,16381,126943],0,23265345605164605693111759610219017441442421821931520,11638167351411235111028725194435151165785492103073105⟩
private def state253 : State := ⟨131071,[73,103,3061,3967,6143,16381,131071],0,24021894529557404819507377706946583171199435286773760,12016623468145718922962637088770626962106380308027185⟩
private def pick253 (s : State) : Option Offer :=
  if s.den=941892740980840054419626050584696792720333483580357650889428785 then some ⟨524287,11878001,11878001,57296234765586981086021900054019,[(103,134911586076679767392671581077529),(3061,134911586076679767392671581077529),(3967,335071667420876414343912425305838),(6143,432762391750938840960004740452178),(16381,57296234765586981086021900054019),(131071,162260592151167408613834878265715),(149503,57296234765586981086021900054019),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1774817384773518237404560145502544864445748943271834892550039348170931179743286361578995 then some ⟨16248823,128982929,128982929,5276393853964015090142271578153,[(3061,5276393853964015090142271578153),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(149503,5276393853964015090142271578153),(210943,5276393853964015090142271578153),(1048573,5276393853964015090142271578153),(2031103,5276393853964015090142271578153),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2661798695004094321301495572304761396337151451002353155067353183048813549254606341402705 then some ⟨4194271,63703559,63703559,10683307879892188235931201502628,[(3061,10683307879892188235931201502628),(16381,20286125313283573620623992977273),(149503,10683307879892188235931201502628),(210943,10683307879892188235931201502628),(524287,40564901414425672137713545389419),(1572607,10683307879892188235931201502628),(2031103,41883942961642199473090985602744),(4194271,20282570392060316055143472046468)]⟩ else none
private def state254 : State := ⟨8191,[73,103,3061,3967,6143,8191],0,11187431983522741778347697521450764667453440,5596743839621635352232496003823496892565435⟩
private def pick254 (s : State) : Option Offer :=
  if s.den=5596743839621635352232496003823496892565435 then some ⟨24571,761893,131070,893255002791569061438744305123602,[(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(3061,893255002791569061438744305123602),(3967,5361225865685722037834201563419014),(6143,893255002791569061438744305123602),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=18024568416812676860760329400414081868378967739975335 then some ⟨149503,2018077,524286,337234274927010677455195820012585,[(73,1414272158304192179178302317613727),(103,3226312132443405897956543575312344),(3061,337234274927010677455195820012585),(3967,337234274927010677455195820012585),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(131071,337234274927010677455195820012585)]⟩ else 
  if s.den=2288092788535451638735498495076764794617631301815688950905 then some ⟨210943,7769701,524286,87592139496986682875795248087866,[(73,1390612435014345636919864151118895),(103,1437931881594038721436740484108558),(3061,134911586076679767392671581077529),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(126943,87592139496986682875795248087866),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=2609858291799220470934632615219702047666682427961570028665 then some ⟨149503,6680377,524286,101875198636525592332101798276286,[(103,3226312132443405897956543575312344),(3061,134911586076679767392671581077529),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(126943,101875198636525592332101798276286),(149503,101875198636525592332101798276286)]⟩ else 
  if s.den=342076736164415626345873231509461567089719732515350945227150215 then some ⟨210943,3410437,524286,199553527551418462480541119763695,[(103,199553527551418462480541119763695),(3061,199553527551418462480541119763695),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(126943,199553527551418462480541119763695),(131071,199553527551418462480541119763695),(149503,199553527551418462480541119763695)]⟩ else 
  if s.den=482657157092033775029782259046977996071026999698906874370753415 then some ⟨210943,3122313,524286,217968132548491111213625672654708,[(73,217968132548491111213625672654708),(3061,217968132548491111213625672654708),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(126943,217968132548491111213625672654708),(131071,217968132548491111213625672654708),(210943,217968132548491111213625672654708)]⟩ else 
  if s.den=568433808533990259157870359722870511541453640893831675941570215 then some ⟨210943,2969257,524286,229203714546055436402692395728473,[(3061,229203714546055436402692395728473),(3967,335071667420876414343912425305838),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(131071,229203714546055436402692395728473),(149503,229203714546055436402692395728473),(210943,229203714546055436402692395728473)]⟩ else none
private def state255 : State := ⟨210943,[3061,7933,8191,9343,131071,210943],1,3732341124959110657926558013069089621887953189106645729280,1867026356173614806083734319596240358656438625148606900815⟩
private def state256 : State := ⟨33554167,[103,3061,7933,9343,262111,16777183,33554167],1,5741073519074086606391267467670588187783779391162123344464506612365458019750856622080,2871849376893214810844470192176240972569882203086470908504852580928279904736267653735⟩
private def state257 : State := ⟨524287,[103,3061,7933,9343,131071,262111,524287],1,2431481530271769880283826886640006757834054055277660272821534720,1216297088621231607798221838694081250187984228107781692103263185⟩
private def state258 : State := ⟨262111,[103,3061,7933,9343,131071,262111],1,4637682972472705612723974011688245311420543776088066621440,2319907013947001561736647749599134157795223280584454110255⟩
private def state259 : State := ⟨1015423,[103,8191,9343,131071,524287,587711,1015423],0,5535999636895949621252055207083534666155589983068287695132934044385280,2769269582401474084350442800133265964584431859496084558603090297050255⟩
private def state260 : State := ⟨2147483647,[103,3061,131071,786431,1015423,1048447,306151423,2147477503,2147483647],0,11498294406565852000416673775877382724733253950765122269333185206790087000568372481124309070041554305186529280,5751775985816479990832592722258656927425879849635076781641597006218276552770422784047988411496792417170429715⟩
private def pick260 (s : State) : Option Offer :=
  if s.den=790420819405366680446211982867266122093615212580080767548425768700805532395206523655455315124972604211966577306255812845 then some ⟨397850854783,5218418789981,5218418789981,130415890566030027047235852,[(103,192301365415648963736784245),(3061,169853299418838081986625536),(131071,658412150899136051020044039),(786431,130415890566030027047235852),(1015423,130415890566030027047235852),(306151423,130415890566030027047235852),(2147477503,130415890566030027047235852),(2147483647,192301365415648963736784245),(137422045183,619046177177060106962721428)]⟩ else none
private def state261 : State := ⟨306151423,[103,3061,131071,786431,1015423,1048447,1048573,306151423],0,2493302288490390854195298833849463795048579699638866172027939343144170695042970643427491840,1247221173384399685510928806155706810990035703199360816489685352965466590629191187361124115⟩
private def pick261 (s : State) : Option Offer :=
  if s.den=1247221173384399685510928806155706810990035703199360816489685352965466590629191187361124115 then some ⟨2147483647,84474403697,84474403697,8056460940322048224741897285,[(103,74751358929364879246510016490),(3061,26515112048393899196764137543),(131071,26493876780085127995322888597),(786431,56526540112232093429104170346),(1015423,8056460940322048224741897285),(1048447,79237910696394224121581550991),(1048573,13252184014267769394935052707),(306151423,8056460940322048224741897285)]⟩ else 
  if s.den=2678387074035149969546662451000613312327621552566772934264167239668762459101031515694527120499847405 then some ⟨8588877823,91405561871,91405561871,7445550576039923601540783257,[(103,26434007348525365197948021936),(3061,26362384457323368040963859036),(131071,26646604371155659151123167104),(786431,7445550576039923601540783257),(1015423,7445550576039923601540783257),(1048447,22801199293436772731010507178),(1048573,13252184014267769394935052707),(306151423,7445550576039923601540783257),(2147483647,7445550576039923601540783257)]⟩ else none
private def state262 : State := ⟨2096893,[103,3061,9343,131071,524287,786431,1015423,2096893],0,16286060505295905155953567784315768059562469079868109312942921830477991733320744960,8146757550362418387596304460883980077016436095092881328867873935265855358916788205⟩
private def state263 : State := ⟨1048447,[103,3061,9343,131071,524287,786431,1015423,1048447],0,7766754306748889145542677781669349075138022751683255955209429675738493091840,3885156538918494356934905338939077996357675901962036846356907069300081291185⟩
private def state264 : State := ⟨786431,[103,3061,7933,8191,9343,131071,524287,786431],0,7295335134654989204963414670499915282691943897265752516769873920,3649346024018388371920153670872359464755720379896421225749630385⟩
private def pick264 (s : State) : Option Offer :=
  if s.den=3705629887746823975780278200938223864780647855315563730314366934427855 then some ⟨2522263,20924013,20924013,32525535796688566716468261363800,[(103,56254240252226968636506150016891),(3061,32525535796688566716468261363800),(8191,44579396641028877147115108175865),(9343,44200379407886658205859303204826),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,32525535796688566716468261363800),(1015423,83778496916909352154896718492808)]⟩ else none
private def state265 : State := ⟨2096893,[103,3061,131071,524287,896927,1015423,2096893],0,18574299719357866439462180640730251584532732985010711097512905110126449800343715840,9291402309133176130050303931542990546580845589076947337601742002968089825435617485⟩
private def pick265 (s : State) : Option Offer :=
  if s.den=316573590887044240193201501553185625669672267531242420508122961737329553693314126162588613595605 then some ⟨8123383,260754865,260754865,2609979046189136018331812197880,[(103,13428309710912754422067436683831),(3061,3435626012353832002369152421651),(524287,40564901414425672137713545389419),(896927,2609979046189136018331812197880),(2096893,2609979046189136018331812197880),(4194271,20282570392060316055143472046468),(8123383,2609979046189136018331812197880)]⟩ else none
private def state266 : State := ⟨1048447,[103,3061,131071,524287,896927,1015423,1048447],0,8858006041010116123877592592057706104616033516720783738955285822805754511360,4431033109049043575447246917960520897623696387501387690073714778468948976145⟩
private def state267 : State := ⟨896927,[103,3061,7933,8191,131071,524287,896927],0,8320351094126167497799460847959070860130716776385977266135367680,4162090483824697942046063381980787580404325380331341720695062545⟩
private def pick267 (s : State) : Option Offer :=
  if s.den=4226282405356726258406239817521077267256901290672192004053342494631535 then some ⟨2522263,17405363,17405363,39100864132616879459896884360501,[(103,50416818446627922891810629096378),(3061,39100864132616879459896884360501),(8191,50416818446627922891810629096378),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(896927,189693562917885949106963952693877),(1015423,83778496916909352154896718492808)]⟩ else none
private def state268 : State := ⟨2096893,[103,3061,9343,131071,1015423,1048573,2096893],1,21714705922800888637541270428811546551116506516715523852933007959329770029417758720,10862326135231408904197596174950501240792078956119262660875490889758317959573635015⟩
private def pick268 (s : State) : Option Offer :=
  if s.den=9589354384066965372904449786706701524039245194293542043761106760329400444441742835241726489641469999876575014373624785 then some ⟨306151423,9202484997,2147483646,363710545613959250635583519007,[(1048573,316913557049165736464488099147),(2096893,98711309420955263623659267654),(2522263,338953688068094278661627574946),(8123383,73954451875090291649703323593),(33554167,633830307042730286126058675436),(306151423,73954451875090291649703323593)]⟩ else none
private def state269 : State := ⟨1048447,[103,3061,9343,131071,524287,1015423,1048447],1,9875938805578726635669298530158168888267546020105051619478136286085120,4940238290350322351147024136814390577631954872025691823385531685933135⟩
private def pick269 (s : State) : Option Offer :=
  if s.den=4940238290350322351147024136814390577631954872025691823385531685933135 then some ⟨2522263,35883229,35883229,137787193003586908876836651851701,[(103,44200379407886658205859303204826),(3061,18966095103700866132385945948832),(9343,89900316639572018696236475626348),(131071,162260592151167408613834878265715),(524287,78559059632336481293537448469860),(1015423,83778496916909352154896718492808),(1048447,54093097553990739230635576349738)]⟩ else 
  if s.den=5180200484827508558709288540211875971159271816024595752322837116513965166355 then some ⟨4194271,31353391,31353391,70283268290069525486368445936727,[(103,44200379407886658205859303204826),(3061,21706256074243354631935959171483),(9343,44200379407886658205859303204826),(131071,21706256074243354631935959171483),(1015423,83778496916909352154896718492808),(1048447,37902926817911952974902706762749),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=10359151089367558485863736883317137901502402747466569004614357693511389249555 then some ⟨3145721,45647537,45647537,86269764696643238418128636562311,[(103,44200379407886658205859303204826),(3061,14909122782284549699291534937878),(9343,103423586728604879999120587835296),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1015423,83778496916909352154896718492808),(2096893,27046557375925016624867351931841)]⟩ else none
private def state270 : State := ⟨524287,[103,3061,7933,8191,9343,131071,524287],1,9276498329995459499312610207239679060226369091371857346560,4640389333607638015185252960364430528241791562001524896335⟩
private def pick270 (s : State) : Option Offer :=
  if s.den=4711958058299868616293455116772131140278864713262274414811174705 then some ⟨1048573,12565805,12565805,141551322022209576171042448790614,[(103,134911586076679767392671581077529),(3061,147946473172319085819895798488680),(8191,54160058495406933891362249761439),(9343,94846675712624059208624612198804),(131071,162260592151167408613834878265715),(524287,87829817709353132426555868942098),(1015423,83778496916909352154896718492808)]⟩ else 
  if s.den=4865202275652927254106932910535206094043521637805812772987741745 then some ⟨2096893,12444537,12444537,141419378946030426073711834616216,[(103,134911586076679767392671581077529),(3061,148078416248498235917226412663078),(7933,54687830800123534280684706459030),(9343,94846675712624059208624612198804),(131071,162260592151167408613834878265715),(524287,88093703861711432621217097290893),(1048447,54687830800123534280684706459030)]⟩ else 
  if s.den=4940831997065668134592677112159103866155630008979562869961797893945965 then some ⟨2522263,17940691,17940691,99789784781881193677395809769121,[(103,53549936764026638776477137577282),(3061,37934142773089226436526286243018),(8191,47283700129229207007144120615474),(9343,89903566643366924739853414628486),(131071,162260592151167408613834878265715),(1015423,83778496916909352154896718492808),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=5101519745788216889620668962798632659649497614318954516810075324779885 then some ⟨2522263,17694513,17694513,103699207133689893342010187366098,[(103,44200379407886658205859303204826),(3061,38461908154345752659411943966107),(7933,38461908154345752659411943966107),(9343,85994144291558225075239037031509),(131071,162260592151167408613834878265715),(1048447,46280752857963151988640699160061),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=10201808595400693588646048871570899912157202217663544162988584750898285 then some ⟨2350847,14612581,14612581,132309519388753735889206334279208,[(103,134911586076679767392671581077529),(3061,134911586076679767392671581077529),(7933,46573889571039977600586043961949),(9343,94846675712624059208624612198804),(131071,162260592151167408613834878265715),(524287,84036733247169654281167766042353),(2096893,46573889571039977600586043961949)]⟩ else 
  if s.den=10697341044305091478327353403409713233590414000982115493617429278003667397305 then some ⟨3587711,22425383,22425383,57480727120569510190166428711260,[(103,47594508982055241252624033570625),(3061,30347964796939117023185254622565),(7933,33742094371107700069949984988364),(9343,44200379407886658205859303204826),(131071,162260592151167408613834878265715),(1048573,54086597546400927143401698345461),(2096893,30347964796939117023185254622565)]⟩ else 
  if s.den=11615140077805834737202791211087892846440364339719578434161082693589189982355 then some ⟨2350847,19953543,19953543,34107463213018205685413824244824,[(103,55463276544062149152033368576379),(8191,45370360349193696631587889616377),(9343,44200379407886658205859303204826),(131071,162260592151167408613834878265715),(1015423,83778496916909352154896718492808),(1048573,34107463213018205685413824244824),(2350847,34107463213018205685413824244824)]⟩ else 
  if s.den=34169643409270552682373231955842638674123341855396141361605046154690953699534137740539385 then some ⟨7698631,155043379,155043379,4389511749752802581313383365204,[(103,12602662744748058438030096460060),(3061,4389511749752802581313383365204),(9343,4389511749752802581313383365204),(761567,13963084538360667947798854008849),(1048573,4389511749752802581313383365204),(2096893,4389511749752802581313383365204),(4194271,20282570392060316055143472046468)]⟩ else none
private def state271 : State := ⟨131071,[103,3061,7933,8191,9343,131071],1,17693516407004279135346622862319334145024049933189120,8850857132844487876268633325572502328384628194102705⟩
private def pick271 (s : State) : Option Offer :=
  if s.den=7938572735590807977397996482805767795891039412251956887535 then some ⟨1015423,6450991,6450991,105497703196590559020582917394171,[(103,134911586076679767392671581077529),(3061,134911586076679767392671581077529),(7933,105497703196590559020582917394171),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(896927,189693562917885949106963952693877)]⟩ else 
  if s.den=8987363902404348412784324457352807031795304314740351019215 then some ⟨1015423,7071881,7071881,125410764757242046741682579536416,[(103,134911586076679767392671581077529),(3061,164087030437286615249255667742877),(8191,649117583396643152748686355676436),(9343,96235320396635198885098492871068),(131071,162260592151167408613834878265715),(1015423,96235320396635198885098492871068)]⟩ else none
private def state272 : State := ⟨262111,[3061,7933,9343,210943,262111],1,7463771033823260595477645675060769798067437639641732218880,3733611136277455351965069971570295157951017269085659706415⟩
private def state273 : State := ⟨524287,[3061,7933,8191,9343,210943,524287],1,14929364499836442631706232052276358487551812756426582917120,7468148157862501894677104891380656811338192563292319935055⟩
private def pick273 (s : State) : Option Offer :=
  if s.den=7468148157862501894677104891380656811338192563292319935055 then some ⟨1015423,10202853,10202853,321766606027266366761588235987163,[(3061,116978197062469514076157008037180),(7933,66703375403122727233916750036832),(8191,649117583396643152748686355676436),(9343,94846675712624059208624612198804),(210943,215950383298329946080723746781881),(524287,649039583206376793321535588270083)]⟩ else none
private def state274 : State := ⟨262111,[103,3061,7933,9343,262111],1,35382713107854504491607467740541422358860349854187520,17699620922606843327178763796714255310444135473021905⟩
private def pick274 (s : State) : Option Offer :=
  if s.den=9279681154650774067476572534687926773946824454744235506735 then some ⟨786431,9019981,9019981,400078318468888721632706144072143,[(103,134911586076679767392671581077529),(3061,153269157201654008918913569643023),(7933,670228470371802981348394278303540),(9343,358696356188638127769306078634677),(262111,75450794612746626287433334378813),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4864603734572183432426636330706639661365178262490477881576128435 then some ⟨896927,11852433,11852433,140736378178000850518597316410687,[(103,134911586076679767392671581077529),(3061,148761417016527811472340930868606),(7933,670228470371802981348394278303540),(9343,94846675712624059208624612198804),(524221,57419833872241836501142779281144),(524287,649039583206376793321535588270083)]⟩ else none
private def state275 : State := ⟨9343,[103,3061,7933,8191,9343],1,134990817314180596430562003038935349617187880960,67527196197820172854930788088688591132932747855⟩
private def pick275 (s : State) : Option Offer :=
  if s.den=67527196197820172854930788088688591132932747855 then some ⟨524287,2334961,2334961,865955932934108383417465392253362,[(103,291467280970378917218210160625183),(3061,292038203360793739954179151592306),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(9343,379387337328763424701006111353410)]⟩ else 
  if s.den=14244389347556780722537665231792237479354232630777265 then some ⟨524287,21418573,21418573,955083165209974409967677742915729,[(3061,202910971084927713403966800929939),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(9343,256253811498553207989766545645942),(210943,196603261952551820211208239155304)]⟩ else 
  if s.den=35403631112966544965593098094654275379311911574654385 then some ⟨524287,6103037,6103037,933465345743658027278875646155684,[(103,134911586076679767392671581077529),(3061,224528790551244096092768897689983),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(9343,368618902691463493649647075481906),(524287,649039583206376793321535588270083)]⟩ else none
private def state276 : State := ⟨524287,[3061,7933,8191,9887,131071,149503,524287],0,1467616247791921656467249435666975144760293401207758807084564480,734146128130594277645680136428017178846893274025380229735046545⟩
private def state277 : State := ⟨9887,[73,3061,7933,8191,9887],0,142849871746855494167957736092571996683941969920,71458994841897468587894755628049245481248643695⟩
private def pick277 (s : State) : Option Offer :=
  if s.den=71458994841897468587894755628049245481248643695 then some ⟨149503,2858149,524286,238113805068202157034762433611242,[(73,293798710189583344957568024817278),(3061,238113805068202157034762433611242),(7933,670228470371802981348394278303540),(8191,2596485192636209709384415760037910),(9887,238113805068202157034762433611242)]⟩ else 
  if s.den=4910577902320316499640008136478981551185549949000222268015 then some ⟨524287,3579783,3579783,190113404595160356626853978261682,[(73,293798710189583344957568024817278),(3061,190113404595160356626853978261682),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(9887,190113404595160356626853978261682),(131071,190113404595160356626853978261682),(524287,649039583206376793321535588270083)]⟩ else none
private def state278 : State := ⟨28031,[3061,7933,8191,13183,28031],0,5339156806410470950021588344195970948059015067729920,2670823644565549100760421208649219324195305217177905⟩
private def pick278 (s : State) : Option Offer :=
  if s.den=1400278116138338041390378954219073251824383986398552278735 then some ⟨524287,26311513,26311513,25865663211457164281155143562575,[(3061,25865663211457164281155143562575),(7933,670228470371802981348394278303540),(8191,649117583396643152748686355676436),(13183,25865663211457164281155143562575),(28031,379359845216884521097061851715088),(524287,649039583206376793321535588270083)]⟩ else none
private def state279 : State := ⟨149503,[3061,8191,13183,63463,131071,149503],1,236869297154404998794651077741416703763497061193464164563025920,118490556558693207360110748693790217778277455869150698076950345⟩
private def pick279 (s : State) : Option Offer :=
  if s.den=118490556558693207360110748693790217778277455869150698076950345 then some ⟨380777,4863789,524286,939315124620665676528835910746130,[(3061,218679011674236446842808633099538),(8191,649117583396643152748686355676436),(13183,139924806327305096279207263074845),(63463,139924806327305096279207263074845),(131071,162260592151167408613834878265715),(149503,139924806327305096279207263074845)]⟩ else none
private def state280 : State := ⟨63463,[103,3061,16381,28031,63463],0,421036594626914676197883062378572655359258733089904394240,210616294965098555179284806909334981052690011038331885605⟩
private def state281 : State := ⟨16381,[73,103,3061,7933,16381],1,236667334036912085908119299420359471043318906880,118394841155570186400152118129167056764269650285⟩
private def pick281 (s : State) : Option Offer :=
  if s.den=15518130225101739901654338275308055297149587332505235 then some ⟨131071,691567,524286,1787291175591882259905323848058030,[(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(3061,984090816713170129469377825812303),(7933,1787291175591882259905323848058030),(16381,984090816713170129469377825812303),(131071,984090816713170129469377825812303)]⟩ else 
  if s.den=147234605703402368942272181927708227067129106014758217795533915 then some ⟨149503,1215771,524286,1122938803638552353558045198921280,[(103,3226312132443405897956543575312344),(3061,559780364757735566094888934563776),(16381,712743375406715422187124731243844),(63463,664371147203614502879201935518749),(131071,559780364757735566094888934563776),(149503,559780364757735566094888934563776)]⟩ else none
private def state282 : State := ⟨8191,[73,103,3061,7933,8191],1,14446791236534738487859803407420307108003840,7227571036906793626771999153236496963815985⟩
private def pick282 (s : State) : Option Offer :=
  if s.den=6046822480648690470606065112357939637237581784373065 then some ⟨149503,1098857,524286,1274185225450693882799080119717229,[(73,619338761860621470242942634813754),(3061,619338761860621470242942634813754),(8191,2596485192636209709384415760037910),(13183,876845887548695879604122304074726),(63463,770631851079547382999346683983772)]⟩ else 
  if s.den=12488584992217583610494422897465728159594836078653105 then some ⟨149503,966481,524286,2013269407438243422824712630809524,[(73,704167732052546223802381231357406),(3061,704167732052546223802381231357406),(7933,1561312943745521096985935065306536),(8191,2596485192636209709384415760037910),(13183,994906917254121212762043626931561),(131071,704167732052546223802381231357406)]⟩ else 
  if s.den=792563069361104508672807560341867506192367082059562002615 then some ⟨262111,1675045,524286,1433967005575532811169515226326933,[(73,406296388360836232415695826000816),(3061,406296388360836232415695826000816),(8191,649117583396643152748686355676436),(13183,717064107423856951233687197465023),(63463,664110664329654764085723279577303),(131071,406296388360836232415695826000816)]⟩ else 
  if s.den=1867080922091505402519747706439818757043906778266875156815 then some ⟨190391,1178011,524286,1219346271074393278833380984033957,[(3061,577723581394296765417936857010280),(7933,670228470371802981348394278303540),(8191,2596485192636209709384415760037910),(13183,931684841924996483569821439757998),(131071,577723581394296765417936857010280),(149503,577723581394296765417936857010280)]⟩ else 
  if s.den=207739498673308463872738262448767233915587528245713856067420265 then some ⟨380777,4073121,524286,928146175881896310507282288534158,[(73,167086795074803063038576368063590),(3061,229847960413005812864362255311509),(13183,167086795074803063038576368063590),(63463,167086795074803063038576368063590),(131071,167086795074803063038576368063590),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=236953088556245357663907259812453157236017747902426613237463145 then some ⟨316391,3437633,524286,1251018655979666282785879832071878,[(3061,245291966976314992309093385567123),(13183,197974808201421421928038628574818),(63463,536291294862500573651367302368152),(149503,197974808201421421928038628574818),(262111,1298242596318104854692207880018955)]⟩ else none
private def state283 : State := ⟨16381,[3061,3967,9343,13183,16381],1,3674736022292930640419026142955146461268077675806720,1838213392295741504097728199005683773731024329971505⟩
private def state284 : State := ⟨95203,[3061,8191,9343,13183,95203],0,508309084597502476325855296720833218139010470508159303680,254273647982039919281257300408415665167118038930632037815⟩
private def state285 : State := ⟨9343,[103,3061,3967,8191,9343],1,17014219474940836454570456647206371265085440,8512189108511303775990266997187519366309435⟩
private def state286 : State := ⟨3967,[73,103,3061,3967],1,222274303108905589150343289404129280,111228988710538564573837557737303995⟩
private def state287 : State := ⟨783487,[8191,9343,79087,131071,253951,783487],0,267680454221576704638615003022753665650402521124223522509468561571840,133901514683652162195967276400109398812539509532942836616220771726835⟩
private def state288 : State := ⟨1048447,[6121,9343,79087,131071,253951,1048447],0,358204639851157455921400994896156718729365634786556914372660837744640,179184391528552558623021572840220066008511450925523101495962051003635⟩
private def state289 : State := ⟨262111,[31,6121,9343,79087,131071,262111],0,352630260690167291379277378103102868582808596493192526907310080,176396114619375554912107885953094265162766811011268935452649005⟩
private def state290 : State := ⟨379501,[8191,9343,79087,131071,379501],0,510559948390153321530561452908999759007267992256590886134087680,255397529650291832333247573841178839207569188418599647756926455⟩
private def state291 : State := ⟨524287,[31,6121,8191,9343,79087,131071,524287],0,705346623263057123911375969093057917087136618843177433872465920,352835973100894474318911862541785476379821995431954997545555085⟩
private def state292 : State := ⟨131071,[31,6121,8191,9343,79087,131071],0,1345341917539705512831451357065311273741029012380938403840,672982494513299918401394393799170065974975529494256003955⟩
private def state293 : State := ⟨262111,[6121,9343,79087,253951,262111],0,683221130087199127047349920074761807879191655705560520882913280,341768733767996288618265747157450860467607589955999095353935405⟩
private def state294 : State := ⟨262111,[31,6121,9343,79087,262111],0,2690355382462824183496684098076651524221867343850650992640,1345805819894374460499331552769829063353196443235108723155⟩
private def state295 : State := ⟨131071,[31,4943,6121,8191,9343,131071],0,17010695902535220423217825170257324420152602321223680,8509394647834662060786151880829593561204439787755965⟩
private def pick295 (s : State) : Option Offer :=
  if s.den=8509394647834662060786151880829593561204439787755965 then some ⟨262111,1727265,524286,394012924387327322053506100606182,[(31,659347814853568426642123991054032),(4943,394012924387327322053506100606182),(6121,1133971641910270642993578814910491),(8191,649117583396643152748686355676436),(9343,394012924387327322053506100606182),(131071,394012924387327322053506100606182)]⟩ else 
  if s.den=2160969280212260264998704056288556114461428688540415067715 then some ⟨507901,4386953,524286,155133810150661957610840420415614,[(4943,155133810150661957610840420415614),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,155133810150661957610840420415614),(131071,162260592151167408613834878265715),(253951,155133810150661957610840420415614)]⟩ else none
private def state296 : State := ⟨9343,[31,4943,6121,8191,9343],0,129781310291558993707411385881479831086369341440,64922024306174989591794919401161153582443406915⟩
private def pick296 (s : State) : Option Offer :=
  if s.den=64922024306174989591794919401161153582443406915 then some ⟨253951,1070515,524286,635735822330258732410801543989143,[(31,780209263825034131820771712745513),(4943,635735822330258732410801543989143),(6121,1013110192938804937814931093219011),(8191,2596485192636209709384415760037910),(9343,635735822330258732410801543989143)]⟩ else 
  if s.den=2160956117141988139407214340685057690235217540974776237635 then some ⟨524287,7531637,7531637,90360798567678836211403870747294,[(4943,90360798567678836211403870747294),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,90360798567678836211403870747294),(63487,90360798567678836211403870747294),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4321427463021688629209171509318230056363341509426316529315 then some ⟨262111,9129001,524286,74549749073516031702346096233700,[(4943,74549749073516031702346096233700),(6121,868636751444029538404960924462641),(9343,74549749073516031702346096233700),(253951,1339958129241734449550598966063274),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=683622221581778216750936411596378783347438987739014759799583885 then some ⟨524287,25043545,25043545,27175255493656226661471018374737,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,27175255493656226661471018374737),(79087,268914799394762933720387301183404),(253951,83747073910914993044516376177921),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1021595964231313974094203681565488399963522267232433974895558135 then some ⟨524287,6243481,6243481,109004053002143664235824408669385,[(8191,649117583396643152748686355676436),(9343,109004053002143664235824408669385),(79087,268914799394762933720387301183404),(379501,896659728381919534817851402982262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=347212409963606738066017354386212380440947609311633335516968454775385 then some ⟨783487,11232457,11232457,60589124342241143404933507857056,[(6121,60589124342241143404933507857056),(8191,649117583396643152748686355676436),(9343,60589124342241143404933507857056),(79087,268914799394762933720387301183404),(507901,60589124342241143404933507857056),(524287,649039583206376793321535588270083)]⟩ else none
private def state297 : State := ⟨12534271,[31,73,4943,131071,524287,1048447,12534271],0,3759278041209540261444847359935735815820781351977323056223046460435899351040,1880498622456947997131575651259760728724920470587324921283450884014665179245⟩
private def state298 : State := ⟨1048447,[31,73,4943,24481,131071,524287,1048447],0,299919934816281333406906070008352763991461279281104084562952396472320,150028559495558058153647360206250585193580102950329135318954798728595⟩
private def state299 : State := ⟨1048573,[31,73,4943,8191,24481,131071,1048573],0,299955978484433546437985599145535583214029231264597227870636642140160,150046589590065878115292879309634912273284075676629789020143498114105⟩
private def state300 : State := ⟨1048573,[73,4943,24481,253951,262111,1048573],0,152330244025491701090159482641267081650579032863875585396279853617743134720,76199950739416410404075179869492811762869661206539676370541770151246374055⟩
private def state301 : State := ⟨24481,[31,73,4943,8191,24481],0,4162733360876112013062157449989197869033048181309440,2082340547901118622832943308892875149804864350209005⟩
private def pick301 (s : State) : Option Offer :=
  if s.den=143095988157301282900945264954976823047402589687727787211899885 then some ⟨4194271,32461533,32461533,20965267839996248080050600655969,[(31,48740169975345418823043502132424),(73,53490909273840553571142137807458),(4943,64388007916324469343647256569662),(8191,20965267839996248080050600655969),(24481,54296319916666620946153961488267),(131071,35007213102262984273868933246532),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=72670143842552125988438744722105959015604694386122545946292504338035 then some ⟨1048573,64941741,64941741,10479619476815026054302258617667,[(73,67425766894227671137954631163427),(4943,50453150295937351776834763213694),(24481,54296319916666620946153961488267),(253951,83747073910914993044516376177921),(262111,10479619476815026054302258617667),(524287,40564901414425672137713545389419)]⟩ else none
private def state302 : State := ⟨97927,[73,8191,63487,79087,97927],0,83606650367132207952370541859201975198094599384804808395325440,41822978569794548229721632505717055296661211783002064239527115⟩
private def state303 : State := ⟨262111,[12241,63487,79087,131071,149503,262111],0,4385141201057869575389790979518750550684894101057029745750113975669882880,2193584037021519169969230864748739860686592556976788962505885301633540035⟩
private def state304 : State := ⟨524287,[8191,63487,79087,131071,149503,391711,524287],0,3435844274881896583246681212978753826955279478115920918912334207071964039741440,1718715076133188249271682671129281657423477414507645972647899904184618047842045⟩
private def state305 : State := ⟨131071,[73,8191,12241,63487,79087,131071],0,111903550332088399239575112966356111563236820220622659974594560,55978224842194095918570405446473803494324156663737922758167395⟩
private def pick305 (s : State) : Option Offer :=
  if s.den=3278195103317816862275209324528896687164620550400154824834298588720716035 then some ⟨524287,30836221,30836221,22070302772894153499767342271401,[(8191,649117583396643152748686355676436),(63487,22070302772894153499767342271401),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(149503,22070302772894153499767342271401),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=4387712053358696205293399141533634892621032890339168347705068032770634595 then some ⟨524287,31431949,31431949,21652005538755389521876267197543,[(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(63487,21652005538755389521876267197543),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(149503,21652005538755389521876267197543),(524287,649039583206376793321535588270083)]⟩ else none
private def state306 : State := ⟨63487,[73,4943,8191,12241,63487],0,10795017384825692324372610578584845776863416507432960,5400169697504118214443653112686653512342691189155635⟩
private def pick306 (s : State) : Option Offer :=
  if s.den=427083220866508197225705193723049366330646418076751705245 then some ⟨149503,2424525,524286,280700233588796538260793027443948,[(73,280700233588796538260793027443948),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(63487,280700233588796538260793027443948),(79087,280700233588796538260793027443948)]⟩ else 
  if s.den=707805642421562278485344057132952362516268876853818235085 then some ⟨149503,1138305,524286,597875555182378120913770224029181,[(73,597875555182378120913770224029181),(4943,597875555182378120913770224029181),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(63487,597875555182378120913770224029181),(131071,597875555182378120913770224029181)]⟩ else 
  if s.den=63850222769205575009834603577177049414530631441728610189243235 then some ⟨262111,10238509,524286,66471078341766064465709725396886,[(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(63487,66471078341766064465709725396886),(79087,268914799394762933720387301183404),(149503,66471078341766064465709725396886)]⟩ else 
  if s.den=27736341459677559775553894631845181391209586366618900230200732125805 then some ⟨262111,10903981,524286,62414335997272640783833832328169,[(4943,62414335997272640783833832328169),(12241,1737419861228656217422963965340524),(63487,62414335997272640783833832328169),(131071,162260592151167408613834878265715),(149503,62414335997272640783833832328169),(262111,1298242596318104854692207880018955)]⟩ else none
private def state307 : State := ⟨253951,[8191,79087,97927,131071,149503,253951],0,6553352880252640882962572504003055242453154522163240278076809324401786880,3278208723051691821691121760487700016324273497461675403238035147850642635⟩
private def pick307 (s : State) : Option Offer :=
  if s.den=872940732626100516227776584113644266793903622781617016114027936135451740771890011745 then some ⟨524287,11068677,11068677,61485644024292779247849513981078,[(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(97927,61485644024292779247849513981078),(131071,162260592151167408613834878265715),(149503,61485644024292779247849513981078),(507901,61485644024292779247849513981078),(524287,649039583206376793321535588270083)]⟩ else none
private def state308 : State := ⟨97927,[31,73,8191,79087,97927],0,1316889024179879787556239633618982724264342858253603962880,658764448939067025213376478739223073962562599949628494645⟩
private def pick308 (s : State) : Option Offer :=
  if s.den=658764448939067025213376478739223073962562599949628494645 then some ⟨149503,1955537,524286,348019359307380492891082712760504,[(31,2679916258483468899101197932126547),(73,348019359307380492891082712760504),(8191,2596485192636209709384415760037910),(79087,348019359307380492891082712760504),(97927,348019359307380492891082712760504)]⟩ else none
private def state309 : State := ⟨12241,[31,73,4943,8191,12241],0,170032405884981292911614959970149410547873873920,85059456227323990965767056447566486246675558605⟩
private def pick309 (s : State) : Option Offer :=
  if s.den=881727359021438970475379297280920558450141866267707133085 then some ⟨149503,2050049,524286,331974861987141247319819777411924,[(31,2679916258483468899101197932126547),(73,331974861987141247319819777411924),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(79087,331974861987141247319819777411924),(131071,331974861987141247319819777411924)]⟩ else 
  if s.den=1005721214881874635907108598251249065391822443047058613405 then some ⟨149503,1741329,524286,390830643630168065268969399156355,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(79087,390830643630168065268969399156355),(149503,390830643630168065268969399156355)]⟩ else 
  if s.den=1091771278299751590801806471921159072001050015021403725285 then some ⟨149503,950931,524286,715682561449649792599830287227503,[(31,2679916258483468899101197932126547),(73,715682561449649792599830287227503),(4943,715682561449649792599830287227503),(8191,2596485192636209709384415760037910),(97927,715682561449649792599830287227503),(131071,715682561449649792599830287227503)]⟩ else 
  if s.den=1666783230566113146319630673579595461327039329252861020365 then some ⟨149503,860819,524286,790601431708497287962683461753907,[(31,2679916258483468899101197932126547),(4943,790601431708497287962683461753907),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(131071,790601431708497287962683461753907),(149503,790601431708497287962683461753907)]⟩ else 
  if s.den=131820885355782190402980631081389466249971559432621019517606755 then some ⟨253951,2609033,524286,260849415795766832740999908726159,[(31,361613364981487185265710135191165),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(79087,268914799394762933720387301183404),(131071,260849415795766832740999908726159),(149503,260849415795766832740999908726159)]⟩ else 
  if s.den=163223081419647762079642472971629044741372980395744921141283355 then some ⟨149503,2373649,524286,286716668657361272423491937882786,[(31,2679916258483468899101197932126547),(4943,286716668657361272423491937882786),(8191,2596485192636209709384415760037910),(97927,286716668657361272423491937882786),(131071,286716668657361272423491937882786),(149503,286716668657361272423491937882786)]⟩ else 
  if s.den=33476045656986243035027334243749936343646527489473540527515753039005 then some ⟨262111,9323773,524286,72992417752113541044676786410774,[(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(149503,72992417752113541044676786410774),(253951,1339958129241734449550598966063274)]⟩ else none
private def state310 : State := ⟨24481,[31,4943,9343,24481],0,4748117739749315264899023341393928819365820581806080,2375205437558314161046049241238692775561817558784365⟩
private def state311 : State := ⟨4943,[31,73,3061,4943],0,276946611534886399384903533975306240,138594628484041372495205204914417355⟩
private def state312 : State := ⟨524287,[103,6143,9343,16381,379501,524287],0,525697374113200652145206906481004793806336028732834116093870080,262968895312410446198325317610735868339244665063526366014164005⟩
private def state313 : State := ⟨524287,[31,103,6121,6143,9343,16381,524287],0,1385229522145339555905388921483957380478458687260763095040,692933339602294713843508495658076970388074511170000516505⟩
private def state314 : State := ⟨16381,[31,103,6121,6143,9343,16381],0,2642115635195426093874719469993510018307607054254080,1321667978802248985466945576865489646678392771840615⟩
private def pick314 (s : State) : Option Offer :=
  if s.den=335638904884809932108316296190567961263624522801696019865 then some ⟨7698631,93301737,93301737,7294234338229704415114471179283,[(103,12602662744748058438030096460060),(6121,54289667041901966808257021117234),(6143,27047617235871534684335614133289),(9343,7294234338229704415114471179283),(16381,20286125313283573620623992977273),(253951,83747073910914993044516376177921)]⟩ else none
private def state315 : State := ⟨786271,[103,6121,8191,9343,63487,131071,786271],0,25929837124669580165916251773918134603490198612652246184132933058560,12970850865106666353033218880740147027241398959353277164590488738655⟩
private def state316 : State := ⟨63487,[103,6121,8191,9343,24571,63487],0,251603716722911815988709910729911694081780234395152547840,125860541294990284348543647957071269922016246648465939455⟩
private def pick316 (s : State) : Option Offer :=
  if s.den=125860541294990284348543647957071269922016246648465939455 then some ⟨524287,6941853,6941853,98037906282641958411788497230284,[(103,98037906282641958411788497230284),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,98037906282641958411788497230284),(24571,865561109850149346823291254738877),(63487,98037906282641958411788497230284)]⟩ else 
  if s.den=65987045613926571210244903556469024893604131906584261999043585 then some ⟨783487,29540041,29540041,23038720015381052684617100391416,[(103,60997648142880725652431730503083),(6121,54289667041901966808257021117234),(8191,649117583396643152748686355676436),(9343,44200379407886658205859303204826),(24571,865561109850149346823291254738877),(63487,23038720015381052684617100391416),(524287,649039583206376793321535588270083)]⟩ else none
private def state317 : State := ⟨524287,[6121,9343,24571,131071,210943,262111,507901,524287],0,1942186324266705896797207688123402675980120102699100737615309687030200740943243509760,971538135705133462583074482963594585972613718093560180946080286821944043890023484515⟩
private def pick317 (s : State) : Option Offer :=
  if s.den=169262258912819044167089750152468729999389999356916838203441108025270110864510165938304928000140057024563005721559453561776015 then some ⟨77004334591,818449756729,818449756729,831529031863615416238420354,[(6121,2697982528392773329192168401),(9343,831529031863615416238420354),(24571,3781417930999413260595690481),(210943,831529031863615416238420354),(262111,1723670085942127726222121267),(507901,4142992654592427066550157788),(536866807,831529031863615416238420354),(2147477503,831529031863615416238420354),(2147483647,831529031863615416238420354)]⟩ else none
private def state318 : State := ⟨524287,[6121,9343,24571,131071,210943,253951,262111,524287],0,3823939114763686492270571267928463908352635159339992237902803468051318445178880,1912849424799583900372463300847201690826782617269035069720438209064254734466015⟩
private def state319 : State := ⟨262111,[6121,9343,24571,131071,210943,253951,262111],0,7293585042502758965054647956711700264649648970298752284818274437048565760,3648477694086605047183056800659184169790177168743522287831737596133901345⟩
private def pick319 (s : State) : Option Offer :=
  if s.den=1002755838317862671837153084033420917566906810407390833283917838393872681156508849315 then some ⟨4194271,38732663,38732663,17570822172538896355428729877508,[(6121,54289667041901966808257021117234),(9343,17570822172538896355428729877508),(24571,17570822172538896355428729877508),(131071,17570822172538896355428729877508),(210943,17570822172538896355428729877508),(253951,83747073910914993044516376177921),(524221,17570822172538896355428729877508),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=4205829732737300186469087902921940385344267794594217557708571355958106764266991527925274365 then some ⟨4194271,100717617,100717617,6757156832273711628093317724779,[(6121,54289667041901966808257021117234),(9343,6757156832273711628093317724779),(24571,6757156832273711628093317724779),(210943,6757156832273711628093317724779),(253951,83747073910914993044516376177921),(524221,6757156832273711628093317724779),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state320 : State := ⟨507901,[6121,8191,9343,24571,131071,210943,507901],0,14132990592789480389563185991140375060340945898366640531390288209337384960,7069773757317627989932973938948004086133740187103951049410468682405563395⟩
private def pick320 (s : State) : Option Offer :=
  if s.den=3706590473902787225957989107529232218306800241476169183842266394092365615674365 then some ⟨786271,50140141,50140141,13573251296638294793122923504813,[(6121,54289667041901966808257021117234),(8191,649117583396643152748686355676436),(9343,13573251296638294793122923504813),(24571,13573251296638294793122923504813),(131071,162260592151167408613834878265715),(210943,13573251296638294793122923504813),(507901,13573251296638294793122923504813),(524287,649039583206376793321535588270083)]⟩ else none
private def state321 : State := ⟨524287,[9343,24571,131071,210943,379501,524221,524287],0,2995633256348357695949428500989527993610670727325590704187203255363250521734759055360,1498505000561002720307742172874953324214351199469248904796910047955365705870724135065⟩
private def state322 : State := ⟨379501,[9343,24571,131071,210943,262111,379501],0,10899422374306491119409057652107499345683716149218423519378090290325749760,5452236586520867025571930171202165187849396244611501635175416712162628595⟩
private def pick322 (s : State) : Option Offer :=
  if s.den=5452236586520867025571930171202165187849396244611501635175416712162628595 then some ⟨524287,31217653,31217653,21800637409925625316123195259540,[(9343,21800637409925625316123195259540),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,21800637409925625316123195259540),(262111,21800637409925625316123195259540),(379501,896659728381919534817851402982262)]⟩ else none
private def state323 : State := ⟨210943,[31,6121,8191,9343,24571,131071,210943],0,109572736867918266037517261231505532689315199513292509009674240,54812110017554875578449275782380851562827283212119227860870145⟩
private def pick323 (s : State) : Option Offer :=
  if s.den=54812110017554875578449275782380851562827283212119227860870145 then some ⟨524287,2857029,2857029,238207149399560496910164095241434,[(31,238207149399560496910164095241434),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,238207149399560496910164095241434),(24571,865561109850149346823291254738877),(131071,238207149399560496910164095241434),(210943,238207149399560496910164095241434)]⟩ else 
  if s.den=13919590151068078208022772034211399635231551399000890034495834192895 then some ⟨524287,24934225,24934225,27294400922502180313474720584400,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,27294400922502180313474720584400),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,27294400922502180313474720584400),(253951,83747073910914993044516376177921)]⟩ else 
  if s.den=20801250563772092836897078608689315548944516806282459092428080897645 then some ⟨524287,6422157,6422157,105971363490783069757832020435430,[(8191,649117583396643152748686355676436),(9343,105971363490783069757832020435430),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,105971363490783069757832020435430),(379501,896659728381919534817851402982262)]⟩ else 
  if s.den=28737276724773793052398435452117109523320027833432353617492025711615 then some ⟨524287,22444213,22444213,30322503793823241961157168436405,[(31,217956058320033484938722256847267),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,30322503793823241961157168436405),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,30322503793823241961157168436405),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10905825254328379237178258652513895181209473882815411630191841249583604115 then some ⟨759001,8935029,8935029,76168161719662793139983005635856,[(8191,649117583396643152748686355676436),(9343,76168161719662793139983005635856),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,76168161719662793139983005635856),(379501,76168161719662793139983005635856),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=5717778564379028699105036241099654387419083641877923779124328895411202693296255 then some ⟨786271,14600881,14600881,46611210230524920169320550921793,[(8191,649117583396643152748686355676436),(9343,46611210230524920169320550921793),(24571,46611210230524920169320550921793),(131071,162260592151167408613834878265715),(210943,46611210230524920169320550921793),(253951,83747073910914993044516376177921),(524287,649039583206376793321535588270083),(783487,46611210230524920169320550921793)]⟩ else 
  if s.den=8277532273860494169397535495516698956433171886530780242727237700275205106889115 then some ⟨786271,10681445,10681445,63714669114700953562626518683899,[(8191,649117583396643152748686355676436),(9343,63714669114700953562626518683899),(24571,63714669114700953562626518683899),(131071,162260592151167408613834878265715),(210943,63714669114700953562626518683899),(524287,649039583206376793321535588270083),(759001,448329864190959767408925701491131)]⟩ else 
  if s.den=6823695237728181464778702041137313253073115112951476697687565070094557302089739953161973755 then some ⟨1048573,7973321,7973321,85355240788860366580844947151073,[(9343,85355240788860366580844947151073),(131071,162260592151167408613834878265715),(210943,85355240788860366580844947151073),(524287,85355240788860366580844947151073),(759001,448329864190959767408925701491131),(786271,85355240788860366580844947151073),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=7155142586510352423067397935381475969714635533332868775324343168244260233924144891906910306201615 then some ⟨1048573,20216853,20216853,33663237984758405619645610267016,[(9343,33663237984758405619645610267016),(131071,162260592151167408613834878265715),(210943,33663237984758405619645610267016),(759001,448329864190959767408925701491131),(786271,33663237984758405619645610267016),(1048447,324558791698321576374343177838218),(1048573,33663237984758405619645610267016)]⟩ else none
private def state324 : State := ⟨507901,[103,6121,9343,24571,131071,262111,507901],0,17561184154359622856631076525095693586051682016614252517084018616911790080,8784673913352331151397873985444410570725744747073871678662137908411298915⟩
private def state325 : State := ⟨262111,[31,103,6121,9343,24571,131071,262111],0,136151439272621134270828866314815203012466747453485883085291520,68107768301443167077091527685657392679464225075076124516293665⟩
private def pick325 (s : State) : Option Offer :=
  if s.den=35708017519458733737347085775730257435738260171936436094274056741855 then some ⟨524287,3442755,3442755,197680268808520190059051316420581,[(31,224164046071582367568622658561145),(103,197680268808520190059051316420581),(6121,868636751444029538404960924462641),(9343,197680268808520190059051316420581),(24571,865561109850149346823291254738877),(131071,197680268808520190059051316420581),(262111,197680268808520190059051316420581),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13551228356652108912056956398975408427120105473510049434213098807590714355 then some ⟨524287,8014605,8014605,84915567746866742269487917977685,[(103,84915567746866742269487917977685),(9343,84915567746866742269487917977685),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(262111,84915567746866742269487917977685),(379501,896659728381919534817851402982262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=18718892652068176858525826652439091283220146485592690465776440299271969955 then some ⟨524287,8238049,8238049,82612367787795013956186618319889,[(31,224164046071582367568622658561145),(103,82612367787795013956186618319889),(6121,868636751444029538404960924462641),(9343,82612367787795013956186618319889),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(524221,82612367787795013956186618319889),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4239432104553198376118564054314411425250337112386603415871094135150436600143854710556980305 then some ⟨786271,16047449,16047449,42409527759949692124072132266228,[(103,44200379407886658205859303204826),(9343,44200379407886658205859303204826),(131071,162260592151167408613834878265715),(524221,42409527759949692124072132266228),(524287,649039583206376793321535588270083),(759001,448329864190959767408925701491131),(786271,42409527759949692124072132266228)]⟩ else none
private def state326 : State := ⟨131071,[31,103,6121,8191,9343,24571,131071],0,519439931298914716879917235055301561975288225848056872960,259843227874614827600106549079044346400815780623766742015⟩
private def pick326 (s : State) : Option Offer :=
  if s.den=259843227874614827600106549079044346400815780623766742015 then some ⟨408703,4152001,524286,163912468672786188376821011089241,[(31,224164046071582367568622658561145),(103,163912468672786188376821011089241),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,163912468672786188376821011089241),(24571,865561109850149346823291254738877),(131071,163912468672786188376821011089241)]⟩ else 
  if s.den=33515090604180408877910022797381302466228982175772370021334998944765 then some ⟨524287,3148373,3148373,216163946851874579958203559382430,[(103,216163946851874579958203559382430),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,216163946851874579958203559382430),(24571,865561109850149346823291254738877),(131071,216163946851874579958203559382430),(507901,216163946851874579958203559382430)]⟩ else 
  if s.den=34596360919931116554944392947386697262088073026021150896288179373055 then some ⟨524287,6958933,6958933,97797282118088639009277602595619,[(103,97797282118088639009277602595619),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,97797282118088639009277602595619),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(253951,97797282118088639009277602595619),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=51700342056045373570956413118775665375051430399754491166769417565805 then some ⟨524287,2812781,2812781,241954398099914969180590033445027,[(103,241954398099914969180590033445027),(8191,649117583396643152748686355676436),(9343,241954398099914969180590033445027),(24571,865561109850149346823291254738877),(131071,241954398099914969180590033445027),(379501,896659728381919534817851402982262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=55678601372148985943569579291972803143548092781496912533385053708415 then some ⟨524287,2772005,2772005,245513530401957040815853223519993,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,245513530401957040815853223519993),(24571,865561109850149346823291254738877),(131071,245513530401957040815853223519993),(408703,245513530401957040815853223519993),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=17571526307593934029372812122370650926111794377989168561375662591754007555 then some ⟨783487,8397053,8397053,81048045527624623415708965379109,[(103,81048045527624623415708965379109),(6121,81048045527624623415708965379109),(8191,649117583396643152748686355676436),(9343,81048045527624623415708965379109),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(507901,81048045527624623415708965379109),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13767062432157848590871216451319814182146551441827599708646533757025572117244285 then some ⟨783487,9696005,9696005,70190221007711622150230864656479,[(103,70190221007711622150230864656479),(8191,649117583396643152748686355676436),(9343,70190221007711622150230864656479),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(507901,70190221007711622150230864656479),(524287,649039583206376793321535588270083),(783487,70190221007711622150230864656479)]⟩ else none
private def state327 : State := ⟨210943,[31,6121,8191,9343,24571,210943],0,835973639434190872478616800167125951303979488474216529920,418186402923262015079226341314103436784851593503667690495⟩
private def pick327 (s : State) : Option Offer :=
  if s.den=418186402923262015079226341314103436784851593503667690495 then some ⟨262111,1581825,524286,430240218634726930556002854211773,[(31,677461461977268230893372367856828),(6121,1115857994786570838742330438107696),(8191,649117583396643152748686355676436),(9343,430240218634726930556002854211773),(24571,865561109850149346823291254738877),(210943,430240218634726930556002854211773)]⟩ else 
  if s.den=106198855208765311991384608603057881874949847021849913668895745 then some ⟨507901,3928281,524286,173247467236146529977552322469685,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,173247467236146529977552322469685),(24571,865561109850149346823291254738877),(210943,173247467236146529977552322469685),(253951,173247467236146529977552322469685)]⟩ else 
  if s.den=41597581360643216467196635191630224747269771685662744887697634962445 then some ⟨524221,12191845,524286,55821307918684737783883342911884,[(9343,55821307918684737783883342911884),(24571,865561109850149346823291254738877),(210943,55821307918684737783883342911884),(262111,55821307918684737783883342911884),(379501,896659728381919534817851402982262)]⟩ else 
  if s.den=57460522366101136965779503339362974135083983923177566825314668202845 then some ⟨524221,13234861,524286,51422129317555879651984952079477,[(31,222730277209409323990486624042266),(6121,868636751444029538404960924462641),(9343,51422129317555879651984952079477),(24571,865561109850149346823291254738877),(210943,51422129317555879651984952079477),(524221,51422129317555879651984952079477)]⟩ else 
  if s.den=28279256844784790121064072964494298649638747255122560931420881767075597315 then some ⟨524287,2899499,2899499,234718043993764759679775442193130,[(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,234718043993764759679775442193130),(24571,865561109850149346823291254738877),(210943,234718043993764759679775442193130),(507901,234718043993764759679775442193130),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=11432773081467317105292110175972971322522535110506892484202531818292114242439015 then some ⟨524287,6422597,6422597,105964103592655264984981809517792,[(9343,105964103592655264984981809517792),(24571,865561109850149346823291254738877),(210943,105964103592655264984981809517792),(379501,896659728381919534817851402982262),(524221,105964103592655264984981809517792),(524287,649039583206376793321535588270083)]⟩ else none
private def state328 : State := ⟨524287,[31,73,6143,8191,13183,97927,524287],0,143030429175448536029877528503250883206158664655330586048593920,71548131789604045429628191344697070165535703883783161779585035⟩
private def state329 : State := ⟨1048447,[73,6143,13183,131071,253951,391711,1048447],0,38082633643232138590675305145380600560579787397997472241465443494469304320,19050024915799263513269668650326371968865893232746474361507071085333794755⟩
private def state330 : State := ⟨260045791,[73,8191,13183,391711,1572607,33554167,260045791],0,16988434569975261166524988810003361622231744850093748917594466866482166822514051658760845074374097633280,8498101257383777464485432029046604767722476245365090865962540125522654199863631004451516906468283175035⟩
private def pick330 (s : State) : Option Offer :=
  if s.den=9124694672243186810910006707347484040046392915173947271008723121749079116252566662528175129403208017000984692005 then some ⟨2147483647,51323822777,51323822777,13260211282368892178881767455,[(73,14389448599741308415257018184),(8191,14389448599741308415257018184),(13183,14389448599741308415257018184),(391711,13260211282368892178881767455),(1572607,52827406815214836366290974750),(260045791,81784242136301944990833497192),(1073733343,13260211282368892178881767455)]⟩ else 
  if s.den=18249533480781800108069588552107612739556251171267492179323623834141227222243017212101816760984666642552901152645 then some ⟨2147483647,34273063673,34273063673,19857131546078253829139356114,[(73,69460855465302346287883548341),(8191,19857131546078253829139356114),(13183,19857131546078253829139356114),(391711,19857131546078253829139356114),(1572607,52827406815214836366290974750),(33554167,69460855465302346287883548341),(260045791,81784242136301944990833497192),(2147483647,19857131546078253829139356114)]⟩ else none
private def state331 : State := ⟨1572607,[73,8191,13183,131071,253951,391711,1572607],0,57121625801581010221589158712751319556498994991062989129366919640220958720,28573883594268792219170328883752640660750887511786227445189456918941561155⟩
private def pick331 (s : State) : Option Offer :=
  if s.den=28573883594268792219170328883752640660750887511786227445189456918941561155 then some ⟨4194271,181471565,181471565,3750255495079225921299291240827,[(73,18065540225393048405442605141225),(8191,3750255495079225921299291240827),(13183,4033956234636091155035486188899),(131071,10141282475904666512092000695347),(253951,83747073910914993044516376177921),(391711,3750255495079225921299291240827),(1572607,3750255495079225921299291240827)]⟩ else none
private def state332 : State := ⟨38273023,[12241,13183,131071,507901,1048447,1572607,38273023],0,2972030622709126698573927064750836944918578787155298903735827648577964683828398380810240,1486694789213512663232323266767689433084999460867642423568855896707529381284451865030505⟩
private def state333 : State := ⟨1572607,[73,12241,13183,131071,507901,1048447,1572607],0,77653404724673093471107144937145205587062542723441421919935765947785173281013760,38844456817887436360392103512902271479443875151112114231709784113670074644598935⟩
private def state334 : State := ⟨1566847,[73,6143,13183,131071,253951,524287,1048447,1566847],0,79865071310171565909711897536245217226821022301285194906133737755313290493296640,39950798144842155608646538784678436891422284563336665081459361379354538975889245⟩
private def state335 : State := ⟨16777183,[73,12241,13183,131071,253951,1048447,1572607,16777183],0,1344836737483700665943573300919520111794214139212415378669864957026815383543974157352960,672725849721095388603861160806948651138702664752196683482012896703034225473712628533635⟩
private def state336 : State := ⟨1572607,[73,12241,13183,131071,253951,524287,1048447,1572607],0,80158668909138784312288242229418245147350958254520864685626917903911370558013440,40097664174080677823199589633548650636921744535551450054637473806123127194458845⟩
private def state337 : State := ⟨16252861,[73,6143,12241,13183,131071,524287,2096893,16252861],0,14116799506636781693238968791154435186498823287742297407125581533678769674036384259454040801280,7061627632378426442691722541822831428329603563868886334781441596261234556863290805518852397605⟩
private def pick337 (s : State) : Option Offer :=
  if s.den=254421448035909544543580451815792725896749398173957337379747964087274112925060728831810685514458948608345169605 then some ⟨2147483647,15430923741,15430923741,44103952897752637978431003308,[(73,69468886354886957900974359077),(6143,105655552583076157858449069009),(12241,106237759739648239803688321010),(13183,44103952897752637978431003308),(131071,105850161024772479810068160952),(2096893,69468886354886957900974359077),(16252861,44103952897752637978431003308),(16777183,44103952897752637978431003308),(2147483647,44103952897752637978431003308)]⟩ else 
  if s.den=6401597728783114018642742244080015120961739194629055542984010387439530681289759599238525913476002722812898204336380595 then some ⟨536866807,6235380929,2147483646,109145654706780293154203412561,[(73,277841757842096807438796839763),(12241,424172605588365978538876031354),(13183,109145654706780293154203412561),(524287,277841757842096807438796839763),(2096893,109145654706780293154203412561),(16252861,109145654706780293154203412561),(25161727,109145654706780293154203412561),(536866807,109145654706780293154203412561)]⟩ else none
private def state338 : State := ⟨25161727,[73,12241,13183,131071,2096893,8126431,16777183,25161727],0,366662022538915172324319585285707641688216039953428527689822840685616697712067879636359486452405370880,183414843496395509892713335220164303977656476123672193835969900033254103275820084573748417112759662505⟩
private def pick338 (s : State) : Option Offer :=
  if s.den=310415780087397938599547854666065445186161276530140703877166379640880740594758405734253318787321428978420426329138093199003774258047602185 then some ⟨266286891007,46418003923417,46418003923417,14661654451249355956080720,[(13183,56777194323243635014110137),(8126431,638939389080468051705871595),(16777183,39380971014160218744170486),(25161727,32057877760332772226020371),(67108351,309487375634638975474918881),(4898342047,14661654451249355956080720),(51342474751,414231063767924672235992746)]⟩ else none
private def state339 : State := ⟨61590973,[6143,12241,131071,2096893,8126431,16777183,61590973],0,27639464784383964411940849808975915985855630821316966722933554441675488191282412177459260831875614494970347520,13826051651594754533761057104565732209546619292371334517765659325051308785121449988259310689114007154369278565⟩
private def state340 : State := ⟨30795487,[6143,12241,131071,2096893,8126431,16777183,30795487],0,448758364892621513209725337497924874281995131645701312061302268765476710780420718423112789738892820480,224481786504570313148991120899579427159668662684892711757706106137522925398847814731865182404473576905⟩
private def state341 : State := ⟨16777183,[73,6143,12241,13183,131071,2096893,8126431,16777183],0,14572211516590401594211637026109957221070668912462153938307529621400274961722337974417316904960,7289437783678183532184151557648022489778085428065895231911939114244984188717256354214017865815⟩
private def pick341 (s : State) : Option Offer :=
  if s.den=1217175493760612585405472660691122760513487274295793558414692220149084527412336512732062001571417278889167685064929265 then some ⟨118575290,28458070009,2147483646,23914648239555426378905891280,[(6143,23914648239555426378905891280),(12241,463712532192696340437188339645),(13183,63454574843885788277218199571),(2096893,23914648239555426378905891280),(16777183,23914648239555426378905891280),(38273023,23914648239555426378905891280),(65011447,327136972555075027804766477545),(67108351,1267660295320767004035539524237)]⟩ else none
private def state342 : State := ⟨61590973,[12241,131071,524287,2096893,8126431,25161727,61590973],0,41452528324792048540144497132671606664560109133594417183927020108656524130405914746665331448514121425580195840,20735741938639301258769604056681828374389122918166935519609947028171850580870911788274228204321817309514156485⟩
private def state343 : State := ⟨8126431,[73,6143,12241,13183,131071,524287,2096893,8126431],0,868573147710032958702225416739183239634891583263445995365344364191289489447236078141440,434485204320545560728767848431290431163448919169916381785424830512070124568424648775305⟩
private def pick343 (s : State) : Option Offer :=
  if s.den=434485204320545560728767848431290431163448919169916381785424830512070124568424648775305 then some ⟨38273023,642831249,642831249,1058698896328664518495971895206,[(73,1058698896328664518495971895206),(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,1058698896328664518495971895206),(131071,10141282475904666512092000695347),(524287,1058698896328664518495971895206),(2096893,1058698896328664518495971895206),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=13380183461345704648330480802383774866118386065461210726360087157511658864235301881839471048535 then some ⟨65011447,782802941,782802941,869394707399134473776522532079,[(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(524287,869394707399134473776522532079),(2096893,869394707399134473776522532079),(8126431,2617095757796643917699068363551),(30795487,869394707399134473776522532079)]⟩ else 
  if s.den=16629062218119939618320028624671292591598597242715350588150345602959561655220181656344170097015 then some ⟨65011447,813658093,813658093,836425938237274961790061387448,[(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,836425938237274961790061387448),(131071,10141282475904666512092000695347),(524287,836425938237274961790061387448),(2096893,836425938237274961790061387448),(8126431,2617095757796643917699068363551),(38273023,836425938237274961790061387448)]⟩ else none
private def state344 : State := ⟨1048447,[73,6143,12241,13183,131071,253951,524287,1048447],0,50971805376253194891726509231428458425336102992303781162010442464944455680,25497574520576773359904661262189886371434022953955724510088962980657676835⟩
private def pick344 (s : State) : Option Offer :=
  if s.den=25497574520576773359904661262189886371434022953955724510088962980657676835 then some ⟨4194271,55218085,55218085,12325033253903624635420609296095,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(12241,12325033253903624635420609296095),(13183,12325033253903624635420609296095),(131071,12325033253903624635420609296095),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1048447,12325033253903624635420609296095)]⟩ else 
  if s.den=53465685529175792020970564868057137403055402693989081035133975851400217951573655 then some ⟨25161727,161613109,161613109,4211073829672300450124681500086,[(73,17835131058096511141029910011596),(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,4264365401932628419448181318529),(131071,10141282475904666512092000695347),(253951,20936764613160060689822747378833),(524287,4211073829672300450124681500086),(2096893,4211073829672300450124681500086)]⟩ else 
  if s.den=106943737381994063777020683496826436901000950889110830596655344849846054876412285 then some ⟨8126431,164615797,164615797,4134261390733216976295107418297,[(73,17873537277566052877944697052490),(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(13183,4225959182463086682533394277634),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(1048447,4134261390733216976295107418297),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=869070902716895401693557970009798758451838058334747816196408490703479325575377961604835 then some ⟨16777183,110215637,110215637,6174847348038980411887917636075,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(13183,6174847348038980411887917636075),(524287,6174847348038980411887917636075),(1048447,6174847348038980411887917636075),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=897003590343434101905763004404765448667205250135747812528272142376522262813436347913865 then some ⟨32505727,212879271,212879271,3196951636694945873460592670217,[(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,3196951636694945873460592670217),(131071,10141282475904666512092000695347),(253951,3196951636694945873460592670217),(2096893,3196951636694945873460592670217),(16777183,3196951636694945873460592670217)]⟩ else 
  if s.den=1345288983152971813840439628245844711737169008461217797986918508797524851837995527502185 then some ⟨25161727,385056373,385056373,1767441812583314721366134134504,[(73,19056947066641004005409183694387),(12241,6786761816312516429798292440262),(13183,3042549393388135555068907635738),(131071,10141282475904666512092000695347),(253951,20936764613160060689822747378833),(524287,1767441812583314721366134134504),(2096893,1767441812583314721366134134504),(25161727,1767441812583314721366134134504)]⟩ else 
  if s.den=14124888581002223315264562282011427859090299156624547726693775898623441694950363032426720182935 then some ⟨16777183,265430377,265430377,2564004698836248599107212264795,[(73,18658665623514537066538644629241),(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(13183,3440830836514602493939446700883),(524287,2564004698836248599107212264795),(1048447,2564004698836248599107212264795),(4194271,20282570392060316055143472046468),(16252861,2564004698836248599107212264795)]⟩ else 
  if s.den=14580561574856551346071331983962905563719283791046739371177509191286071381894696356011290479805 then some ⟨16777183,263747709,263747709,2580362636787404007087505032560,[(73,18650486654538959362548498245359),(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(13183,3449009805490180197929593084766),(1048447,2580362636787404007087505032560),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145),(16777183,2580362636787404007087505032560)]⟩ else 
  if s.den=27623662405374550420595599827227897112480086606887169995992841893018340449681762477508906727255 then some ⟨32505727,231619029,231619029,2938293700565841362398377099075,[(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(253951,2938293700565841362398377099075),(2096893,2938293700565841362398377099075),(16777183,2938293700565841362398377099075),(30795487,11049748230014569780239045665062)]⟩ else 
  if s.den=29157753825723505159038911947881103173408687713879331334891194041796363884435813857165115204855 then some ⟨32505727,509112717,509112717,1336766321321093471972237564169,[(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,1336766321321093471972237564169),(131071,10141282475904666512092000695347),(2096893,1336766321321093471972237564169),(16777183,1336766321321093471972237564169),(32505727,1336766321321093471972237564169)]⟩ else 
  if s.den=236975840578084623967060254820203333283256162475435699502975463212194929406012416511458018598893972105 then some ⟨16777183,992586361,992586361,685647879703111220693822544741,[(73,19597844033081105755745339489268),(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(13183,2501652426948033804732751840856),(1048447,685647879703111220693822544741),(4194271,20282570392060316055143472046468),(16252861,685647879703111220693822544741),(16777183,685647879703111220693822544741)]⟩ else 
  if s.den=897927228889268468719615745385117190322365988179830667692334412528617380650412607972748162144614489385 then some ⟨32505727,577553201,577553201,1178358517732251174774026081216,[(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(2096893,1178358517732251174774026081216),(16777183,1178358517732251174774026081216),(30795487,11049748230014569780239045665062),(32505727,1178358517732251174774026081216)]⟩ else none
private def state345 : State := ⟨1566847,[73,6143,8191,13183,131071,253951,1048573,1566847],0,79874669305479947076259617307840534207129611233506880611631933994857044188856320,39955599341818493097910840617662716958081180251773925543647973564361314398882455⟩
private def state346 : State := ⟨1572607,[73,8191,12241,13183,131071,253951,1048573,1572607],0,80168302188311954070658088248029474983154513815445268784781467287052826150174720,40102483021085756921528568731484766749591485724005877872836089779748471645848855⟩
private def state347 : State := ⟨4194271,[73,8191,13183,253951,524287,1566847,1572607,4194271],0,502443300763045801553559979593457000941095281427282910074074402700874410303059321159680,251336562457227725372575182339438864355390641533488041765734927245447055865262183140995⟩
private def state348 : State := ⟨253951,[73,6143,8191,12241,13183,131071,253951],0,92728493255155590387477172306331101145664174716502208224952320,46385612874727675522716007541768251165579401569661043941732515⟩
private def pick348 (s : State) : Option Offer :=
  if s.den=51794675713786368808005864854652295678033676371299971669764044252293156415898565 then some ⟨25161727,193580191,193580191,3515673428805930493821804395594,[(73,18182831258529696119181348563842),(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(13183,3916665201499443441296742766283),(131071,10141282475904666512092000695347),(507901,3515673428805930493821804395594),(2096893,3515673428805930493821804395594)]⟩ else 
  if s.den=59923777566406110948142163999283514192428348462340187786086051007540298627642845 then some ⟨8126431,98990059,98990059,6875081606344703026459952052999,[(73,17781839485836183171706410193153),(8191,6875081606344703026459952052999),(13183,6875081606344703026459952052999),(131071,10141282475904666512092000695347),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(1566847,6875081606344703026459952052999),(1572607,6875081606344703026459952052999)]⟩ else 
  if s.den=106956589639580886241137519737590729355507021410378980502807185213213092602605815 then some ⟨8126431,82288491,82288491,8270472888388206400901788499969,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(8191,8270472888388206400901788499969),(12241,8270472888388206400901788499969),(13183,8270472888388206400901788499969),(253951,20936764613160060689822747378833),(1048573,8270472888388206400901788499969),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=159821597167777916143432645498486821154548238392356158764227125559944128358364285 then some ⟨4194271,49903507,49903507,13637613361359090993880434392388,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(8191,13637613361359090993880434392388),(13183,13637613361359090993880434392388),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1566847,13637613361359090993880434392388),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=486966443652747178598421873930861527522289696223163634570671053575256716516934272536195 then some ⟨16252861,284671389,284671389,2390702965382576353420431776738,[(73,18745316490241373189382034873270),(8191,2390702965382576353420431776738),(13183,3354179969787766371096056456855),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1566847,2390702965382576353420431776738),(1572607,2390702965382576353420431776738),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=869175345701368940957453415658669168347202279506967468906407896939396485331686575796265 then some ⟨8126431,661085053,661085053,1029466224888126349646494298917,[(73,19425934860488598191269003612180),(6143,27047617235871534684335614133289),(8191,1029466224888126349646494298917),(12241,6786761816312516429798292440262),(13183,2673561599540541369209087717944),(1048573,1029466224888126349646494298917),(4194271,20282570392060316055143472046468),(8126431,41873536955457496522258188088961)]⟩ else 
  if s.den=1303243490363822748268358985871655743773963261661000522262337035892119525705138152221755 then some ⟨25161727,492386641,492386641,1382175463695971651933483741416,[(73,19249580241084675540125508890931),(12241,6786761816312516429798292440262),(13183,2849916218944464020352582439194),(131071,10141282475904666512092000695347),(507901,1382175463695971651933483741416),(2096893,1382175463695971651933483741416),(25161727,1382175463695971651933483741416)]⟩ else none
private def state349 : State := ⟨524287,[31,73,6143,12241,13183,131071,262111,524287],0,50178582346519415964164989083988764043339000079054094043372805160960,25100808386711729430931765308629960325299690107119672940301207460605⟩
private def pick349 (s : State) : Option Offer :=
  if s.den=41239459970952613080423027848428210184640407940794544609673181042517290652155255 then some ⟨8126401,1148982097,1148982097,592319702473028983084972484879,[(31,7517476256200585468083953079537),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,5492710828397214456197445637820),(131071,10141282475904666512092000695347),(262111,592319702473028983084972484879),(1048573,592319702473028983084972484879),(1566847,592319702473028983084972484879)]⟩ else 
  if s.den=41391063343478894875227011032751214594556327459253575119321996480658283100145655 then some ⟨8126401,189377649,189377649,3593690899826710420968153506139,[(31,6505093542298899962140699358679),(73,17781839485836183171706410193153),(12241,6786761816312516429798292440262),(13183,6505093542298899962140699358679),(131071,10141282475904666512092000695347),(262111,3593690899826710420968153506139),(1048573,3593690899826710420968153506139),(1572607,3593690899826710420968153506139)]⟩ else 
  if s.den=61849259352033550357070815818863486217780543663196636204617429801959414271218045 then some ⟨4194271,151897649,151897649,4480416506261245208125302945693,[(31,42543400085610946278639447316124),(73,17781839485836183171706410193153),(13183,6505093542298899962140699358679),(131071,41203982991997456818272988062831),(262111,4480416506261245208125302945693),(524287,40564901414425672137713545389419),(1566847,4480416506261245208125302945693),(1572607,4480416506261245208125302945693)]⟩ else 
  if s.den=79900999357973936647276128902743098704731198154351722289602638644145085259401655 then some ⟨16777183,882582649,882582649,771105952074837273315520635013,[(73,19555114996895242729434490444132),(6143,27047617235871534684335614133289),(13183,2544381463133896831043600885992),(262111,771105952074837273315520635013),(524287,771105952074837273315520635013),(758941,7005698852221329533617899420247),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=259412554871713111289701767735400373202136618650779418530576951912894114454755980820195 then some ⟨16777183,138768381,138768381,4904321351431468577317690366825,[(31,11268747146933044287862266238074),(73,17781839485836183171706410193153),(13183,6505093542298899962140699358679),(262111,4904321351431468577317690366825),(524287,9667974956065612903039257246220),(1566847,4904321351431468577317690366825),(1572607,4904321351431468577317690366825),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1340513688111611244361758066132910168956338277244821091217842465815693973947584036437865 then some ⟨25161727,1166737981,1166737981,583305544967835350623379779101,[(73,19649015200448743690780560872088),(6143,6761903905861361535359100591003),(13183,2450481259580395869697530458036),(262111,583305544967835350623379779101),(758941,7005698852221329533617899420247),(4194271,20282570392060316055143472046468),(16777183,583305544967835350623379779101)]⟩ else 
  if s.den=1345441651141453347202122870517586737189426466963801948549964172878068764856645161692215 then some ⟨16777183,379031925,379031925,1795534067062759758104147071157,[(73,19042900939401281487040177226060),(12241,6786761816312516429798292440262),(13183,3056595520627858073437914104064),(262111,1795534067062759758104147071157),(761731,1795534067062759758104147071157),(4194271,20282570392060316055143472046468),(16777183,1795534067062759758104147071157)]⟩ else 
  if s.den=4352211905580272391606692572720307639480542042105339397321080617824824617830386310564901610685 then some ⟨16777183,174943413,174943413,3890199248838691211121788362867,[(31,6505093542298899962140699358679),(73,17781839485836183171706410193153),(13183,6505093542298899962140699358679),(262111,3890199248838691211121788362867),(1566847,3890199248838691211121788362867),(1572607,3890199248838691211121788362867),(4194271,20282570392060316055143472046468),(16777183,3890199248838691211121788362867)]⟩ else none
private def state350 : State := ⟨262111,[31,73,6143,12241,13183,131071,262111],0,95708050435103256157236078422524955832174301298244655691857920,47876083875266274828351199454935865900355511594069036501574915⟩
private def pick350 (s : State) : Option Offer :=
  if s.den=79890941000704680915551481477749572173433431360442685419203193732959964179483365 then some ⟨4194271,785288437,785288437,866643008831004762300796764265,[(73,19507346468517158984941852379506),(6143,27047617235871534684335614133289),(13183,2592149991511980575536238950618),(524221,866643008831004762300796764265),(758941,7005698852221329533617899420247),(4194271,20282570392060316055143472046468)]⟩ else none
private def state351 : State := ⟨4194271,[73,8191,13183,524287,761731,783421,4194271],0,187695091042703088734003575483830104156148313315546432483697660786020485052320165396480,93890479164861639070984636547789403910855712086519092704216064270173808646606502803205⟩
private def state352 : State := ⟨761731,[73,8191,13183,131071,391711,524287,761731],0,57121625801581010221589158712751319556498994991062989129366919640220958720,28573922268970849591267615210862459959905403565672017458795891024183875255⟩
private def state353 : State := ⟨67108351,[73,13183,524287,1572607,6267367,65003713,67108351],0,2648264990971041311598153832135263541139084258840182009035149178243972962685065819045736366850638591893176320,1324737960968001647870591643181899778065943133128282065117998552462920502132124266150130200819547072440621345⟩
private def state354 : State := ⟨6267367,[31,73,13183,131071,524287,1048447,1572607,6267367],0,607081075239059235327025646577756587931329721297094927164822918054786779869063007228594749440,303679342079540830173609572940917493635549368292616514226856545864951825705258492964606054815⟩
private def pick354 (s : State) : Option Offer :=
  if s.den=303679342079540830173609572940917493635549368292616514226856545864951825705258492964606054815 then some ⟨67108351,2140990805,2140990805,317873730355360833474830927574,[(31,2617085130276399994971479926596),(73,1482062055934075715751005408574),(13183,317873730355360833474830927574),(131071,317873730355360833474830927574),(524287,317873730355360833474830927574),(1048447,317873730355360833474830927574),(1572607,1482062055934075715751005408574),(6267367,3393394410227740709247552806858)]⟩ else none
private def state355 : State := ⟨16777183,[31,73,6143,13183,783421,2096893,4194271,16777183],0,9088519722233510758135889949490633630800243276738894911953498914011078161742281925643668051585925120,4546337975168789923605550407909234723073153462815923661802105642944975943713374755513367489534305115⟩
private def state356 : State := ⟨4194271,[31,73,6143,13183,524287,783421,2096893,4194271],0,541719022824897834948695201142851722362956934652376400709052181463294326493783576888926535680,270983393050477539859078273623720664134923810678820375375419439779906790294495491615807462405⟩
private def state357 : State := ⟨8126401,[73,6143,13183,524287,2096893,6267367,8126401],0,6578107907997816444676797019205277607372306312885640269408238720339410320619339565643445590388899840,3290558106472471844485695886734396141522227648781123938477596725097792243228909395133544341145206685⟩
private def state358 : State := ⟨16777183,[31,73,6143,13183,131071,2096893,6267367,16777183],0,13580687584042044448523275629467810746990481090603683863740877220577917435112077134663060609596129280,6793449587883017906362738040381004636715848975611792140397622718490799723103982170283595757827796355⟩
private def pick358 (s : State) : Option Offer :=
  if s.den=21757626230361488049758848037410327391821342707175372786359065639165333053170890658836886146059739248859172086872664318555676404585 then some ⟨67108351,2155743929,2147483646,315698318657715179364770097824,[(31,2617085130276399994971479926596),(2096893,654352093076100491135970691276),(6267367,3393394410227740709247552806858),(16777183,315698318657715179364770097824),(25161727,315698318657715179364770097824),(61590973,1381218511932572389284818559031),(67108351,1267660295320767004035539524237)]⟩ else none
private def state359 : State := ⟨2096893,[31,73,6143,13183,131071,524287,783421,2096893],0,129156865082879182596811842709021189460997506755016460713337661807172812467523226173440,64607983854757487024343032108254489072099492540854030503851429671546447593513984102555⟩
private def pick359 (s : State) : Option Offer :=
  if s.den=64607983854757487024343032108254489072099492540854030503851429671546447593513984102555 then some ⟨8126401,674321965,674321965,1009257845904332846293608743509,[(31,13618235720789628940543774845503),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,5701179900112866387801763767135),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(783421,1009257845904332846293608743509),(2096893,1009257845904332846293608743509)]⟩ else 
  if s.den=404921945947839867179295716115214612412336980267294702596831823226271044614818958002877822685 then some ⟨25161727,1222266685,1222266685,556805435502708581905551336257,[(31,13957575028590847138834817900942),(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(13183,5474953694912054255607735063509),(131071,10141282475904666512092000695347),(524287,6979147074407810052066705583351),(2096893,654352093076100491135970691276),(6267367,3393394410227740709247552806858)]⟩ else none
private def state360 : State := ⟨67108351,[31,73,8191,13183,1048573,1572607,6267367,67108351],0,40745106551786115654704024991209655775791030213557572016947665626802882212812267358906372744219197440,20381869032522079013156847410726397697894187215850725151478995058174780583259215689047983783880572835⟩
private def state361 : State := ⟨6267367,[31,73,8191,13183,131071,1048573,1572607,6267367],0,607154032806320674581667941886125526905965895475388399002074520125347173073364509963027742720,303715837579172210820034117821288705155252394979139409214197426161980653991322416625137813085⟩
private def pick361 (s : State) : Option Offer :=
  if s.den=303715837579172210820034117821288705155252394979139409214197426161980653991322416625137813085 then some ⟨67108351,2134443925,2134443925,318848729578068876617008907772,[(31,2634754557871190122439679965826),(73,1618149142006953638092622261764),(8191,336518157172859004085208947002),(13183,318848729578068876617008907772),(131071,318848729578068876617008907772),(1048573,555684046534244466363842535692),(1572607,1363644397455987920877588594614),(6267367,3393394410227740709247552806858)]⟩ else 
  if s.den=2331284672546557875055355955842613239805203910216628056542443967680452111049595216902722510873028089131149565 then some ⟨260046847,6283104043,2147483646,108316642408634538494900619119,[(31,108316642408634538494900619119),(8191,158476879433362409020044907229),(13183,108316642408634538494900619119),(131071,158476879433362409020044907229),(1048573,316913557049165736464488099147),(1572607,108316642408634538494900619119),(38273023,108316642408634538494900619119),(200555743,424174299692221682172916247037)]⟩ else none
private def state362 : State := ⟨783421,[31,73,6143,8191,13183,131071,524287,783421],0,58748140197242859942627882112161579491988725239176703971615858226228101120,29387553818709507631487318195149047687765170600674434399528620657498717705⟩
private def pick362 (s : State) : Option Offer :=
  if s.den=30814995470345684545671551701842022381102988232260993701616924348695402920084965 then some ⟨4194271,96047257,96047257,7085727954124467364297027398331,[(31,40345914277914101974558731040970),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(8191,7085727954124467364297027398331),(13183,7085727954124467364297027398331),(131071,43401468799694301122353704337986),(783421,108588637370448275547773851864330),(1048573,7085727954124467364297027398331)]⟩ else 
  if s.den=46215072848179302667830377004918758437113321642814820257739505546327085953906935 then some ⟨4194271,34761057,34761057,19578367074449920407390063393744,[(31,41873691538804201548456217689478),(73,19578367074449920407390063393744),(8191,19578367074449920407390063393744),(13183,19578367074449920407390063393744),(131071,41873691538804201548456217689478),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(1572607,19578367074449920407390063393744)]⟩ else 
  if s.den=48454054482455045344178755279676057527116150736444269854766211371529994287115864279945 then some ⟨16777183,406251229,406251229,1675231199957494594869888294821,[(31,13890919761239467782837753136702),(73,17781839485836183171706410193153),(13183,4489838465160026954637527633425),(131071,10141282475904666512092000695347),(524287,7045802341759189408063770347591),(783421,1675231199957494594869888294821),(1048447,4763887423916335209774640113553),(1572607,1675231199957494594869888294821)]⟩ else 
  if s.den=129230911186444677844352703558894356619495515831671132182433457396208004077697570460585 then some ⟨6267367,67296057,67296057,10112995681780834899832975576319,[(31,10468361051499328595450761742147),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,10112995681780834899832975576319),(524287,40564901414425672137713545389419),(783421,10112995681780834899832975576319),(1048447,10112995681780834899832975576319),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=193105678710282244816161681170767708420189766605780410634606450222434356266542431112545 then some ⟨6267367,59413099,59413099,11454792719058080557736084678289,[(31,41873691538804201548456217689478),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,11454792719058080557736084678289),(131071,41873691538804201548456217689478),(524287,40564901414425672137713545389419),(1048447,11454792719058080557736084678289),(6267367,11454792719058080557736084678289)]⟩ else 
  if s.den=809937548149854221247327270645797047163257752571393208692821430580899969892427189084845229695 then some ⟨6267367,183979129,183979129,3699140970723243976911909474599,[(31,12255255691875292571293538297897),(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,5737256833122627995683936131258),(524287,40564901414425672137713545389419),(1048447,5234814389075787909825435929440),(4194271,20282570392060316055143472046468),(6267367,3699140970723243976911909474599)]⟩ else none
private def state363 : State := ⟨52310143,[73,131071,391711,1048573,1572607,2096893,52310143],0,14220904276413385033765042752913949814581424719796869580288889132890049307811946031180508870695976960,7113703542242449572428044361915494741275340510707795961557730086976998293054749503713363642340250715⟩
private def state364 : State := ⟨2096893,[31,73,13183,131071,391711,1048573,1572607,2096893],0,271857486693467810636595509140902954015600200217320556033814189708406256878435395459444899840,135990902227937889071112735476855697780740926491212152900398878415931653886986114790650900005⟩
private def pick364 (s : State) : Option Offer :=
  if s.den=2095364013133342955414379861641239493638766383152028494466252421141655053870230186248041361652335063843329855 then some ⟨229600621,9173773345,2147483646,74185911101979261612850455144,[(31,2617085130276399994971479926596),(13183,74185911101979261612850455144),(391711,848347377976858460782254278481),(1048573,316913557049165736464488099147),(2096893,654352093076100491135970691276),(67108351,1267660295320767004035539524237),(229600621,1482062055934075715751005408574)]⟩ else none
private def state365 : State := ⟨524287,[31,73,6143,8191,13183,131071,391711,524287],0,74989137651537562058032429663912399054390513974813962298245209128960,37511828019301892126311801949589106863059798755298153099710909788605⟩
private def pick365 (s : State) : Option Offer :=
  if s.den=272013258415415225255740318719766351638603412999720485383712427945759785492260758497976835735 then some ⟨4194271,142208309,142208309,4785688956064282621676833347787,[(31,6729656258804652606215000649505),(73,17781839485836183171706410193153),(13183,6280530825793147318066398067852),(391711,4785688956064282621676833347787),(1048447,5234814389075787909825435929440),(1048573,4785688956064282621676833347787),(1572607,4785688956064282621676833347787),(4194271,20282570392060316055143472046468)]⟩ else none
private def state366 : State := ⟨1048447,[73,6143,13183,131071,524287,758941,1048447],0,152330534572928554362701220581522402242319149591989888965861773977877217280,76200348509047245139965597784563378575483100341003230998938486769114190985⟩
private def state367 : State := ⟨131071,[31,73,6143,8191,12241,13183,131071],0,365141811268096295313591435808070427268397865409613660160,182655759869926385494508812888188080242170346128430460765⟩
private def pick367 (s : State) : Option Offer :=
  if s.den=182655759869926385494508812888188080242170346128430460765 then some ⟨524287,28710913,28710913,23704043610242451256313207972994,[(31,356828018874949655248573695006176),(73,23704043610242451256313207972994),(6143,642167423794826412118275551118880),(8191,649117583396643152748686355676436),(12241,539902597302715149514318252794095),(13183,23704043610242451256313207972994),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=95764040374924094871759541982709464025926764260636420983099555 then some ⟨1048447,42735541,42735541,15925029095615682668595425406304,[(31,41873691538804201548456217689478),(73,17781839485836183171706410193153),(6143,432762391750938840960004740452178),(8191,15925029095615682668595425406304),(12241,434353302010457266972471586144099),(13183,15925029095615682668595425406304),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=72679256566185267486068058551899503337300884394731665977334559371255 then some ⟨1048573,16750741,16750741,40628933003135618115446308605903,[(73,40628933003135618115446308605903),(6143,432762391750938840960004740452178),(8191,40628933003135618115446308605903),(13183,40628933003135618115446308605903),(131071,162260592151167408613834878265715),(524287,40628933003135618115446308605903),(758941,448365308088832402381445973900135)]⟩ else 
  if s.den=100403520838968042496011676513145789429590838208771473670467779141085 then some ⟨1048573,51478405,51478405,13220392781048226473348372290547,[(31,41873691538804201548456217689478),(73,17781839485836183171706410193153),(6143,432762391750938840960004740452178),(12241,434353302010457266972471586144099),(13183,13220392781048226473348372290547),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=76209506095374584483668842359940917912903600252436967188851630923594969115 then some ⟨1048573,64580857,64580857,10538180591841277778750276027826,[(73,17781839485836183171706410193153),(6143,432762391750938840960004740452178),(8191,10538180591841277778750276027826),(13183,10538180591841277778750276027826),(131071,162260592151167408613834878265715),(758941,448365308088832402381445973900135),(1048573,10538180591841277778750276027826)]⟩ else none
private def state368 : State := ⟨1048447,[6143,12241,13183,149503,253951,524287,1048447],0,58139715507288800423375549592098085391398992475596500387918160936577269760,29083198293671287680919704379162244754282035947579881754406621087023557155⟩
private def pick368 (s : State) : Option Offer :=
  if s.den=95553153552728155553162112209772972943406210396682002114892801508261893725529710134505 then some ⟨2096893,130933525,130933525,5197788219952658625258498271269,[(6143,27047617235871534684335614133289),(13183,5197788219952658625258498271269),(149503,5197788219952658625258498271269),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1566847,5197788219952658625258498271269),(2096893,5197788219952658625258498271269)]⟩ else none
private def state369 : State := ⟨253951,[6143,8191,12241,13183,149503,253951],0,105768437619161845285716149661908912244273199286010331256586240,52908639451979550576959138753171783644037332994095071010527395⟩
private def state370 : State := ⟨262111,[31,6143,12241,13183,149503,262111],0,109166995027539651554347401950692527746073812418310310398525440,54608709536082992314569884811371521997244623523495686796430595⟩
private def state371 : State := ⟨524287,[31,6143,8191,13183,149503,391711,524287],0,85534485133785031722443240085400080171414180002522175746435941662720,42786969080648585717359242905520063502590421171070181679136347064765⟩
private def state372 : State := ⟨149503,[31,6143,8191,12241,13183,149503],0,416489878477672336842065231468580331103016315232840581120,208341922071500212942493389485262053089128741348114679645⟩
private def pick372 (s : State) : Option Offer :=
  if s.den=208341922071500212942493389485262053089128741348114679645 then some ⟨524287,3780773,3780773,180006769473300017463822666651380,[(31,391361288358573609227415307246651),(6143,573100884827578504160592326637929),(8191,649117583396643152748686355676436),(12241,505369327819091195535476640553619),(13183,180006769473300017463822666651380),(149503,180006769473300017463822666651380)]⟩ else 
  if s.den=82899854997782850859226167174162335279630842212736366233640154036215 then some ⟨1048447,36648709,36648709,18569951095463606287652566830214,[(6143,432762391750938840960004740452178),(8191,18569951095463606287652566830214),(13183,18569951095463606287652566830214),(149503,18569951095463606287652566830214),(524287,649039583206376793321535588270083),(758941,448365308088832402381445973900135)]⟩ else 
  if s.den=86916104272860436634803097295248977936923117625416804968561318578807508105 then some ⟨1048573,14935325,14935325,45567453928312703401281807718516,[(6143,432762391750938840960004740452178),(13183,45567453928312703401281807718516),(149503,45567453928312703401281807718516),(524287,45567453928312703401281807718516),(758941,448365308088832402381445973900135),(1048447,324558791698321576374343177838218)]⟩ else none
private def state373 : State := ⟨524287,[73,6143,13183,253951,391711,524221,524287],0,19963754373722438156280989813921709187068257309353030893365497719557687649239040,9986451679527969674222010043712512920886643179596413458975723501573526745805655⟩
private def pick373 (s : State) : Option Offer :=
  if s.den=127623679525169215098661303459499756767734131598724985577054480392548155763081825800427214135 then some ⟨16252861,263723213,263723213,2580602314449570000221213802911,[(73,18650366815707876365981643860183),(13183,3449129644321263194496447469941),(391711,2580602314449570000221213802911),(524221,2580602314449570000221213802911),(524287,40564901414425672137713545389419),(1572607,2580602314449570000221213802911),(8126431,10468383272722113071085193442145)]⟩ else none
private def state374 : State := ⟨391711,[73,6143,13183,253951,262111,391711],0,72636859213318135434485063830147935029182028575892395480090033520640,36335212225692275934249659754057498203484363955275327114723166652765⟩
private def pick374 (s : State) : Option Offer :=
  if s.den=23469952126675707472006133483861422734048344037917093084069848258569581740579429484585 then some ⟨1572607,35046499,35046499,19418907829905547111189314940233,[(73,19418907829905547111189314940233),(13183,19418907829905547111189314940233),(253951,83747073910914993044516376177921),(262111,19418907829905547111189314940233),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(1572607,19418907829905547111189314940233)]⟩ else 
  if s.den=98078947466403823616503230290469255401635849672799598481598642209759719530115445125090276605 then some ⟨6267367,130942301,130942301,5197439854381945884139833581079,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(13183,5197439854381945884139833581079),(253951,83747073910914993044516376177921),(262111,5197439854381945884139833581079),(1048573,5197439854381945884139833581079),(6267367,5197439854381945884139833581079)]⟩ else none
private def state375 : State := ⟨262111,[73,6143,12241,13183,253951,262111],0,185434347718012558804644901943642101924837708765349020402974720,92760254947377724736475768497840239879616257790246705133946115⟩
private def state376 : State := ⟨391711,[73,6143,8191,13183,253951,391711],0,277121456527431538557887711475048586211932412769703010469150720,138625285568679971211622784828021327618773588118298457961410115⟩
private def pick376 (s : State) : Option Offer :=
  if s.den=138625285568679971211622784828021327618773588118298457961410115 then some ⟨524287,3694287,3694287,184220861519929807003827589698239,[(73,184220861519929807003827589698239),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(13183,184220861519929807003827589698239),(253951,184220861519929807003827589698239),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=72679435094946516066628074989128817793263948193778343629213824963005 then some ⟨783421,10659257,10659257,63847295720693940199279294500878,[(73,63847295720693940199279294500878),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(13183,63847295720693940199279294500878),(253951,83747073910914993044516376177921),(391711,63847295720693940199279294500878),(524287,649039583206376793321535588270083)]⟩ else none
private def state377 : State := ⟨13183,[31,73,6143,8191,12241,13183],0,2785810938019533503063899504150927942416365550305280,1393563487498580048176246560171113978242100435095715⟩
private def pick377 (s : State) : Option Offer :=
  if s.den=1393563487498580048176246560171113978242100435095715 then some ⟨391711,4223697,524286,161130103282000798572139340218661,[(31,386642121810748804504494475638471),(73,161130103282000798572139340218661),(6143,582539217923228113606433989854288),(8191,649117583396643152748686355676436),(12241,510088494366916000258397472161799),(13183,161130103282000798572139340218661)]⟩ else 
  if s.den=185543513189434343346569473385043610706015271957586954742689955 then some ⟨524287,3867821,3867821,175955592009526016567661537300599,[(73,175955592009526016567661537300599),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(13183,175955592009526016567661537300599),(253951,175955592009526016567661537300599),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=191505431306022914534349820392229862633989899421837576125162755 then some ⟨524287,3817541,3817541,178273064740333352523718596568717,[(31,390927862175331942992389289725985),(73,178273064740333352523718596568717),(6143,573967737194061836630644361679260),(12241,505802754002332861770502658074285),(13183,178273064740333352523718596568717),(262111,178273064740333352523718596568717),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=286194719040076692222625919918129157960645747383465092199730755 then some ⟨524287,6733745,6733745,101067791227894273829310319126064,[(31,280875773427236808847154079074473),(73,101067791227894273829310319126064),(6143,612570373950281375977848500400587),(8191,649117583396643152748686355676436),(13183,101067791227894273829310319126064),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=54500356210088947895746325709339258776003855289896954065646608880885 then some ⟨2721508,522529837,522529837,1302441861979025949721506936385,[(73,19289447041943148391231497293446),(8191,1302441861979025949721506936385),(13183,2810049418085991169246594036678),(97927,13573662511942927488648356049027),(253951,83747073910914993044516376177921),(1572607,1482062055934075715751005408574)]⟩ else 
  if s.den=94237735892426892420065982101737034921195862642530371900766970834455 then some ⟨524287,29433001,29433001,23122505715332151380919302617615,[(73,23122505715332151380919302617615),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(13183,23122505715332151380919302617615),(507901,23122505715332151380919302617615),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=100391168704674638280111397195835130819852819064815115993908944588855 then some ⟨524287,9571181,9571181,71105617357134603026183416117984,[(31,364136000329532255618005494613302),(73,71105617357134603026183416117984),(6143,627551460885661211379411951904627),(12241,532594615848132549144886453186968),(13183,71105617357134603026183416117984),(524221,71105617357134603026183416117984),(524287,649039583206376793321535588270083)]⟩ else none
private def state378 : State := ⟨16777183,[6143,12241,16381,63487,4194271,7699423,16777183],0,1968732972337523127758856154970772000852475064396802772479345081696557553127035533242631454720,984816672498315935972061755418711241964824185328933026415027329886511667751112638700538266135⟩
private def state379 : State := ⟨524287,[6143,12241,16381,63487,131071,240607,524287],0,3633732219205550026460971849506130336962437029724781274244885058536079360,1817697805865079675115586506436538787140777337382081908921883280459299465⟩
private def pick379 (s : State) : Option Offer :=
  if s.den=7623917193903533594026726131938087975279735303638882070215696308615306426365015 then some ⟨16777183,258831749,258831749,2629371151225643987464417338012,[(6143,27047617235871534684335614133289),(12241,6786761816312516429798292440262),(16381,20286125313283573620623992977273),(63487,2629371151225643987464417338012),(240607,2629371151225643987464417338012),(524287,2629371151225643987464417338012),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=58699763392836326335122037794945149132892225430749192305706347119567788451202602886345 then some ⟨33548287,1456574257,1456574257,467236552184841288820573474452,[(6143,6761903905861361535359100591003),(12241,6786761816312516429798292440262),(16381,467236552184841288820573474452),(63487,467236552184841288820573474452),(524287,467236552184841288820573474452),(4194271,20282570392060316055143472046468),(7699423,11048957109185180910587569939311)]⟩ else none
private def state380 : State := ⟨67108351,[73,103,63487,524287,1572607,6267367,33548287,67108351],0,102839062512965771516598235466890734204409005145943240279362643675045159044309281950710446539207810450718720,51443042868443048009735908983160472273572733015222605414061977267876001331095304690808861017507876632696285⟩
private def state381 : State := ⟨67108351,[73,16381,63487,524287,1572607,6267367,54001663,67108351],0,165536926948408611400382288797446729717468814339065463627753750590537253750097499937508885559235183808348160,82806310339368886802315101093158780316810766948459246445344597103676278603117949503513526937494527030975965⟩
private def state382 : State := ⟨6267367,[73,103,16381,63487,131071,524287,1572607,6267367],0,45678430418472903628975230689103044237551508155849375587644442863345607223157653456520478720,22849659475877147597381776502989130610403111153058988282363870957885465594718429727354659805⟩
private def pick382 (s : State) : Option Offer :=
  if s.den=22849659475877147597381776502989130610403111153058988282363870957885465594718429727354659805 then some ⟨108003121,834283517,834283517,815747548614072555057742097120,[(73,3151594822175540945780730659714),(103,920911080864633208748620956702),(16381,1916270546551345008124278714346),(63487,1437339083043545658866370160825),(131071,815747548614072555057742097120),(524287,815747548614072555057742097120),(1572607,1429480289808795388905565978783),(6267367,3393394410227740709247552806858)]⟩ else 
  if s.den=1533402968337639653843902938566147126187776234751497309357761761960484042928788128312150811679531555 then some ⟨153064063,2421010197,2147483646,281107751914965159036357918679,[(73,1781057696180366643193072370241),(103,1004535177778805598404879186079),(16381,879099032407547013920491842013),(63487,406543897286223743520745262745),(524287,281107751914965159036357918679),(1572607,1183066415687784788308938446907),(6267367,3393394410227740709247552806858),(67108351,1267660295320767004035539524237)]⟩ else none
private def state383 : State := ⟨524287,[73,103,6143,16381,63487,131071,391711,524287],0,5915748915453536091755387207049413679313365032698636464693661125354455040,2959233211141887911071587717825179836204686611791313995958969696110223945⟩
private def pick383 (s : State) : Option Offer :=
  if s.den=3645814817590408794854645739269637570355000936287756610130517481724856003281510357915 then some ⟨16777183,1156615729,1156615729,588410408727786657072816977802,[(73,17781839485836183171706410193153),(103,12602662744748058438030096460060),(16381,20286125313283573620623992977273),(63487,1295253370614616972625791961252),(131071,10141282475904666512092000695347),(524287,2984421301204078328406258803607),(783421,588410408727786657072816977802),(1572607,1315811719865652439913103419124)]⟩ else 
  if s.den=9723685167870765859749950139794749763831930121158423690679702995466504672648375423995 then some ⟨6267367,66119209,66119209,10292995698751885052447454640051,[(73,17781839485836183171706410193153),(103,12602662744748058438030096460060),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63487,10292995698751885052447454640051),(524287,40564901414425672137713545389419),(783421,10292995698751885052447454640051),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=20467017233223747639676344038985241360174467573090824527409578205324535575996066722770191045 then some ⟨4194271,274106869,274106869,2482844506322375040250265362243,[(73,17781839485836183171706410193153),(103,12602662744748058438030096460060),(16381,20286125313283573620623992977273),(63487,2482844506322375040250265362243),(391711,2482844506322375040250265362243),(1048573,2482844506322375040250265362243),(1572607,2482844506322375040250265362243),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=22993477405307744967270072248087025443343851354573666440115464713457943819266432659640952645 then some ⟨16777183,111500937,111500937,6103668293315570316030162283422,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63487,6103668293315570316030162283422),(391711,6103668293315570316030162283422),(524287,6103668293315570316030162283422),(1924861,11048926973488781688397119838423),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=60941903539502698214123465757795001443098032387654306410984178123587920990702230735957271165 then some ⟨6267367,538827721,538827721,1263046995018797347523159846603,[(73,17781839485836183171706410193153),(103,12602662744748058438030096460060),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63487,1814421991544588763561035005983),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6267367,3393394410227740709247552806858)]⟩ else 
  if s.den=385765778235213208633219012529377425788635926100480288846775692627726486259551866487972976819499035 then some ⟨16777183,820473853,820473853,829477662637808552964026283070,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(63487,829477662637808552964026283070),(391711,848347377976858460782254278481),(1924861,11048926973488781688397119838423),(4194271,20282570392060316055143472046468),(16777183,829477662637808552964026283070)]⟩ else none
private def state384 : State := ⟨131071,[73,103,6143,12241,16381,63487,131071],0,28805335567846611076449693505808481852401974177141595402403840,14409348180401023381348110500172835434205583632998895762561385⟩
private def pick384 (s : State) : Option Offer :=
  if s.den=14409348180401023381348110500172835434205583632998895762561385 then some ⟨524287,5471069,5471069,124393374282407501518761546393134,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(12241,434353302010457266972471586144099),(16381,124393374282407501518761546393134),(63487,124393374282407501518761546393134),(131071,162260592151167408613834878265715)]⟩ else none
private def state385 : State := ⟨149503,[103,6143,12241,16381,63487,149503],0,32856085882075040759075431655062799612896001795802132255866880,16435678227941300505692995125598640552983019660216477429715305⟩
private def state386 : State := ⟨63487,[73,103,6143,12241,16381,63487],0,219767269652150047885510967298953871554580491463787806720,109935440947280659957947299556521545072560548351648310935⟩
private def pick386 (s : State) : Option Offer :=
  if s.den=22577329929136787779688777211016775916905239235157387949729304698295 then some ⟨524287,7385213,7385213,92152350086839327034541754565987,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(16381,92152350086839327034541754565987),(63487,92152350086839327034541754565987),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else none
private def state387 : State := ⟨149503,[31,103,6143,16381,97927,131071,149503],0,6642644187375163027519460895209269348111854789903094105914904412160,3322858805147610902775510264516191141222636122681074462755810780255⟩
private def pick387 (s : State) : Option Offer :=
  if s.den=5565939829272911697990283133277412137445687244273797773419303408142230911616123809985 then some ⟨4194271,58185327,58185327,11696500972519702895658715037617,[(103,12602662744748058438030096460060),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(149503,11696500972519702895658715037617),(253951,83747073910914993044516376177921),(1572607,11696500972519702895658715037617),(4194271,20282570392060316055143472046468)]⟩ else none
private def state388 : State := ⟨16252861,[73,6143,16381,97927,210943,1048573,4194271,16252861],0,724873694188980506557477609894837335875910874648212021294538344130651276861093470441223625805655462379520,362602627387517483222248695809817373944249013420195961603252995729152680522199657345853968846408553914455⟩
private def state389 : State := ⟨524287,[73,6143,16381,97927,131071,210943,253951,524287],0,1247891739221430717339248399003831519169078473457581170408339652426770163957760,624232124709429077982298013058431630245268254223726442768019228927869746672735⟩
private def pick389 (s : State) : Option Offer :=
  if s.den=654552951702940176587132174446718829821171669136135507272590226934583163877869757155 then some ⟨4194271,137885061,137885061,4935739440561127408332866566768,[(73,17781839485836183171706410193153),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(210943,4935739440561127408332866566768),(253951,83747073910914993044516376177921),(1048573,4935739440561127408332866566768)]⟩ else 
  if s.den=2745372463292042597394287452448813833072875517879288210223714283715141061341196664212259005 then some ⟨25161727,234073437,234073437,2907483833126596619875108745738,[(73,18486140316931629770441231401671),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(210943,3611784664222043218609929954256),(253951,20936764613160060689822747378833),(1048573,2907483833126596619875108745738),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=4117397599766834767784825861178164777833527612808639736494535572220929624406307679595839295 then some ⟨4194271,121292445,121292445,5610940845012044459378728946091,[(73,17781839485836183171706410193153),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(210943,5610940845012044459378728946091),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1572607,5610940845012044459378728946091),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=22310079892242817016785456776491066646312240867635301969496508690325517490256002149151092158261155 then some ⟨33548287,1097304001,1097304001,620215303344981539830136110899,[(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(16381,2187964512011741167648067614186),(97927,13573662511942927488648356049027),(210943,690560113618912054630382192882),(1048573,620215303344981539830136110899),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=69078312434671897108005972238042535141603264885862268899967707732840925151957444318219531137101635 then some ⟨25161727,794622529,794622529,856462922965876451920669385985,[(73,19511650772011989854418451081548),(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(210943,2586274209141683134632710274380),(253951,20936764613160060689822747378833),(1048573,856462922965876451920669385985),(4194271,20282570392060316055143472046468),(25161727,856462922965876451920669385985)]⟩ else 
  if s.den=561360139596803179487310080980368236893314161469682603719033479119098212223546686188353062638007976814685 then some ⟨33554167,446989841,446989841,1522550786208756200628616109563,[(73,17781839485836183171706410193153),(16381,2223136917148706425048190655177),(97927,13573662511942927488648356049027),(210943,1522550786208756200628616109563),(1048573,1522550786208756200628616109563),(4194271,1522550786208756200628616109563),(8126431,10468383272722113071085193442145),(25161727,1522550786208756200628616109563)]⟩ else 
  if s.den=687098634365489084053062076099833063958597635387631783854017327272338312522755001500861160487359933336935 then some ⟨33548287,386581537,386581537,1760468798182353253271765058101,[(6143,6761903905861361535359100591003),(16381,1760468798182353253271765058101),(97927,13573662511942927488648356049027),(1048573,1760468798182353253271765058101),(4194271,20282570392060316055143472046468),(8126431,10468383272722113071085193442145),(30797677,1760468798182353253271765058101)]⟩ else 
  if s.den=748464963217891098967602321363817156786610548240558121804334119041034584186628063572337646088794648891485 then some ⟨33554167,423481853,423481853,1607069415184307618788919427118,[(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(97927,13573662511942927488648356049027),(210943,1607069415184307618788919427118),(1048573,1607069415184307618788919427118),(4194271,1607069415184307618788919427118),(8126431,10468383272722113071085193442145),(33548287,1607069415184307618788919427118)]⟩ else 
  if s.den=18832671073553617347952791454722634976980891870149253788473402520096014004862452386145804602708868714468398194595 then some ⟨33554167,536310897,536310897,1268974279002719810346775808405,[(73,17781839485836183171706410193153),(97927,13573662511942927488648356049027),(210943,1268974279002719810346775808405),(1048573,1268974279002719810346775808405),(4194271,1268974279002719810346775808405),(8126431,10468383272722113071085193442145),(25161727,1268974279002719810346775808405),(33548287,1268974279002719810346775808405)]⟩ else 
  if s.den=18835971871174446550648176837998799542213824557418695522183270436953234302350326840660592118717180201372068542395 then some ⟨33554167,1608876349,1608876349,423006239270583576045065732310,[(73,17781839485836183171706410193153),(16381,2056190528158626963175838224046),(97927,13573662511942927488648356049027),(210943,624221209987081609470993791191),(1048573,555684046534244466363842535692),(8126431,10468383272722113071085193442145),(25161727,423006239270583576045065732310),(33554167,633830307042730286126058675436)]⟩ else 
  if s.den=25114118369461975322572455880629188636283113699625243392228968354100754290573677211992833957250312477611252567995 then some ⟨33554167,1508413645,1508413645,451179115289610713463646249941,[(73,17781839485836183171706410193153),(6143,6761903905861361535359100591003),(97927,13573662511942927488648356049027),(210943,638307647996595178180284050006),(1048573,555684046534244466363842535692),(8126431,10468383272722113071085193442145),(33548287,451179115289610713463646249941),(33554167,633830307042730286126058675436)]⟩ else none
private def state390 : State := ⟨524287,[6143,16381,97927,131071,240607,507901,524287],0,722935778746642915725888166337681478846530789410966009183277600136263806975884656640,361633223659264956418357758480603115758344347004311982320294043095918383498325320515⟩
private def state391 : State := ⟨7699423,[16381,97927,253951,1048573,1572607,4194271,7699423],0,75797379128964393670739507087145944495892024134828440063508731238413909642796882828884380778234191544320,37916024724882888859294301283835449315508434247728465849956092587305905044752130546141598027434357256445⟩
private def pick391 (s : State) : Option Offer :=
  if s.den=37916024724882888859294301283835449315508434247728465849956092587305905044752130546141598027434357256445 then some ⟨33548287,448692689,448692689,1516772504937955267032998647463,[(16381,1516772504937955267032998647463),(97927,13573662511942927488648356049027),(253951,1516772504937955267032998647463),(1048573,1516772504937955267032998647463),(1572607,1516772504937955267032998647463),(4194271,20282570392060316055143472046468),(7699423,11048957109185180910587569939311)]⟩ else none
private def state392 : State := ⟨524287,[6143,16381,97927,131071,240607,253951,524287],0,1423376515049444411965080205113745326552230133787553522497012416049284718264320,712015183390591781505367696619229172138555244042268044993599231141341291902015⟩
private def pick392 (s : State) : Option Offer :=
  if s.den=4924528075010671430741537552078311493667568887659304580350513614761249647506330090727785449303715 then some ⟨8126431,247979997,247979997,2744433994980155302311537711905,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(240607,2744433994980155302311537711905),(253951,20936764613160060689822747378833),(1048573,2744433994980155302311537711905),(1572607,2744433994980155302311537711905),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=73462577578095163473157516068060503056783054989103537769859062383034599633340359024538951488752493883645 then some ⟨16252861,130514543,130514543,5214474327522848752010335084755,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(1048573,5214474327522848752010335084755),(1572607,5214474327522848752010335084755),(7699423,11048957109185180910587569939311),(8126431,10468383272722113071085193442145)]⟩ else 
  if s.den=1193977062078497336701506339759453895771970099893256313981769330501790106031331820915927167632437346494232358345 then some ⟨16252861,335971769,335971769,2025660476972626015273173785217,[(16381,20286125313283573620623992977273),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(1048573,2025660476972626015273173785217),(1572607,2025660476972626015273173785217),(7699423,11048957109185180910587569939311),(16252861,2025660476972626015273173785217)]⟩ else none
private def state393 : State := ⟨131071,[31,73,103,6143,16381,97927,131071],0,44431213796120257836040914592313712998393720501813289984983040,22226034294613558943803871925755276758477329034742275825607585⟩
private def pick393 (s : State) : Option Offer :=
  if s.den=11652820842220058977970100600338456785871803407637923565780323916895 then some ⟨524287,3916891,3916891,173751256759985643441890319353676,[(31,317217506193282493653444079188279),(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,576228641184235691171558500286781),(16381,173751256759985643441890319353676),(97927,173751256759985643441890319353676),(131071,173751256759985643441890319353676),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2959245505702626197514485017556551439228930347173058327453479039019402145 then some ⟨524287,38250337,38250337,17792385302170721448199246319413,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(16381,20286125313283573620623992977273),(97927,17792385302170721448199246319413),(131071,162260592151167408613834878265715),(253951,83747073910914993044516376177921),(524287,649039583206376793321535588270083)]⟩ else none
private def state394 : State := ⟨97927,[31,73,103,6143,16381,97927],0,338983259552919447601630512941846565234327091230875320320,169572478234037727215050407227802311407384768825615703135⟩
private def state395 : State := ⟨1048573,[6143,16381,131071,149503,210943,253951,783421,1048573],0,613033999596884506825475927362368981337916908609661703656364638100560848419843922316526857748480,306657237814132929176507056001849890897231039924602683046921185560517177645987815772124055624145⟩
private def pick395 (s : State) : Option Offer :=
  if s.den=306657237814132929176507056001849890897231039924602683046921185560517177645987815772124055624145 then some ⟨8126431,292321017,292321017,2328141646557958324723361286280,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2328141646557958324723361286280),(210943,2328141646557958324723361286280),(253951,20936764613160060689822747378833),(783421,2328141646557958324723361286280),(1048573,2328141646557958324723361286280)]⟩ else 
  if s.den=2492028883747142073780771411612169010733876137005528906195674776895739168454862411712877861469776276495 then some ⟨25161727,1593450709,1593450709,427101214990815838864300392278,[(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,427101214990815838864300392278),(210943,427101214990815838864300392278),(783421,427101214990815838864300392278),(1048573,427101214990815838864300392278),(8126431,10468383272722113071085193442145)]⟩ else none
private def state396 : State := ⟨8126431,[16381,149503,210943,524287,1572607,4194271,6267367,8126431],0,196402788728940672958906190811854642910022871649667903323034468370168282065769199685376850352364377211002183766507520,98246303613292328175294964695857338378500157980479566103096681993697946361924190984766392590656457744579046325798685⟩
private def state397 : State := ⟨1572607,[16381,131071,149503,210943,253951,524287,783421,1572607],0,919403086513738992679389387089018380203837625017235667166674245970286116870944645763054079836160,459912012599189701960167991945149409124802769099251698811975498950257385214309314657112756806555⟩
private def pick397 (s : State) : Option Offer :=
  if s.den=459912012599189701960167991945149409124802769099251698811975498950257385214309314657112756806555 then some ⟨6267367,135258149,135258149,5031598753002873985261688113620,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,5031598753002873985261688113620),(210943,5031598753002873985261688113620),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(783421,5031598753002873985261688113620),(1572607,5031598753002873985261688113620)]⟩ else 
  if s.den=1928995616996415990430175763743773757359295635152687522027803287957594993340206343496202979603786246405 then some ⟨8126431,226602389,226602389,3003343154700266319463865912127,[(16381,20286125313283573620623992977273),(149503,3003343154700266319463865912127),(210943,3003343154700266319463865912127),(253951,20936764613160060689822747378833),(524287,40564901414425672137713545389419),(783421,3003343154700266319463865912127),(1572607,3003343154700266319463865912127),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=23423928404552859883229997464602868622103854991839956479468465913074750382587150659737149218697708790056495235 then some ⟨16252861,259025525,259025525,2627404128770231917980860051779,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(149503,2627404128770231917980860051779),(210943,2627404128770231917980860051779),(524287,40564901414425672137713545389419),(1572607,2627404128770231917980860051779),(6267367,3393394410227740709247552806858),(8126431,10468383272722113071085193442145)]⟩ else none
private def state398 : State := ⟨391711,[6143,16381,131071,149503,210943,253951,391711],0,1423376515049444411965080205113745326552230133787553522497012416049284718264320,712016815916009705253179108959669497047686971688616893448267766437429959853495⟩
private def pick398 (s : State) : Option Offer :=
  if s.den=292451968355215067693433891585850380371448663969606963985264912944084176920431687419115365 then some ⟨4194271,32590607,32590607,20882235603708667559544049451535,[(6143,27047617235871534684335614133289),(16381,20882235603708667559544049451535),(131071,20882235603708667559544049451535),(149503,20882235603708667559544049451535),(210943,20882235603708667559544049451535),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=1226622809765196257189606661895676260730936359276467370441441051678896884816235934023060421073915 then some ⟨4194271,80895725,80895725,8412864015272462505611380760400,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(149503,8412864015272462505611380760400),(210943,8412864015272462505611380760400),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(4194271,20282570392060316055143472046468)]⟩ else none
private def state399 : State := ⟨210943,[31,6143,12241,16381,131071,149503,210943],0,14308736372249677208531422668481170996733386741292769004555526471680,7157717533818584115353012567809071123417714538653424391609045446295⟩
private def pick399 (s : State) : Option Offer :=
  if s.den=3752698252653144010086084900138914472083303302326987914003531609901666665 then some ⟨524287,4447205,4447205,153032013105282290096082644012034,[(31,384617599266569177385480301586815),(6143,586588263011587367844462337957602),(12241,512113016911095627377411646213456),(16381,153032013105282290096082644012034),(131071,162260592151167408613834878265715),(149503,153032013105282290096082644012034),(210943,153032013105282290096082644012034),(524287,649039583206376793321535588270083)]⟩ else none
private def state400 : State := ⟨149503,[31,103,6143,12241,16381,131071,149503],0,67831919240412987373575084707226425007269164997785047237918720,33931998377848917078798597572847030351411113611987240115145065⟩
private def pick400 (s : State) : Option Offer :=
  if s.den=6968580067814602491359421276450578245185774450243936811281897813372293705 then some ⟨524287,3577147,3577147,190253499182973729323046890402753,[(31,325468627404776536594022364712817),(103,190253499182973729323046890402753),(6143,567977519972741648230980214762242),(16381,190253499182973729323046890402753),(131071,190253499182973729323046890402753),(149503,190253499182973729323046890402753),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else none
private def state401 : State := ⟨131071,[31,73,103,6143,12241,16381,131071],0,453713072830245260150732319584937025144940369473626439680,226965334326728674868053467641766588974208635358402440855⟩
private def pick401 (s : State) : Option Offer :=
  if s.den=226965334326728674868053467641766588974208635358402440855 then some ⟨253951,3224225,524286,211078548749506292807341055560185,[(31,855374558552054540145388395160830),(73,353565835355234628454406665868446),(103,809811160729663990536500156555424),(6143,557564995189475366488833132183526),(12241,1737419861228656217422963965340524),(16381,211078548749506292807341055560185),(131071,211078548749506292807341055560185)]⟩ else 
  if s.den=47876748518883126862691802624757169577986492168407486081276265 then some ⟨253951,4093129,524286,166270042757478918188688706088554,[(31,387927106679618334408631817105945),(73,166270042757478918188688706088554),(6143,579969248185489053798159306919342),(12241,1737419861228656217422963965340524),(16381,166270042757478918188688706088554),(131071,166270042757478918188688706088554),(210943,166270042757478918188688706088554)]⟩ else 
  if s.den=54609448196351206273977740688882533673317417127679136086798985 then some ⟨253951,3521341,524286,193268625174862907888429213434183,[(31,394676752283964331833566943942352),(6143,566469956976797058948289053246527),(12241,1737419861228656217422963965340524),(16381,193268625174862907888429213434183),(131071,193268625174862907888429213434183),(240607,193268625174862907888429213434183)]⟩ else 
  if s.den=57638073617607073711417046161094267036589257157901658257568105 then some ⟨391711,1957237,524286,347717079659681953144534471228337,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(12241,434353302010457266972471586144099),(16381,347717079659681953144534471228337),(131071,347717079659681953144534471228337),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=22577467454826484450572882568808396435169414510578816457730259977655 then some ⟨507901,4545333,524286,149728245178488996719657110901124,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(16381,149728245178488996719657110901124),(131071,162260592151167408613834878265715),(253951,149728245178488996719657110901124),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=6012061050984946058301591867759794720910839986342255383881931376499164372488485 then some ⟨524287,3343293,3343293,203561199644146333248910345238523,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(6143,432762391750938840960004740452178),(16381,203561199644146333248910345238523),(131071,203561199644146333248910345238523),(391711,868709930614328108711481982670262),(507901,203561199644146333248910345238523),(524287,649039583206376793321535588270083)]⟩ else none
private def state402 : State := ⟨4194271,[31,73,103,8191,24481,786271,4194271],0,54945378932227775730062087210537403021730582433907020063102818102951280640,27485260096245340695411533498034939164545510220650927019335358056965513905⟩
private def pick402 (s : State) : Option Offer :=
  if s.den=27485260096245340695411533498034939164545510220650927019335358056965513905 then some ⟨14296903,112247051,112247051,6063096783200807003176851522483,[(31,6980322939660842184081959092979),(73,17781839485836183171706410193153),(103,20138541547376277182654339083536),(8191,6063096783200807003176851522483),(24481,13598975585829025747801094145959),(786271,6980322939660842184081959092979),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=344507698551825182763616617389947894956927016938908515661571617768039188939538255 then some ⟨12534271,298829729,298829729,2277433159409239791288467202216,[(31,7150148925094422285923465455169),(73,17781839485836183171706410193153),(103,12602662744748058438030096460060),(8191,2277433159409239791288467202216),(786271,6810496954227262082240452730789),(4194271,20282570392060316055143472046468),(12534271,2277433159409239791288467202216)]⟩ else none
private def state403 : State := ⟨786271,[31,73,103,8191,24481,131071,786271],0,13100099119043251303220698898530520438762813292487234986930465669120,6553048216542359970400466135362960372504664152757637029017762099055⟩
private def state404 : State := ⟨4194271,[31,73,103,24481,24571,2096893,4194271],0,153632018012968974635137296676761741443915661619055591643626315600020322585149440,76851145363715626262168665170440071519472937763199255149991484132607721984003405⟩
private def state405 : State := ⟨2096893,[31,73,103,24481,24571,131071,2096893],0,36629006896302618102769037553301679396070560425994211067767258680414699520,18322885040979857110369994015751502828375404870882032932538570858346473555⟩
private def state406 : State := ⟨131071,[31,73,103,8191,24481,24571,131071],0,16661027124256302276083465897972356180511086866233612524584960,8334337927435146368619046277127047000976335325552687341918705⟩
private def pick406 (s : State) : Option Offer :=
  if s.den=8738111597005596904739533212115021047032635843069738385572640501135 then some ⟨4194271,82081653,82081653,8291313697616164320262278524819,[(31,62998952028278914648239852953202),(73,30674188493479280333718428381301),(103,41074677968787562719810121931356),(24481,54296319916666620946153961488267),(24571,18968683100585712508896431182082),(131071,42798675927948452644371078774742),(1048447,8291313697616164320262278524819)]⟩ else none
private def state407 : State := ⟨2096893,[31,73,24481,210943,524287,786271,2096893],0,24301054677549663604840389997332813089972557773115670474273393014933125054151985725440,12156084471672612956011383144923765807038913070363849214382989598810280193344513864755⟩
private def state408 : State := ⟨240607,[31,8191,24481,24571,240607],0,30584536852364047073699116232142125517886440953908821428797440,15299341926943322796914060834209759578884063703452750366419985⟩
private def state409 : State := ⟨262111,[73,103,24481,24571,253951,262111],0,8461169336836569060490779488558077307423111376321810251710275256320,4232526319000418302498155250252836901074314818227156187224954652655⟩
private def state410 : State := ⟨524287,[73,103,8191,24481,24571,507901,524287],0,8595938965991743736953165558312816643690076677326350330177593703514767360,4299941797637144439976476913354730558346151208902885128860294108289543635⟩
private def state411 : State := ⟨786271,[73,103,8191,24481,253951,524287,786271],0,13307185485917087019822011706718490905858775845014873197603862470417448960,6656650680289968312652947088389936918496688640454105018801129174423613585⟩
private def pick411 (s : State) : Option Offer :=
  if s.den=14634521210306726143043603063559991326867158488937627092824955516928599030923200298035 then some ⟨2096893,39440497,39440497,17255480676165843623287739372644,[(73,24064305475429936630929386189911),(103,17255480676165843623287739372644),(24481,54296319916666620946153961488267),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(786271,17255480676165843623287739372644),(2096893,17255480676165843623287739372644)]⟩ else none
private def state412 : State := ⟨260045791,[24571,1048447,1048573,61595551,200548351,260045791],0,899802549492497836444859039537564150906658030046855353323496599421064032930001541187797923837605598937637952971419670282240,450106991433332917983593094084580639308970500792233076344820205791017806780096764499712386472752797623535378452092387618535⟩
private def state413 : State := ⟨1924861,[24481,24571,253951,1048447,1048573,1924861],0,34469027783659070388485716938778269168484198662667501385175073521438959452927029965739786240,17242396901588154818621276017680614183848331457636540422393228822153879855882542862902131335⟩
private def state414 : State := ⟨524287,[73,103,8191,24481,24571,253951,524287],0,16924404641036545902463793326887503187012606127415033471373599047680,8466102247558371493610914161135202644503852539969177317745572677135⟩
private def pick414 (s : State) : Option Offer :=
  if s.den=34480633552610920481533687528233471697070475107787305372094651268507500758307826876545017735 then some ⟨2096893,306689617,306689617,2219066757130799530545402242501,[(24481,54296319916666620946153961488267),(24571,2219066757130799530545402242501),(253951,83747073910914993044516376177921),(524287,40564901414425672137713545389419),(1924861,11048926973488781688397119838423),(2096893,2219066757130799530545402242501)]⟩ else none
private def state415 : State := ⟨524221,[31,73,103,24481,24571,524221],0,17466021579255685743875210295846823030541040401013467166126133739520,8737036591597269878653304942460523538470328481974310176464172037005⟩
private def state416 : State := ⟨24571,[31,73,103,8191,24481,24571],0,127113549226808946808498122390536164707268423967236423680,63586437331180401222383641515873435015955744028447843855⟩
private def pick416 (s : State) : Option Offer :=
  if s.den=63586437331180401222383641515873435015955744028447843855 then some ⟨524287,3382543,3382543,201199137406938190268903962156146,[(31,201199137406938190268903962156146),(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(8191,649117583396643152748686355676436),(24481,201199137406938190268903962156146),(24571,865561109850149346823291254738877)]⟩ else 
  if s.den=33337542469052579015679852259432735624210389169442834711206385 then some ⟨786271,9532625,9532625,71393213709956798565636350413820,[(31,121656939299207727908852532004716),(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(8191,649117583396643152748686355676436),(24481,71393213709956798565636350413820),(24571,71393213709956798565636350413820),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3406273675308953985082153602687732199042845171325472824878748352015 then some ⟨1278731,40919431,40919431,16631823004622838644231128601557,[(73,27629691685934544633782555384902),(8191,16631823004622838644231128601557),(24481,54296319916666620946153961488267),(24571,23138937754089049670880856220451),(210943,16631823004622838644231128601557),(253951,83747073910914993044516376177921)]⟩ else 
  if s.den=26212342854684440355237613115876436471983526902646987091214955540335 then some ⟨962431,11462789,11462789,59371653254882116989743876020360,[(31,121656939299207727908852532004716),(73,121656939299207727908852532004716),(103,121656939299207727908852532004716),(8191,649117583396643152748686355676436),(24481,59371653254882116989743876020360),(524287,649039583206376793321535588270083),(786271,59371653254882116989743876020360)]⟩ else 
  if s.den=25227571345976800615531691228726074630167577780441442433185100875640154385 then some ⟨962431,36626089,36626089,18581419759065100478698373033046,[(31,18581419759065100478698373033046),(8191,649117583396643152748686355676436),(24481,54296319916666620946153961488267),(524287,649039583206376793321535588270083),(786271,18581419759065100478698373033046),(962431,353565835355234628454406665868446)]⟩ else none
private def state417 : State := ⟨63487,[73,103,6143,8191,24481,63487],0,328430124259793521690457789123000163801687192773559582720,164295801833244480583023493098297048099710321970374354435⟩
private def pick417 (s : State) : Option Offer :=
  if s.den=3219459652036861759079315595867882073203005607236184019828438257155 then some ⟨210943,3584165,524286,189880971953544808045039560082624,[(103,189880971953544808045039560082624),(6143,432762391750938840960004740452178),(8191,2596485192636209709384415760037910),(24481,189880971953544808045039560082624),(63487,189880971953544808045039560082624),(131071,189880971953544808045039560082624),(149503,189880971953544808045039560082624)]⟩ else none
private def state418 : State := ⟨149503,[103,8191,24571,63487,97927,131071,149503],0,632566547863381939650486739385747319117783166618264291026059638006087680,316431066327042732460214041892034250680325721550697397155214598921777335⟩
private def pick418 (s : State) : Option Offer :=
  if s.den=165900694471406253073368239381448961186435931574650486262315996424901873635145 then some ⟨524287,9853217,9853217,69070308087386782096319325440974,[(103,69070308087386782096319325440974),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(63487,69070308087386782096319325440974),(97927,69070308087386782096319325440974),(131071,162260592151167408613834878265715),(149503,69070308087386782096319325440974),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=18793981480167687387870936557440437399455475593690271386254111458929459453894772845638187990536589585 then some ⟨5849692,467975493,467975493,1454274302867985710796076269882,[(103,16623178237135915403844494178006),(63487,1454274302867985710796076269882),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(149503,5474789795255842676610473987828),(524221,1454274302867985710796076269882),(786271,1454274302867985710796076269882),(1048573,1454274302867985710796076269882)]⟩ else none
private def state419 : State := ⟨131071,[73,103,8191,24571,63487,97927,131071],0,4231101160259136475615948331721875796753151531853758367843399761920,2116553288743655528385477494712709782949678077033219381251309999945⟩
private def pick419 (s : State) : Option Offer :=
  if s.den=2116553288743655528385477494712709782949678077033219381251309999945 then some ⟨262111,4307453,524286,157997019083406580855728249353745,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(63487,157997019083406580855728249353745),(97927,157997019083406580855728249353745),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=234079518095836533327461766786224946787357810305823277951825202396327003004745 then some ⟨524287,3973237,3973237,171287223450772487754128237219058,[(73,171287223450772487754128237219058),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(63487,171287223450772487754128237219058),(97927,171287223450772487754128237219058),(131071,171287223450772487754128237219058),(210943,171287223450772487754128237219058),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=152474759986788733257343240932079573686260127966091628924305458663014718017397548165 then some ⟨524287,8805517,8805517,77288446986346960312125820081154,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(24571,865561109850149346823291254738877),(63487,77288446986346960312125820081154),(97927,77288446986346960312125820081154),(131071,162260592151167408613834878265715),(524221,77288446986346960312125820081154),(524287,649039583206376793321535588270083)]⟩ else none
private def state420 : State := ⟨262111,[12241,24571,63487,131071,149503,210943,262111],0,357152272361275101000796001144258538559364010777589301882981262633394168135680,178659876817344933433440973630099278951612797377062648984261725191744629975665⟩
private def state421 : State := ⟨63487,[73,103,8191,12241,24571,63487],0,329637489310989560288290531587711789271099489454779269120,164899805843088523034413228582094553688900875010582421585⟩
private def pick421 (s : State) : Option Offer :=
  if s.den=164899805843088523034413228582094553688900875010582421585 then some ⟨210943,926039,524286,734920164098787337171273796096641,[(73,1414272158304192179178302317613727),(103,1414272158304192179178302317613727),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,734920164098787337171273796096641)]⟩ else 
  if s.den=16148143286796129795190984235358773359092995987161304798554295 then some ⟨240607,1314467,524286,517749577465145132534136813524826,[(73,517749577465145132534136813524826),(103,517749577465145132534136813524826),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(63487,517749577465145132534136813524826),(97927,517749577465145132534136813524826)]⟩ else 
  if s.den=21613582451659455802643576283483715246557926588512048579567535 then some ⟨240607,2673933,524286,254518244788435958166023312799362,[(73,353565835355234628454406665868446),(103,353565835355234628454406665868446),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,254518244788435958166023312799362),(131071,254518244788435958166023312799362)]⟩ else 
  if s.den=24653015672959263459213880912708882060151747516707103774222255 then some ⟨210943,2296605,524286,296335126781434738201279373189355,[(103,296335126781434738201279373189355),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,296335126781434738201279373189355),(149503,296335126781434738201279373189355)]⟩ else 
  if s.den=34784459743958622314448229676792771438797817277357287756404655 then some ⟨210943,1073273,524286,634102165843990230749072430652348,[(73,634102165843990230749072430652348),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,634102165843990230749072430652348),(210943,634102165843990230749072430652348)]⟩ else 
  if s.den=3231295417270443620862622585109665880506149698762316798791085185105 then some ⟨262111,3557669,524286,191295124375504558441706975793290,[(103,191295124375504558441706975793290),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,191295124375504558441706975793290),(131071,191295124375504558441706975793290),(149503,191295124375504558441706975793290)]⟩ else 
  if s.den=3406337789346636007386971787559285728687153852519767118121438650185 then some ⟨210943,9793933,524286,69488399996393371991287791621971,[(73,69488399996393371991287791621971),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(63487,69488399996393371991287791621971),(97927,69488399996393371991287791621971),(210943,69488399996393371991287791621971)]⟩ else 
  if s.den=3885356311806156401631517143916968381611288485482920063665753257065 then some ⟨240607,2773869,524286,245348548847071338598451914947511,[(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(63487,245348548847071338598451914947511),(97927,245348548847071338598451914947511),(240607,245348548847071338598451914947511)]⟩ else 
  if s.den=4559233923100400585377043911966905345254668708360497063519714535505 then some ⟨262111,1622635,524286,419419483643503885301838808397167,[(73,419419483643503885301838808397167),(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,419419483643503885301838808397167),(131071,419419483643503885301838808397167),(210943,419419483643503885301838808397167)]⟩ else 
  if s.den=5200379232946426682306662958840166274328563042682118472584005893745 then some ⟨262111,1405323,524286,484276379054407368929953622664353,[(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(63487,484276379054407368929953622664353),(131071,484276379054407368929953622664353),(240607,484276379054407368929953622664353)]⟩ else 
  if s.den=681619149205279188715624195970788249831608735906019392487387882201604015 then some ⟨391711,4645921,524286,146486505870822368035691785302320,[(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(63487,146486505870822368035691785302320),(131071,162260592151167408613834878265715),(149503,146486505870822368035691785302320),(210943,146486505870822368035691785302320)]⟩ else 
  if s.den=846958073116173247907922868405679633605347403692289618447930128953056655 then some ⟨391711,13152373,524286,51744634511344601231028744004108,[(103,51744634511344601231028744004108),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(63487,51744634511344601231028744004108),(131071,162260592151167408613834878265715),(149503,51744634511344601231028744004108),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=1195025362817769097833762356809557526950046469817078245816215896615751055 then some ⟨391711,3919209,524286,173648492295735421848324295760583,[(73,173648492295735421848324295760583),(12241,434353302010457266972471586144099),(24571,865561109850149346823291254738877),(63487,173648492295735421848324295760583),(131071,173648492295735421848324295760583),(210943,173648492295735421848324295760583),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=331762793778409339111260374706057174959184236847710458731857158742330775386705 then some ⟨524221,15573145,524286,43701174929140962016776265479037,[(103,43701174929140962016776265479037),(24571,865561109850149346823291254738877),(63487,43701174929140962016776265479037),(131071,162260592151167408613834878265715),(149503,43701174929140962016776265479037),(262111,43701174929140962016776265479037),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=468104579894711151081560886548228588439129652738517536746915745079252461505105 then some ⟨524221,4551721,524286,149518112784565865730072035360590,[(73,149518112784565865730072035360590),(24571,865561109850149346823291254738877),(63487,149518112784565865730072035360590),(131071,162260592151167408613834878265715),(210943,149518112784565865730072035360590),(262111,149518112784565865730072035360590),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=533932098503988119673471602422026974009915798848297829101061218795047463084145 then some ⟨524221,3901809,524286,174422872529607914412711953574237,[(24571,865561109850149346823291254738877),(63487,174422872529607914412711953574237),(131071,174422872529607914412711953574237),(240607,174422872529607914412711953574237),(262111,174422872529607914412711953574237),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=139983432867704035132852108524752451688178837250553955972094580040824091217966203855 then some ⟨524287,7248165,7248165,93894762859548165215161246310417,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(63487,93894762859548165215161246310417),(131071,162260592151167408613834878265715),(149503,93894762859548165215161246310417),(210943,93894762859548165215161246310417),(391711,868709930614328108711481982670262),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=245390250976985374331126929507198938860148985688238401631004918801190804622667648205 then some ⟨524221,15527689,524286,43829106433151573742026209751080,[(73,43829106433151573742026209751080),(24571,865561109850149346823291254738877),(63487,43829106433151573742026209751080),(131071,162260592151167408613834878265715),(210943,43829106433151573742026209751080),(391711,868709930614328108711481982670262),(524221,43829106433151573742026209751080)]⟩ else 
  if s.den=279898518297809923008342572667598194538905278874416963012719277151577609566591247565 then some ⟨524221,4309405,524286,157925452316938632346402627477236,[(24571,865561109850149346823291254738877),(63487,157925452316938632346402627477236),(149503,157925452316938632346402627477236),(210943,157925452316938632346402627477236),(391711,868709930614328108711481982670262),(524221,157925452316938632346402627477236)]⟩ else none
private def state422 : State := ⟨24571,[31,73,103,8191,12241,24571],0,5192122752504245846274737455703625713065453147914240,2597379083010514326309531535307930028019923370305455⟩
private def pick422 (s : State) : Option Offer :=
  if s.den=254353541461970636432513494658099663853907035883902291785 then some ⟨149503,1596209,524286,426363172893948678980477628470668,[(31,2679916258483468899101197932126547),(73,1211157314930736885998068993919997),(103,3226312132443405897956543575312344),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,426363172893948678980477628470668)]⟩ else 
  if s.den=340441073789271123263716607864345696702599376069306292305 then some ⟨210943,843543,524286,806793173367423980670516162025572,[(31,2679916258483468899101197932126547),(73,1401372315167474536843088260697449),(103,1427172001440909821513516374530004),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(131071,806793173367423980670516162025572)]⟩ else 
  if s.den=388315965047320923326253893123141462979062603630776438865 then some ⟨149503,733647,524286,927646039364812950815241137581884,[(31,2679916258483468899101197932126547),(103,3226312132443405897956543575312344),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,927646039364812950815241137581884),(149503,927646039364812950815241137581884)]⟩ else 
  if s.den=33338373032961953287845976258331781040995449100338957286551735 then some ⟨240607,2217709,524286,306877382849542896262200863532383,[(31,2679916258483468899101197932126547),(73,353565835355234628454406665868446),(103,855937085893705131437047177026159),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,306877382849542896262200863532383),(131071,306877382849542896262200863532383)]⟩ else 
  if s.den=38026617509188996058570064991869874045150663585751044328732855 then some ⟨210943,957897,524286,710477988595722637117298848272348,[(31,2679916258483468899101197932126547),(103,832592859640859265340944275858127),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,710477988595722637117298848272348),(149503,710477988595722637117298848272348)]⟩ else 
  if s.den=50896961854717400741295424025543274694128714520489498618474415 then some ⟨210943,2000633,524286,340174701627873241582413773472465,[(31,2679916258483468899101197932126547),(103,802042206506025691288942628812201),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(131071,340174701627873241582413773472465),(149503,340174701627873241582413773472465)]⟩ else 
  if s.den=71813661428330218554618172412728674299536420186187677217693615 then some ⟨210943,948949,524286,717177354991550575348885150691488,[(31,2679916258483468899101197932126547),(73,717177354991550575348885150691488),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(131071,717177354991550575348885150691488),(210943,717177354991550575348885150691488)]⟩ else 
  if s.den=4984186783546910902392836988549376260971942626847975131211344037705 then some ⟨253951,2793153,524286,243654656168808843241580112103969,[(31,832592859640859265340944275858127),(103,832592859640859265340944275858127),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,243654656168808843241580112103969),(131071,243654656168808843241580112103969),(149503,243654656168808843241580112103969)]⟩ else 
  if s.den=7032496422692093312398093769861280888130703019572800666897082636105 then some ⟨210943,7790665,524286,87356436689535094491516348715230,[(31,2679916258483468899101197932126547),(73,87356436689535094491516348715230),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,87356436689535094491516348715230),(131071,162260592151167408613834878265715),(210943,87356436689535094491516348715230)]⟩ else 
  if s.den=8021445920341876694728756809588434840930792021685255495845353303145 then some ⟨240607,6782077,524286,100347538643674633438509945384510,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,100347538643674633438509945384510),(131071,162260592151167408613834878265715),(240607,100347538643674633438509945384510)]⟩ else 
  if s.den=8021448777240854395582945219580006840706216428769082543835894632265 then some ⟨210943,2232605,524286,304829888780987647580628554922854,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,304829888780987647580628554922854),(149503,304829888780987647580628554922854),(210943,304829888780987647580628554922854)]⟩ else 
  if s.den=10736357824519652664571080630220174993803593427095616307076848523345 then some ⟨253951,1152067,524286,590733641222148474808105097067737,[(31,590733641222148474808105097067737),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(131071,590733641222148474808105097067737),(149503,590733641222148474808105097067737),(210943,590733641222148474808105097067737)]⟩ else 
  if s.den=1051379312681736026483452212875571076618204493535192418103114545345605815 then some ⟨253951,3422565,524286,198846401410017611623665062566683,[(31,198846401410017611623665062566683),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(97927,198846401410017611623665062566683),(131071,198846401410017611623665062566683),(149503,198846401410017611623665062566683),(210943,198846401410017611623665062566683)]⟩ else 
  if s.den=1265739217868521570573563346079102650850085802030670132546252029719222455 then some ⟨262111,1648377,524286,412869588596466055354296507936921,[(103,412869588596466055354296507936921),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(97927,412869588596466055354296507936921),(131071,412869588596466055354296507936921),(149503,412869588596466055354296507936921),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=2726508805894590313820490497125043659851416354404358856798472759351986095 then some ⟨262111,1318171,524286,516294724919511146070387844113956,[(8191,649117583396643152748686355676436),(12241,1737419861228656217422963965340524),(24571,865561109850149346823291254738877),(131071,516294724919511146070387844113956),(149503,516294724919511146070387844113956),(210943,516294724919511146070387844113956),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=266998827834839545661499172911964150478269649337755649769704041905061942325065 then some ⟨262111,12632185,524286,53875456529640511671318082727853,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(97927,53875456529640511671318082727853),(131071,162260592151167408613834878265715),(149503,53875456529640511671318082727853),(210943,53875456529640511671318082727853),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=331764172134736057384607262204139674916966839656060979111830665761735116902505 then some ⟨507901,3994545,524286,170373530362501092596716075263525,[(103,170373530362501092596716075263525),(24571,865561109850149346823291254738877),(97927,170373530362501092596716075263525),(131071,170373530362501092596716075263525),(149503,170373530362501092596716075263525),(253951,170373530362501092596716075263525),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=714647949621836961745802584691942318727314592069280904314304493426508427346545 then some ⟨391711,1532209,524286,444172259686424584979431144748228,[(12241,444172259686424584979431144748228),(24571,865561109850149346823291254738877),(131071,444172259686424584979431144748228),(149503,444172259686424584979431144748228),(210943,444172259686424584979431144748228),(253951,1339958129241734449550598966063274),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=279935462994319378122410076252265417610995126174050092309860527424591042584342488495 then some ⟨507901,3437961,524286,197955920338211203363490515123219,[(24571,865561109850149346823291254738877),(131071,197955920338211203363490515123219),(149503,197955920338211203363490515123219),(210943,197955920338211203363490515123219),(253951,197955920338211203363490515123219),(262111,1298242596318104854692207880018955),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=142179501590277806467750200138601857870042035578926215934270471739477215119630134249098995 then some ⟨507901,3794705,524286,179345886924511108749362391770517,[(24571,865561109850149346823291254738877),(131071,179345886924511108749362391770517),(149503,179345886924511108749362391770517),(210943,179345886924511108749362391770517),(262111,1298242596318104854692207880018955),(391711,868709930614328108711481982670262),(507901,179345886924511108749362391770517)]⟩ else none
private def state423 : State := ⟨12241,[31,73,103,6143,8191,12241],0,211302407313374810608608882293001209224542289920,105709132025986501416691690826906923935530640605⟩
private def pick423 (s : State) : Option Offer :=
  if s.den=1731621291717684879706826587435562320987927423750505 then some ⟨240607,1068085,524286,637182184790421105929536708093023,[(31,2679916258483468899101197932126547),(73,637182184790421105929536708093023),(103,832592859640859265340944275858127),(6143,637182184790421105929536708093023),(12241,1737419861228656217422963965340524),(16381,637182184790421105929536708093023)]⟩ else 
  if s.den=2587865261128175541182029283133508404865725612651005 then some ⟨131071,1276005,524286,533355851929950844179097428978364,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(6143,533355851929950844179097428978364),(8191,2596485192636209709384415760037910),(24481,533355851929950844179097428978364)]⟩ else 
  if s.den=10351778171908780124232367207606514340234709042525835 then some ⟨97927,396089,131070,1718211649002817364094305105326168,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(103,3226312132443405897956543575312344),(6143,1718211649002817364094305105326168),(8191,2596485192636209709384415760037910),(97927,1718211649002817364094305105326168)]⟩ else 
  if s.den=258882577975669042570809695301378873674658113632971749015 then some ⟨253951,1375071,524286,494930613649678399825717519214308,[(31,832592859640859265340944275858127),(103,832592859640859265340944275858127),(6143,494930613649678399825717519214308),(12241,1737419861228656217422963965340524),(16381,494930613649678399825717519214308),(149503,494930613649678399825717519214308)]⟩ else 
  if s.den=339194087641331096358269760169592080134155521775779876355 then some ⟨149503,1693021,524286,401982452575530325333678208872505,[(31,2679916258483468899101197932126547),(73,1206304617652908836491084237889713),(103,3226312132443405897956543575312344),(6143,462113043276463350225664555527366),(8191,2596485192636209709384415760037910),(24481,401982452575530325333678208872505),(131071,401982452575530325333678208872505)]⟩ else 
  if s.den=365273390138803601579997120833419822676156374548202776215 then some ⟨210943,2537701,524286,268181607621180323027318511859174,[(31,2679916258483468899101197932126547),(73,268181607621180323027318511859174),(6143,529013465753638351378844404034032),(12241,1737419861228656217422963965340524),(16381,268181607621180323027318511859174),(210943,268181607621180323027318511859174)]⟩ else 
  if s.den=416640204136317005851620424723108343365942253646337756535 then some ⟨240607,2170197,524286,313595832010585641269778372591768,[(31,2679916258483468899101197932126547),(6143,506306353558935692257614473667735),(12241,1737419861228656217422963965340524),(16381,313595832010585641269778372591768),(240607,313595832010585641269778372591768)]⟩ else 
  if s.den=50710533684641922898850403954634524756296652972044418854701565 then some ⟨149503,6026953,524286,112920199285090978298113360907832,[(31,2679916258483468899101197932126547),(103,3226312132443405897956543575312344),(6143,606644169921683023743446979509703),(8191,2596485192636209709384415760037910),(24481,112920199285090978298113360907832),(131071,162260592151167408613834878265715),(149503,112920199285090978298113360907832)]⟩ else 
  if s.den=54609467645921554847014309555958763749553406464079959652471145 then some ⟨253951,3453665,524286,197055804150627500619414220795456,[(31,395623547027905480016313195782670),(6143,564576367488914762582796549565891),(12241,1737419861228656217422963965340524),(16381,197055804150627500619414220795456),(149503,197055804150627500619414220795456),(210943,197055804150627500619414220795456)]⟩ else 
  if s.den=65743489559499129029899692931480466348553102615206808634108265 then some ⟨253951,9930757,524286,68531002605529158243097602213360,[(103,68531002605529158243097602213360),(6143,432762391750938840960004740452178),(12241,1737419861228656217422963965340524),(16381,68531002605529158243097602213360),(149503,68531002605529158243097602213360),(253951,1339958129241734449550598966063274)]⟩ else none
private def state424 : State := ⟨16381,[31,73,6121,6143,13183,16381],0,3727916581166149146152001443963445642269637350522880,1864877337530776878455607785488360271022289619091815⟩
private def pick424 (s : State) : Option Offer :=
  if s.den=36543218251383242696658925888640013162540046625833492887669095 then some ⟨253951,1676047,524286,406053490052413164384262025386840,[(31,679025664079652892677685906853372),(6121,1114293792684186176958016899111152),(6143,460077524538021930700372647270199),(13183,406053490052413164384262025386840),(16381,406053490052413164384262025386840),(131071,406053490052413164384262025386840),(149503,406053490052413164384262025386840)]⟩ else 
  if s.den=9280186818157025866059230888346019982640207380677041352316454344345 then some ⟨253951,4104569,524286,165806625212507556073914024801030,[(6121,868636751444029538404960924462641),(6143,432762391750938840960004740452178),(13183,165806625212507556073914024801030),(16381,165806625212507556073914024801030),(131071,165806625212507556073914024801030),(149503,165806625212507556073914024801030),(253951,1339958129241734449550598966063274)]⟩ else none
private def state425 : State := ⟨8191,[31,73,103,6121,6143,8191],0,17260448236674955939275353887681850124533760,8635661467689445422489313849106030874563405⟩
private def pick425 (s : State) : Option Offer :=
  if s.den=366639545442689422268244101092694168746864437114750825215 then some ⟨131071,742057,524286,917132691749928815342688250179618,[(31,2679916258483468899101197932126547),(73,4552211568018333714109170545300641),(6121,917132691749928815342688250179618),(8191,2596485192636209709384415760037910),(13183,917132691749928815342688250179618),(24571,917132691749928815342688250179618),(131071,917132691749928815342688250179618)]⟩ else 
  if s.den=503448112564841269875675460209904485453178569669768201215 then some ⟨262111,3042893,524286,223657136101031790117742955425491,[(103,223657136101031790117742955425491),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(9343,223657136101031790117742955425491),(24571,865561109850149346823291254738877),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=519624999438801619558037458214688166562124536129854235615 then some ⟨408703,1512631,524286,449921186225772793845127605386599,[(31,449921186225772793845127605386599),(103,449921186225772793845127605386599),(6121,868636751444029538404960924462641),(9343,449921186225772793845127605386599),(24571,865561109850149346823291254738877),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=131959288232483110088383170551078274586618088074712612988664865 then some ⟨507901,11151421,524286,61029418030390649490029047855295,[(103,61029418030390649490029047855295),(6121,868636751444029538404960924462641),(9343,61029418030390649490029047855295),(24571,865561109850149346823291254738877),(253951,83747073910914993044516376177921),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=197198206912024653423894773429932373898492823585815812270128115 then some ⟨379501,3023721,524286,225075241347292599722907376329872,[(103,225075241347292599722907376329872),(9343,225075241347292599722907376329872),(24571,865561109850149346823291254738877),(262111,1298242596318104854692207880018955),(379501,896659728381919534817851402982262)]⟩ else 
  if s.den=212372296145636538318228583284717697738439984289879815658557345 then some ⟨408703,2993293,524286,227363219652027692219488441279734,[(6121,868636751444029538404960924462641),(9343,227363219652027692219488441279734),(24571,865561109850149346823291254738877),(262111,1298242596318104854692207880018955),(408703,227363219652027692219488441279734)]⟩ else 
  if s.den=3479958131351708051125884612327483481963284983153633065800414671615 then some ⟨149503,2761289,524286,246466318390388303044972552624350,[(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(13183,246466318390388303044972552624350),(24571,865561109850149346823291254738877),(63487,246466318390388303044972552624350),(131071,246466318390388303044972552624350),(149503,246466318390388303044972552624350)]⟩ else 
  if s.den=67022254452566404096999900706063206740817913551234610849555873598365 then some ⟨524221,4197085,524286,162151763388608266672404589104947,[(103,162151763388608266672404589104947),(6121,868636751444029538404960924462641),(9343,162151763388608266672404589104947),(24571,865561109850149346823291254738877),(262111,162151763388608266672404589104947),(507901,162151763388608266672404589104947)]⟩ else none
private def state426 : State := ⟨131071,[6143,9343,12241,13183,63487,131071],0,26442109404790461321429037415477228061068299821502582814146560,13227190252419951112259694569503855683564498872931006585588515⟩
private def state427 : State := ⟨13183,[31,6143,9343,12241,13183],0,3177565601178530401932260371922152184318666955816960,1589557277951316492505270615514432657638376799548195⟩
private def state428 : State := ⟨24571,[31,103,9343,24481,24571],0,144988892086828954953443170851705312869228046087629045760,72529371747676533832344080415432243114891285124867318415⟩
private def state429 : State := ⟨6143,[31,73,103,6121,6143],0,2106988310140985832431073472617413345280,1054286591098699233608755200721039051955⟩
private def state430 : State := ⟨12241,[31,8191,9343,9887,12241],0,3177565601178530401932260371922152184318666955816960,1589581773997931848382275707495065843429818632285635⟩
private def pick430 (s : State) : Option Offer :=
  if s.den=208348072699682925299313259257085775164189757952310465085 then some ⟨131071,842449,524286,807840870891741727898957936757640,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(9343,807840870891741727898957936757640),(9887,807840870891741727898957936757640),(12241,1737419861228656217422963965340524),(131071,807840870891741727898957936757640)]⟩ else 
  if s.den=13227394091484769878477500890454604607848915163118334496851395 then some ⟨131071,8635465,524286,78810432772511604983257903872408,[(8191,2596485192636209709384415760037910),(9343,78810432772511604983257903872408),(9887,78810432772511604983257903872408),(12241,1737419861228656217422963965340524),(63487,78810432772511604983257903872408),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=20402901715261849825785849539268638704503610426995906914378795 then some ⟨131071,2304377,524286,295335673738228131476207762385902,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(9343,295335673738228131476207762385902),(9887,295335673738228131476207762385902),(97927,295335673738228131476207762385902),(131071,295335673738228131476207762385902)]⟩ else none
private def state431 : State := ⟨24481,[103,8191,9343,11903,24481],0,93653902620956746419544603929605515459074863564335349760,46849388633986429464314148827501504236421882918977248515⟩
private def state432 : State := ⟨3145721,[31,9343,12241,13183,16381,131071,3145721],0,15003768932795333029258627993179975396728714268864323966182806614515384320,7505314690679893092480603872091846395219960517020379042482469516414745055⟩
private def state433 : State := ⟨100278271,[31,9343,13183,16381,4194271,16777183,100278271],1,33656002233083706793606588619936339634515694735395682745221280768909076845770864706191360,16835695858842907671494401506476397049346545755768101922385710576566357614842816953085865⟩
private def state434 : State := ⟨16777183,[31,9343,12241,13183,16381,4194271,16777183],1,335626068956231184294904768801125129425003401887456564321543960878275573453946880,167889770046423194427578448241059092944936652884333256228417725476802024387145815⟩
private def state435 : State := ⟨52310143,[9343,12241,524287,33548287,33554167,52310143],1,1177983945266322667190510695486701009676261238014581991916158286547175111660767713708791792926720,589261288678626926363807464428901487618016530397055210796984571715925066713404689242399998428335⟩
private def state436 : State := ⟨100278271,[31,9343,13183,524287,33548287,33554167,100278271],1,2258189051726743800596219106965650414401282404588352747636678688046271994180494638365139124879360,1129610813641334966907028518538445662587131641326915126771153060417909177873588966493939267816495⟩
private def state437 : State := ⟨33548287,[31,9343,12241,13183,524287,4194271,33548287],1,671130508054957444902943313747620611777714813612352132953282350852510283108188160,335718707358762710647741190914213407225540189183308656977485160064294831636572535⟩
private def pick437 (s : State) : Option Offer :=
  if s.den=2929365728937765061934724706063229219783909577988228127242477524528497146090492279336742365703215 then some ⟨260046847,2353909607,2147483646,422551007077578888311615624399,[(9343,2222967737324038713518532064384),(12241,424172605588365978538876031354),(13183,289121014595475469728498038652),(524287,422551007077578888311615624399),(33548287,289121014595475469728498038652),(33554167,633830307042730286126058675436),(260046847,289121014595475469728498038652)]⟩ else none
private def state438 : State := ⟨4194271,[31,9343,12241,13183,16381,524287,4194271],1,20004910773836132708260502406191952679603645158058501612758372375142072320,10007029788399112915891687432929538465720774034850383179847160603588935305⟩
private def pick438 (s : State) : Option Offer :=
  if s.den=335777548693918497431686634036319032911718627334633577230582661368643934576165935 then some ⟨52310143,1579583989,1579583989,1627095556942719615541158831315,[(31,2617085130276399994971479926596),(9343,2222967737324038713518532064384),(12241,6786761816312516429798292440262),(13183,430850615466625198191186030605),(16381,430850615466625198191186030605),(524287,430850615466625198191186030605),(33554167,1753332774570390663493979451877)]⟩ else 
  if s.den=335085425988771462539456994188146861734719027447181276393499528547532072557315361462896508113541075196015 then some ⟨306151423,5418509481,2147483646,225986289007316489685035103564,[(13183,125599989485720515421342162060),(16381,125599989485720515421342162060),(32505793,210195408612345951564330623188),(33554167,633830307042730286126058675436),(100278271,141390869880691053542046642436),(306151423,125599989485720515421342162060)]⟩ else none
private def state439 : State := ⟨524287,[31,9343,12241,13183,16381,131071,524287],1,4769578790749892402843807556160390332244462247097589668185175490560,2385880594839749962720979982678643908731880709389160399947252002455⟩
private def pick439 (s : State) : Option Offer :=
  if s.den=2385880594839749962720979982678643908731880709389160399947252002455 then some ⟨16777183,125443295,125443295,12712857867226774443445382480451,[(31,15352852659887146838999837717110),(9343,5425277882264467996689254813209),(12241,9297970786765551429001253849891),(13183,6505093542298899962140699358679),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,9421599120960476205583170624500)]⟩ else 
  if s.den=40028355355775340798813059108736439048630060595591762246268237192303984265 then some ⟨16777183,308565269,308565269,13791967926959334219788169846309,[(31,14123608871388652621832937772199),(9343,2222967737324038713518532064384),(12241,9785559719204235613717273727205),(13183,6299339920400253160978472419887),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(16777183,3380408316876509177339177084637)]⟩ else none
private def state440 : State := ⟨131071,[31,9343,12241,13183,16381,131071],1,9097249585628304296195616829224377312172817701525859199877120,4550714770421067016197197303535361183344009501263926818607465⟩
private def state441 : State := ⟨783421,[9343,13183,16381,253951,524287,783421],1,2835857330762394816361763164394685341436262094808229460911189933792528108093440,1418577266555763896387505239342722556516633455769943974932537366414466081372005⟩
private def state442 : State := ⟨524287,[9343,13183,16381,253951,391711,524287],1,3619833666609304839999084994287478959534276666736738897951793457156587520,1810747052422342388559287074692563202309656564950319145047857239484856905⟩
private def state443 : State := ⟨391711,[9343,13183,16381,253951,391711],1,6904284795015916519163293827605207366055062612031438632873141207040,3453732502278985343064556387422467469743969552840942356090952549815⟩
private def state444 : State := ⟨253951,[9343,12241,13183,16381,253951],1,17625921072154839573879007606622231042334834296706352199761920,8817042417187634105410765557828264893617921255315634118242665⟩
private def state445 : State := ⟨16381,[31,9343,12241,13183,16381],1,69406506238008913392605719217104929444677869426924584960,34719463271212297275501043736107614829703057894301003415⟩
private def pick445 (s : State) : Option Offer :=
  if s.den=18202963240074081701680615717272653056220527114229390177440105 then some ⟨758941,9058589,9058589,865385010543693560681496401286239,[(31,90211054888969837532330591897747),(9343,360253831313432031324467839843061),(12241,434353302010457266972471586144099),(13183,75129220879971144173419195292285),(16381,75129220879971144173419195292285),(524287,649039583206376793321535588270083)]⟩ else none
private def state446 : State := ⟨262111,[9343,13183,24481,63487,131071,262111],1,226239604163081552499942812142967434970892291671046181121987091072286720,113171849169803181619001724068496562387149918921935576092880987828591005⟩
private def state447 : State := ⟨131071,[8191,9343,13183,24481,63487,131071],1,863140963264106765428300925340951329854765488306701643274581442560,431770697032185530630159451791403498468778185280036229280270525955⟩
private def pick447 (s : State) : Option Offer :=
  if s.den=237338796258044707466292120110024932895784683268224627275096799858333693060995 then some ⟨1048573,10495275,10495275,125061590446652324026066662554865,[(9343,91071554039437455214833874366075),(13183,64844869128429405320656125243363),(24481,72395112474802613308237600908820),(63487,64844869128429405320656125243363),(131071,162260592151167408613834878265715),(524287,91284662189271066144307437766696),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=248867053608686713042052327260129173961331632688612102095730076717852535534046710135 then some ⟨1048573,27995857,27995857,122786234530390822201518166897942,[(9343,66907116894857296215731057499666),(13183,24309480286382264594605880965300),(24481,64601627027689436036082211454064),(63487,27916018793953884536330902397143),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,52283328292615117172539187629539)]⟩ else none
private def state448 : State := ⟨131071,[31,8191,9343,13183,24481,131071],1,13595340273187165534089921329085044888085393906040537475973120,6800930852492408376993076563570549852233972077433745952403965⟩
private def pick448 (s : State) : Option Offer :=
  if s.den=1727103190921299599745768786395304705524669443036377218358939315715 then some ⟨316391,11684785,524286,865385010543693560681496401286239,[(8191,649117583396643152748686355676436),(9343,362897577408570471980100294302328),(13183,58243667627763534110961324052051),(24481,72395112474802613308237600908820),(131071,162260592151167408613834878265715),(253951,1339958129241734449550598966063274)]⟩ else 
  if s.den=1782598786677637652102032291154040392318898655188236585330555670115 then some ⟨316391,3869269,524286,865385010543693560681496401286239,[(31,175889743990887407137304026901086),(9343,379387337328763424701006111353410),(13183,175889743990887407137304026901086),(24481,175889743990887407137304026901086),(131071,175889743990887407137304026901086),(262111,1298242596318104854692207880018955)]⟩ else none
private def state449 : State := ⟨24481,[31,8191,9343,13183,24481],1,103724214730737041733474131233864173035319472549747752960,51887380522712181771658693101987089838591084812305894915⟩
private def pick449 (s : State) : Option Offer :=
  if s.den=1727092670651123858805490219051960891438230489016749353714133509635 then some ⟨524287,2904543,2904543,865385010543693560681496401286239,[(8191,649117583396643152748686355676436),(9343,379387337328763424701006111353410),(13183,234310435012281424970038045525075),(24481,234310435012281424970038045525075),(63487,234310435012281424970038045525075),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3453797899425294377772071643390679186622339284690800169993972297315 then some ⟨316391,1434995,524286,865385010543693560681496401286239,[(9343,474262791049360399810974403996904),(13183,474262791049360399810974403996904),(24481,474262791049360399810974403996904),(253951,1339958129241734449550598966063274),(262111,1298242596318104854692207880018955)]⟩ else none
private def state450 : State := ⟨24481,[31,103,9343,16381,24481],1,128884260142516248306869934608097912823468112811739054080,64474488382200428552039827937772170116510700167669184905⟩
private def pick450 (s : State) : Option Offer :=
  if s.den=8450735666743392370744412287631736109341173981676567734683255 then some ⟨131071,966945,524286,946323289154549061216215051679927,[(31,2679916258483468899101197932126547),(103,3226312132443405897956543575312344),(9343,703829828833984277209923227136535),(16381,784768107444839777744641877530223),(24481,703829828833984277209923227136535),(131071,703829828833984277209923227136535)]⟩ else none
private def state451 : State := ⟨16381,[31,103,9343,12241,16381],1,5264449805674219765822642537705167585306270435901440,2633654196405393102897750416150164213737621019062505⟩
private def state452 : State := ⟨12241,[31,103,8191,9343,12241],1,321355744455757524467259341820606005695658065920,160774934155753195952490715838481424439144192605⟩
private def pick452 (s : State) : Option Offer :=
  if s.den=2119495956975294382241685106898700618381237891111715 then some ⟨97927,451357,131070,2201779179122193577398939778924707,[(31,2679916258483468899101197932126547),(8191,2596485192636209709384415760037910),(9343,1507819162751163551084284091890758),(12241,2431379877599686243737619652374473),(13183,1507819162751163551084284091890758)]⟩ else none
private def state453 : State := ⟨9343,[31,103,6121,8191,9343],1,26250265026609828824314600704182813731061760,13134133988706249158768949909197077398835405⟩
private def state454 : State := ⟨11903,[73,103,6121,8191,11903],0,33442118458557727132345998157383584616284160,16732912005519692147792658757269914618253005⟩
private def state455 : State := ⟨13183,[31,73,8191,12241,13183],1,453419749026616781097639893253731761460996997120,226853896711473229395449545852370825043480455005⟩
private def pick455 (s : State) : Option Offer :=
  if s.den=3716093682030642970726859010607686485037253333436905 then some ⟨28031,547597,131070,3267950355272814239332068350138564,[(31,10719918310208186480905226583239399),(73,4552211568018333714109170545300641),(12241,6949785897942088178080889803152753),(13183,1242820420568185959614003025698710),(16381,1242820420568185959614003025698710)]⟩ else none
private def state456 : State := ⟨8191,[31,73,103,6121,8191],1,2809317746854647776574764630156551127040,1405772662817751167587386268778452038835⟩
private def state457 : State := ⟨3061,[31,73,103,3061],1,56016709452849190814098611240960,28038565341703696640745540140485⟩
private def state458 : State := ⟨13183,[1531,6143,7933,8191,9343,13183],0,3571062423098838832672832439227089647820007465287680,1786529350468549000300579057526773983694934395679795⟩
private def pick458 (s : State) : Option Offer :=
  if s.den=365140661810396462587770036619068361148445776666800052683611400985 then some ⟨131071,956653,524286,711401870732519447413794986127192,[(1531,3472871487104277920285912938282848),(8191,2596485192636209709384415760037910),(9343,711401870732519447413794986127192),(13183,711401870732519447413794986127192),(24571,865561109850149346823291254738877),(63463,711401870732519447413794986127192),(131071,711401870732519447413794986127192)]⟩ else none
private def state459 : State := ⟨8191,[73,103,1531,6143,7933,8191],0,28987944270826072263034171174131406555054080,14504726847343493384273241031797386752277555⟩
private def state460 : State := ⟨3967,[73,103,1531,3967],1,72591215907545914157525568061440,36337467726409201102201096941295⟩
private def pick460 (s : State) : Option Offer :=
  if s.den=297640198147017766228129185046147345 then some ⟨9343,55823,55823,18726642338618730499308662632072614,[(73,12191475446355031562738462907108834),(103,51628336659222950002029222793471130),(1531,18320975181352795190770227670787290),(3967,14297578442056237960645991908897825),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=2780852371287586989869410975886154644335 then some ⟨9343,137261,131070,19537299000648238444106588900078595,[(103,51628336659222950002029222793471130),(1531,17510318519323287245972301402781309),(3967,12676265117997222071050139372885862),(8191,41548518549565135954013993581412481),(9343,4958179918854422792539390029677304)]⟩ else none
private def state461 : State := ⟨383,[31,73,103,383],1,11941355897365923826237440,5982976098602036543844835⟩
private def pick461 (s : State) : Option Offer :=
  if s.den=23734466183154278969432460445 then some ⟨6143,20781,8190,32749373651021458395974650635846996,[(73,72850003622551587125535133254499725),(103,51628336659222950002029222793471130),(383,32749373651021458395974650635846996),(3967,85799890802052058361919971616683866)]⟩ else 
  if s.den=75029039109407049717199189575535 then some ⟨8191,38785,38785,29078700228430400941126047855102210,[(31,28102003337514560151694420542103003),(73,72850003622551587125535133254499725),(103,51628336659222950002029222793471130),(1531,18523808759985762845039445151429952),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=446557501726779757691713088210973515 then some ⟨8191,70817,70817,9610188709517162925946442448332130,[(73,72850003622551587125535133254499725),(103,51628336659222950002029222793471130),(2297,74087168935540706175348270723224083),(3967,9610188709517162925946442448332130),(8191,41548518549565135954013993581412481)]⟩ else none
private def state462 : State := ⟨2971,[73,2467,2971],0,104876404242932685222573826501509120,52488513438039468552759809078180915⟩
private def state463 : State := ⟨617,[31,73,617],1,19218119647323283657850880,9638371417330173753400165⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state1,state2] ⟨checked1,checked2,True.intro⟩ pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state4] ⟨checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro (fun _ => none) state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state6,state7,state8] ⟨checked6,checked7,checked8,True.intro⟩ pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state3,state5,state9] ⟨checked3,checked5,checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ (fun _ => none) state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state13,state14] ⟨checked13,checked14,True.intro⟩ (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state17] ⟨checked17,True.intro⟩ (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro (fun _ => none) state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro (fun _ => none) state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state20,state21,state22,state23] ⟨checked20,checked21,checked22,checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro (fun _ => none) state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state19,state24,state25] ⟨checked19,checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state26] ⟨checked26,True.intro⟩ pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state28] ⟨checked28,True.intro⟩ (fun _ => none) state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29,True.intro⟩ (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state31] ⟨checked31,True.intro⟩ (fun _ => none) state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state30,state32,state33,state34] ⟨checked30,checked32,checked33,checked34,True.intro⟩ pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro (fun _ => none) state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state39] ⟨checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro (fun _ => none) state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro (fun _ => none) state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro (fun _ => none) state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state43,state44,state45] ⟨checked43,checked44,checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state42,state46] ⟨checked42,checked46,True.intro⟩ (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro (fun _ => none) state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state49] ⟨checked49,True.intro⟩ (fun _ => none) state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state40,state41,state47,state48,state50,state52] ⟨checked40,checked41,checked47,checked48,checked50,checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro (fun _ => none) state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro (fun _ => none) state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state55,state56,state57,state58] ⟨checked55,checked56,checked57,checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state54,state59] ⟨checked54,checked59,True.intro⟩ (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro (fun _ => none) state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state61] ⟨checked61,True.intro⟩ (fun _ => none) state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [state64] ⟨checked64,True.intro⟩ (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state65] ⟨checked65,True.intro⟩ (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state62,state63,state66] ⟨checked62,checked63,checked66,True.intro⟩ (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro (fun _ => none) state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state68] ⟨checked68,True.intro⟩ (fun _ => none) state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state67,state69] ⟨checked67,checked69,True.intro⟩ (fun _ => none) state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state71,state72,state73] ⟨checked71,checked72,checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state75] ⟨checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [state60,state70,state74,state76] ⟨checked60,checked70,checked74,checked76,True.intro⟩ (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro (fun _ => none) state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state79] ⟨checked79,True.intro⟩ (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state81] ⟨checked81,True.intro⟩ (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state80,state82] ⟨checked80,checked82,True.intro⟩ (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state85] ⟨checked85,True.intro⟩ (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state86] ⟨checked86,True.intro⟩ (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state84,state87] ⟨checked84,checked87,True.intro⟩ pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state89,state90,state91] ⟨checked89,checked90,checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state78,state83,state88,state92] ⟨checked78,checked83,checked88,checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro (fun _ => none) state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro (fun _ => none) state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [] True.intro (fun _ => none) state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [state95,state96] ⟨checked95,checked96,True.intro⟩ pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [state94,state97] ⟨checked94,checked97,True.intro⟩ pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro (fun _ => none) state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro (fun _ => none) state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro (fun _ => none) state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro (fun _ => none) state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state99,state100,state101,state102,state103] ⟨checked99,checked100,checked101,checked102,checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state98,state104] ⟨checked98,checked104,True.intro⟩ (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state106] ⟨checked106,True.intro⟩ pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state107] ⟨checked107,True.intro⟩ pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro (fun _ => none) state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro (fun _ => none) state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [state111] ⟨checked111,True.intro⟩ (fun _ => none) state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro (fun _ => none) state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state110,state112,state113] ⟨checked110,checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro (fun _ => none) state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state115,state116] ⟨checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [state117] ⟨checked117,True.intro⟩ pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state114,state118] ⟨checked114,checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state38,state53,state77,state93,state105,state108,state109,state119,state120] ⟨checked38,checked53,checked77,checked93,checked105,checked108,checked109,checked119,checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro (fun _ => none) state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state35,state36,state121,state122,state123,state124] ⟨checked35,checked36,checked121,checked122,checked123,checked124,True.intro⟩ pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro (fun _ => none) state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro (fun _ => none) state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [] True.intro (fun _ => none) state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [state127,state128] ⟨checked127,checked128,True.intro⟩ (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state126,state129] ⟨checked126,checked129,True.intro⟩ (fun _ => none) state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ (fun _ => none) state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [] True.intro pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [state132] ⟨checked132,True.intro⟩ pick133 state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [state16,state18,state27,state125,state131,state133] ⟨checked16,checked18,checked27,checked125,checked131,checked133,True.intro⟩ pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro (fun _ => none) state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state135] ⟨checked135,True.intro⟩ (fun _ => none) state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro (fun _ => none) state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state137] ⟨checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state139,state140] ⟨checked139,checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro (fun _ => none) state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state141,state142,state143] ⟨checked141,checked142,checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [state145] ⟨checked145,True.intro⟩ pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro (fun _ => none) state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state147] ⟨checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [state15,state134,state136,state138,state144,state146,state148] ⟨checked15,checked134,checked136,checked138,checked144,checked146,checked148,True.intro⟩ pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro (fun _ => none) state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state152] ⟨checked152,True.intro⟩ (fun _ => none) state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro (fun _ => none) state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state155] ⟨checked155,True.intro⟩ (fun _ => none) state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state153,state154,state156] ⟨checked153,checked154,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state150,state151,state157,state158] ⟨checked150,checked151,checked157,checked158,True.intro⟩ (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro (fun _ => none) state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro (fun _ => none) state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state162] ⟨checked162,True.intro⟩ (fun _ => none) state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro (fun _ => none) state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state164] ⟨checked164,True.intro⟩ (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro (fun _ => none) state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state166] ⟨checked166,True.intro⟩ (fun _ => none) state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [state168] ⟨checked168,True.intro⟩ (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state171] ⟨checked171,True.intro⟩ (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state172] ⟨checked172,True.intro⟩ (fun _ => none) state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro (fun _ => none) state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro (fun _ => none) state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state176,state177] ⟨checked176,checked177,True.intro⟩ (fun _ => none) state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state178] ⟨checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [] True.intro (fun _ => none) state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state180,state181] ⟨checked180,checked181,True.intro⟩ (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [state182] ⟨checked182,True.intro⟩ pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro (fun _ => none) state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state184] ⟨checked184,True.intro⟩ (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro (fun _ => none) state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro (fun _ => none) state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [state186,state187] ⟨checked186,checked187,True.intro⟩ (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ (fun _ => none) state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro (fun _ => none) state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro (fun _ => none) state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state190,state191] ⟨checked190,checked191,True.intro⟩ (fun _ => none) state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro (fun _ => none) state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state193,state194] ⟨checked193,checked194,True.intro⟩ (fun _ => none) state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [] True.intro pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state192,state195,state196] ⟨checked192,checked195,checked196,True.intro⟩ pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [] True.intro pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [] True.intro (fun _ => none) state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state198,state199] ⟨checked198,checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [state200] ⟨checked200,True.intro⟩ (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [] True.intro (fun _ => none) state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state189,state197,state201,state202,state203] ⟨checked189,checked197,checked201,checked202,checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro (fun _ => none) state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state204,state205] ⟨checked204,checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [] True.intro (fun _ => none) state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro (fun _ => none) state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state207,state208,state209,state210] ⟨checked207,checked208,checked209,checked210,True.intro⟩ (fun _ => none) state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [state211] ⟨checked211,True.intro⟩ (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state212] ⟨checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [state183,state185,state206,state213] ⟨checked183,checked185,checked206,checked213,True.intro⟩ pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [] True.intro pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state169,state170,state173,state174,state175,state214,state216] ⟨checked169,checked170,checked173,checked174,checked175,checked214,checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [] True.intro pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro (fun _ => none) state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro (fun _ => none) state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state219,state220,state221] ⟨checked219,checked220,checked221,True.intro⟩ (fun _ => none) state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro (fun _ => none) state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state223] ⟨checked223,True.intro⟩ (fun _ => none) state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [] True.intro (fun _ => none) state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro (fun _ => none) state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state226,state227] ⟨checked226,checked227,True.intro⟩ (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state224,state225,state228,state229] ⟨checked224,checked225,checked228,checked229,True.intro⟩ (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [state218,state222,state230] ⟨checked218,checked222,checked230,True.intro⟩ pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state231,state232] ⟨checked231,checked232,True.intro⟩ (fun _ => none) state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [state234] ⟨checked234,True.intro⟩ (fun _ => none) state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state235] ⟨checked235,True.intro⟩ (fun _ => none) state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro (fun _ => none) state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro (fun _ => none) state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state237,state238] ⟨checked237,checked238,True.intro⟩ pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [state239] ⟨checked239,True.intro⟩ (fun _ => none) state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro (fun _ => none) state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [state165,state167,state217,state233,state236,state240,state241] ⟨checked165,checked167,checked217,checked233,checked236,checked240,checked241,True.intro⟩ pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro (fun _ => none) state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state243] ⟨checked243,True.intro⟩ (fun _ => none) state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [] True.intro pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [] True.intro (fun _ => none) state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state247] ⟨checked247,True.intro⟩ (fun _ => none) state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro (fun _ => none) state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state250] ⟨checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [state246,state249,state251] ⟨checked246,checked249,checked251,True.intro⟩ (fun _ => none) state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [state245,state252,state253] ⟨checked245,checked252,checked253,True.intro⟩ pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [] True.intro (fun _ => none) state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro (fun _ => none) state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [state256] ⟨checked256,True.intro⟩ (fun _ => none) state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ (fun _ => none) state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro (fun _ => none) state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [] True.intro (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [state261,state262] ⟨checked261,checked262,True.intro⟩ (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [state263] ⟨checked263,True.intro⟩ pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [] True.intro pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state265] ⟨checked265,True.intro⟩ (fun _ => none) state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [state266] ⟨checked266,True.intro⟩ pick267 state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [state268] ⟨checked268,True.intro⟩ pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state259,state264,state267,state269] ⟨checked259,checked264,checked267,checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [state255,state258,state270] ⟨checked255,checked258,checked270,True.intro⟩ pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro (fun _ => none) state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state271,state272,state273,state274] ⟨checked271,checked272,checked273,checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro (fun _ => none) state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state276] ⟨checked276,True.intro⟩ pick277 state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro pick278 state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [] True.intro pick279 state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro (fun _ => none) state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [state280] ⟨checked280,True.intro⟩ pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state275,state277,state278,state279,state281] ⟨checked275,checked277,checked278,checked279,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [] True.intro (fun _ => none) state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state283,state284] ⟨checked283,checked284,True.intro⟩ (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state163,state242,state244,state254,state282,state285] ⟨checked163,checked242,checked244,checked254,checked282,checked285,True.intro⟩ (fun _ => none) state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [] True.intro (fun _ => none) state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [] True.intro (fun _ => none) state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [] True.intro (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [] True.intro (fun _ => none) state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [] True.intro (fun _ => none) state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state287,state288,state289,state290,state291] ⟨checked287,checked288,checked289,checked290,checked291,True.intro⟩ (fun _ => none) state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro (fun _ => none) state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [] True.intro pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [state292,state293,state294,state295] ⟨checked292,checked293,checked294,checked295,True.intro⟩ pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [] True.intro (fun _ => none) state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [state297] ⟨checked297,True.intro⟩ (fun _ => none) state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [] True.intro (fun _ => none) state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [] True.intro (fun _ => none) state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [state298,state299,state300] ⟨checked298,checked299,checked300,True.intro⟩ pick301 state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [] True.intro (fun _ => none) state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [] True.intro (fun _ => none) state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro (fun _ => none) state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [state303,state304] ⟨checked303,checked304,True.intro⟩ pick305 state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [state302,state305] ⟨checked302,checked305,True.intro⟩ pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [] True.intro pick307 state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [state307] ⟨checked307,True.intro⟩ pick308 state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [state301,state306,state308] ⟨checked301,checked306,checked308,True.intro⟩ pick309 state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [] True.intro (fun _ => none) state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [state296,state309,state310] ⟨checked296,checked309,checked310,True.intro⟩ (fun _ => none) state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [] True.intro (fun _ => none) state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [] True.intro (fun _ => none) state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [state312,state313] ⟨checked312,checked313,True.intro⟩ pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro (fun _ => none) state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [state315] ⟨checked315,True.intro⟩ pick316 state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro pick317 state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [] True.intro (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [state317,state318] ⟨checked317,checked318,True.intro⟩ pick319 state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [] True.intro pick320 state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro (fun _ => none) state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [state321] ⟨checked321,True.intro⟩ pick322 state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [state319,state320,state322] ⟨checked319,checked320,checked322,True.intro⟩ pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [] True.intro pick325 state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [state323,state324,state325] ⟨checked323,checked324,checked325,True.intro⟩ pick326 state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [] True.intro pick327 state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [] True.intro (fun _ => none) state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [] True.intro (fun _ => none) state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro pick330 state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [state330] ⟨checked330,True.intro⟩ pick331 state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [] True.intro (fun _ => none) state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [state332] ⟨checked332,True.intro⟩ (fun _ => none) state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [] True.intro (fun _ => none) state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [] True.intro (fun _ => none) state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [state335] ⟨checked335,True.intro⟩ (fun _ => none) state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [] True.intro pick337 state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [] True.intro pick338 state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [] True.intro (fun _ => none) state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [state339] ⟨checked339,True.intro⟩ (fun _ => none) state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [state338,state340] ⟨checked338,checked340,True.intro⟩ pick341 state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [] True.intro (fun _ => none) state342 (by decide +kernel)
  have checked343 : impossible state343 := replay [state337,state341,state342] ⟨checked337,checked341,checked342,True.intro⟩ pick343 state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state334,state336,state343] ⟨checked334,checked336,checked343,True.intro⟩ pick344 state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [] True.intro (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [] True.intro (fun _ => none) state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [] True.intro (fun _ => none) state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [state329,state331,state333,state344,state345,state346,state347] ⟨checked329,checked331,checked333,checked344,checked345,checked346,checked347,True.intro⟩ pick348 state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [] True.intro pick349 state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [state349] ⟨checked349,True.intro⟩ pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [] True.intro (fun _ => none) state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [state351] ⟨checked351,True.intro⟩ (fun _ => none) state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [] True.intro (fun _ => none) state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [state353] ⟨checked353,True.intro⟩ pick354 state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [] True.intro (fun _ => none) state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [state355] ⟨checked355,True.intro⟩ (fun _ => none) state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [] True.intro (fun _ => none) state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [] True.intro pick358 state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [state356,state357,state358] ⟨checked356,checked357,checked358,True.intro⟩ pick359 state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [] True.intro (fun _ => none) state360 (by decide +kernel)
  have checked361 : impossible state361 := replay [state360] ⟨checked360,True.intro⟩ pick361 state361 (by decide +kernel)
  have checked362 : impossible state362 := replay [state354,state359,state361] ⟨checked354,checked359,checked361,True.intro⟩ pick362 state362 (by decide +kernel)
  have checked363 : impossible state363 := replay [] True.intro (fun _ => none) state363 (by decide +kernel)
  have checked364 : impossible state364 := replay [state363] ⟨checked363,True.intro⟩ pick364 state364 (by decide +kernel)
  have checked365 : impossible state365 := replay [state352,state362,state364] ⟨checked352,checked362,checked364,True.intro⟩ pick365 state365 (by decide +kernel)
  have checked366 : impossible state366 := replay [] True.intro (fun _ => none) state366 (by decide +kernel)
  have checked367 : impossible state367 := replay [state348,state350,state365,state366] ⟨checked348,checked350,checked365,checked366,True.intro⟩ pick367 state367 (by decide +kernel)
  have checked368 : impossible state368 := replay [] True.intro pick368 state368 (by decide +kernel)
  have checked369 : impossible state369 := replay [state368] ⟨checked368,True.intro⟩ (fun _ => none) state369 (by decide +kernel)
  have checked370 : impossible state370 := replay [] True.intro (fun _ => none) state370 (by decide +kernel)
  have checked371 : impossible state371 := replay [] True.intro (fun _ => none) state371 (by decide +kernel)
  have checked372 : impossible state372 := replay [state369,state370,state371] ⟨checked369,checked370,checked371,True.intro⟩ pick372 state372 (by decide +kernel)
  have checked373 : impossible state373 := replay [] True.intro pick373 state373 (by decide +kernel)
  have checked374 : impossible state374 := replay [state373] ⟨checked373,True.intro⟩ pick374 state374 (by decide +kernel)
  have checked375 : impossible state375 := replay [state374] ⟨checked374,True.intro⟩ (fun _ => none) state375 (by decide +kernel)
  have checked376 : impossible state376 := replay [] True.intro pick376 state376 (by decide +kernel)
  have checked377 : impossible state377 := replay [state328,state367,state372,state375,state376] ⟨checked328,checked367,checked372,checked375,checked376,True.intro⟩ pick377 state377 (by decide +kernel)
  have checked378 : impossible state378 := replay [] True.intro (fun _ => none) state378 (by decide +kernel)
  have checked379 : impossible state379 := replay [state378] ⟨checked378,True.intro⟩ pick379 state379 (by decide +kernel)
  have checked380 : impossible state380 := replay [] True.intro (fun _ => none) state380 (by decide +kernel)
  have checked381 : impossible state381 := replay [] True.intro (fun _ => none) state381 (by decide +kernel)
  have checked382 : impossible state382 := replay [state380,state381] ⟨checked380,checked381,True.intro⟩ pick382 state382 (by decide +kernel)
  have checked383 : impossible state383 := replay [state382] ⟨checked382,True.intro⟩ pick383 state383 (by decide +kernel)
  have checked384 : impossible state384 := replay [state379,state383] ⟨checked379,checked383,True.intro⟩ pick384 state384 (by decide +kernel)
  have checked385 : impossible state385 := replay [] True.intro (fun _ => none) state385 (by decide +kernel)
  have checked386 : impossible state386 := replay [state384,state385] ⟨checked384,checked385,True.intro⟩ pick386 state386 (by decide +kernel)
  have checked387 : impossible state387 := replay [] True.intro pick387 state387 (by decide +kernel)
  have checked388 : impossible state388 := replay [] True.intro (fun _ => none) state388 (by decide +kernel)
  have checked389 : impossible state389 := replay [state388] ⟨checked388,True.intro⟩ pick389 state389 (by decide +kernel)
  have checked390 : impossible state390 := replay [] True.intro (fun _ => none) state390 (by decide +kernel)
  have checked391 : impossible state391 := replay [] True.intro pick391 state391 (by decide +kernel)
  have checked392 : impossible state392 := replay [state391] ⟨checked391,True.intro⟩ pick392 state392 (by decide +kernel)
  have checked393 : impossible state393 := replay [state387,state389,state390,state392] ⟨checked387,checked389,checked390,checked392,True.intro⟩ pick393 state393 (by decide +kernel)
  have checked394 : impossible state394 := replay [state393] ⟨checked393,True.intro⟩ (fun _ => none) state394 (by decide +kernel)
  have checked395 : impossible state395 := replay [] True.intro pick395 state395 (by decide +kernel)
  have checked396 : impossible state396 := replay [] True.intro (fun _ => none) state396 (by decide +kernel)
  have checked397 : impossible state397 := replay [state396] ⟨checked396,True.intro⟩ pick397 state397 (by decide +kernel)
  have checked398 : impossible state398 := replay [state395,state397] ⟨checked395,checked397,True.intro⟩ pick398 state398 (by decide +kernel)
  have checked399 : impossible state399 := replay [state398] ⟨checked398,True.intro⟩ pick399 state399 (by decide +kernel)
  have checked400 : impossible state400 := replay [state399] ⟨checked399,True.intro⟩ pick400 state400 (by decide +kernel)
  have checked401 : impossible state401 := replay [state400] ⟨checked400,True.intro⟩ pick401 state401 (by decide +kernel)
  have checked402 : impossible state402 := replay [] True.intro pick402 state402 (by decide +kernel)
  have checked403 : impossible state403 := replay [state402] ⟨checked402,True.intro⟩ (fun _ => none) state403 (by decide +kernel)
  have checked404 : impossible state404 := replay [] True.intro (fun _ => none) state404 (by decide +kernel)
  have checked405 : impossible state405 := replay [state404] ⟨checked404,True.intro⟩ (fun _ => none) state405 (by decide +kernel)
  have checked406 : impossible state406 := replay [state403,state405] ⟨checked403,checked405,True.intro⟩ pick406 state406 (by decide +kernel)
  have checked407 : impossible state407 := replay [] True.intro (fun _ => none) state407 (by decide +kernel)
  have checked408 : impossible state408 := replay [] True.intro (fun _ => none) state408 (by decide +kernel)
  have checked409 : impossible state409 := replay [] True.intro (fun _ => none) state409 (by decide +kernel)
  have checked410 : impossible state410 := replay [] True.intro (fun _ => none) state410 (by decide +kernel)
  have checked411 : impossible state411 := replay [] True.intro pick411 state411 (by decide +kernel)
  have checked412 : impossible state412 := replay [] True.intro (fun _ => none) state412 (by decide +kernel)
  have checked413 : impossible state413 := replay [state412] ⟨checked412,True.intro⟩ (fun _ => none) state413 (by decide +kernel)
  have checked414 : impossible state414 := replay [state411,state413] ⟨checked411,checked413,True.intro⟩ pick414 state414 (by decide +kernel)
  have checked415 : impossible state415 := replay [] True.intro (fun _ => none) state415 (by decide +kernel)
  have checked416 : impossible state416 := replay [state406,state407,state408,state409,state410,state414,state415] ⟨checked406,checked407,checked408,checked409,checked410,checked414,checked415,True.intro⟩ pick416 state416 (by decide +kernel)
  have checked417 : impossible state417 := replay [] True.intro pick417 state417 (by decide +kernel)
  have checked418 : impossible state418 := replay [] True.intro pick418 state418 (by decide +kernel)
  have checked419 : impossible state419 := replay [state418] ⟨checked418,True.intro⟩ pick419 state419 (by decide +kernel)
  have checked420 : impossible state420 := replay [] True.intro (fun _ => none) state420 (by decide +kernel)
  have checked421 : impossible state421 := replay [state419,state420] ⟨checked419,checked420,True.intro⟩ pick421 state421 (by decide +kernel)
  have checked422 : impossible state422 := replay [state421] ⟨checked421,True.intro⟩ pick422 state422 (by decide +kernel)
  have checked423 : impossible state423 := replay [state377,state386,state394,state401,state416,state417,state422] ⟨checked377,checked386,checked394,checked401,checked416,checked417,checked422,True.intro⟩ pick423 state423 (by decide +kernel)
  have checked424 : impossible state424 := replay [] True.intro pick424 state424 (by decide +kernel)
  have checked425 : impossible state425 := replay [state314,state316,state326,state327,state423,state424] ⟨checked314,checked316,checked326,checked327,checked423,checked424,True.intro⟩ pick425 state425 (by decide +kernel)
  have checked426 : impossible state426 := replay [] True.intro (fun _ => none) state426 (by decide +kernel)
  have checked427 : impossible state427 := replay [state426] ⟨checked426,True.intro⟩ (fun _ => none) state427 (by decide +kernel)
  have checked428 : impossible state428 := replay [] True.intro (fun _ => none) state428 (by decide +kernel)
  have checked429 : impossible state429 := replay [state425,state427,state428] ⟨checked425,checked427,checked428,True.intro⟩ (fun _ => none) state429 (by decide +kernel)
  have checked430 : impossible state430 := replay [] True.intro pick430 state430 (by decide +kernel)
  have checked431 : impossible state431 := replay [] True.intro (fun _ => none) state431 (by decide +kernel)
  have checked432 : impossible state432 := replay [] True.intro (fun _ => none) state432 (by decide +kernel)
  have checked433 : impossible state433 := replay [] True.intro (fun _ => none) state433 (by decide +kernel)
  have checked434 : impossible state434 := replay [state433] ⟨checked433,True.intro⟩ (fun _ => none) state434 (by decide +kernel)
  have checked435 : impossible state435 := replay [] True.intro (fun _ => none) state435 (by decide +kernel)
  have checked436 : impossible state436 := replay [] True.intro (fun _ => none) state436 (by decide +kernel)
  have checked437 : impossible state437 := replay [state435,state436] ⟨checked435,checked436,True.intro⟩ pick437 state437 (by decide +kernel)
  have checked438 : impossible state438 := replay [state434,state437] ⟨checked434,checked437,True.intro⟩ pick438 state438 (by decide +kernel)
  have checked439 : impossible state439 := replay [state432,state438] ⟨checked432,checked438,True.intro⟩ pick439 state439 (by decide +kernel)
  have checked440 : impossible state440 := replay [state439] ⟨checked439,True.intro⟩ (fun _ => none) state440 (by decide +kernel)
  have checked441 : impossible state441 := replay [] True.intro (fun _ => none) state441 (by decide +kernel)
  have checked442 : impossible state442 := replay [state441] ⟨checked441,True.intro⟩ (fun _ => none) state442 (by decide +kernel)
  have checked443 : impossible state443 := replay [state442] ⟨checked442,True.intro⟩ (fun _ => none) state443 (by decide +kernel)
  have checked444 : impossible state444 := replay [state443] ⟨checked443,True.intro⟩ (fun _ => none) state444 (by decide +kernel)
  have checked445 : impossible state445 := replay [state440,state444] ⟨checked440,checked444,True.intro⟩ pick445 state445 (by decide +kernel)
  have checked446 : impossible state446 := replay [] True.intro (fun _ => none) state446 (by decide +kernel)
  have checked447 : impossible state447 := replay [state446] ⟨checked446,True.intro⟩ pick447 state447 (by decide +kernel)
  have checked448 : impossible state448 := replay [] True.intro pick448 state448 (by decide +kernel)
  have checked449 : impossible state449 := replay [state447,state448] ⟨checked447,checked448,True.intro⟩ pick449 state449 (by decide +kernel)
  have checked450 : impossible state450 := replay [] True.intro pick450 state450 (by decide +kernel)
  have checked451 : impossible state451 := replay [state450] ⟨checked450,True.intro⟩ (fun _ => none) state451 (by decide +kernel)
  have checked452 : impossible state452 := replay [state445,state449,state451] ⟨checked445,checked449,checked451,True.intro⟩ pick452 state452 (by decide +kernel)
  have checked453 : impossible state453 := replay [state430,state431,state452] ⟨checked430,checked431,checked452,True.intro⟩ (fun _ => none) state453 (by decide +kernel)
  have checked454 : impossible state454 := replay [] True.intro (fun _ => none) state454 (by decide +kernel)
  have checked455 : impossible state455 := replay [] True.intro pick455 state455 (by decide +kernel)
  have checked456 : impossible state456 := replay [state453,state454,state455] ⟨checked453,checked454,checked455,True.intro⟩ (fun _ => none) state456 (by decide +kernel)
  have checked457 : impossible state457 := replay [state286,state311,state429,state456] ⟨checked286,checked311,checked429,checked456,True.intro⟩ (fun _ => none) state457 (by decide +kernel)
  have checked458 : impossible state458 := replay [] True.intro pick458 state458 (by decide +kernel)
  have checked459 : impossible state459 := replay [state458] ⟨checked458,True.intro⟩ (fun _ => none) state459 (by decide +kernel)
  have checked460 : impossible state460 := replay [state459] ⟨checked459,True.intro⟩ pick460 state460 (by decide +kernel)
  have checked461 : impossible state461 := replay [state11,state149,state159,state161,state457,state460] ⟨checked11,checked149,checked159,checked161,checked457,checked460,True.intro⟩ pick461 state461 (by decide +kernel)
  have checked462 : impossible state462 := replay [] True.intro (fun _ => none) state462 (by decide +kernel)
  have checked463 : impossible state463 := replay [state462] ⟨checked462,True.intro⟩ (fun _ => none) state463 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state461,state463] ⟨checked461,checked463,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT73103.Search

namespace OMA.SuppliersT73103.Search

/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,73,103,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n61 : 61∉P) (n127 : 127∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n61,n127⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT73103.Search
#print axioms OMA.SuppliersT73103.Search.branch_impossible
