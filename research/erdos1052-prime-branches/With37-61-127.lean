import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT61127.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,61,127,137,257,547}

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
  no73 : 73∉P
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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠73 ∧ q≠103)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n73 : p≠73 := fun eq => C.no73 (eq ▸ pP)
  have n103 : p≠103 := fun eq => C.no103 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n73,n103]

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

def initial : State := ⟨3,[13,37,61,127],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 31 61 pr gt (by decide) (by decide) dv)
      · decide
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

end OMA.SuppliersT61127.Search

namespace OMA.SuppliersT61127.Search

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

end OMA.SuppliersT61127.Search


namespace OMA.SuppliersT61127.Search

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

end OMA.SuppliersT61127.Search


namespace OMA.SuppliersT61127.Search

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

end OMA.SuppliersT61127.Search

namespace OMA.SuppliersT61127.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 4063 then (if q < 3043 then (if q < 1247 then (if q < 961 then 17 else 31) else (if q < 2047 then 29 else (if q < 2921 then 23 else 23))) else (if q < 3551 then (if q < 3071 then 17 else 37) else (if q < 3743 then 53 else (if q < 3901 then 19 else 47)))) else (if q < 7087 then (if q < 4757 then (if q < 4607 then 17 else 17) else (if q < 5321 then 67 else (if q < 5771 then 17 else 29))) else (if q < 7463 then (if q < 7093 then 19 else 41) else (if q < 7807 then 17 else (if q < 9131 then 37 else 23)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 18373 then (if q < 12247 then (if q < 10643 then (if q < 9983 then 41 else 67) else (if q < 11707 then 29 else (if q < 12191 then 23 else 73))) else (if q < 13303 then (if q < 13207 then 37 else 47) else (if q < 14191 then 53 else (if q < 17531 then 23 else 47)))) else (if q < 21311 then (if q < 18943 then (if q < 18383 then 19 else 31) else (if q < 19967 then 19 else (if q < 21253 then 41 else 53))) else (if q < 23423 then (if q < 23411 then 101 else 41) else (if q < 24383 then 59 else (if q < 24511 then 37 else 127)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 42617 then (if q < 36863 then (if q < 32761 then (if q < 29933 then 79 else 37) else (if q < 34553 then 181 else (if q < 36103 then 109 else 79))) else (if q < 38063 then (if q < 38057 then 191 else 19) else (if q < 39911 then 17 else (if q < 42527 then 107 else 23)))) else (if q < 49141 then (if q < 46741 then (if q < 46481 then 19 else 53) else (if q < 46847 then 43 else (if q < 48703 then 79 else 113))) else (if q < 52831 then (if q < 49151 then 157 else 23) else (if q < 56387 then 23 else (if q < 56831 then 113 else 17)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 93641 then (if q < 76127 then (if q < 62431 then (if q < 59867 then 29 else 131) else (if q < 73103 then 149 else (if q < 73487 then 41 else 43))) else (if q < 79663 then (if q < 79223 then 269 else 227) else (if q < 92327 then 29 else (if q < 93451 then 17 else 113)))) else (if q < 105631 then (if q < 93661 then (if q < 93647 then 29 else 37) else (if q < 98291 then 229 else (if q < 98303 then 227 else 197))) else (if q < 108113 then (if q < 108091 then 73 else 19) else (if q < 108307 then 73 else (if q < 113293 then 17 else 277)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 146207 then (if q < 123061 then (if q < 119423 then (if q < 113653 then 151 else 89) else (if q < 119443 then 307 else (if q < 119491 then 31 else 19))) else (if q < 123943 then (if q < 123103 then 109 else 257) else (if q < 144373 then 41 else (if q < 146183 then 59 else 17)))) else (if q < 157987 then (if q < 147071 then (if q < 147067 then 293 else 17) else (if q < 150361 then 61 else (if q < 152177 then 53 else 43))) else (if q < 158441 then (if q < 158287 then 23 else 17) else (if q < 158447 then 19 else (if q < 158491 then 23 else 17)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 196093 then (if q < 187007 then (if q < 162137 then (if q < 159743 then 17 else 31) else (if q < 168941 then 281 else (if q < 186973 then 241 else 181))) else (if q < 187391 then (if q < 187283 then 43 else 19) else (if q < 194563 then 17 else (if q < 195067 then 53 else 97)))) else (if q < 216221 then (if q < 196607 then (if q < 196571 then 157 else 17) else (if q < 202903 then 421 else (if q < 211327 then 331 else 17))) else (if q < 225551 then (if q < 225403 then 463 else 17) else (if q < 227287 then 283 else (if q < 227327 then 167 else 59)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 303881 then (if q < 276167 then (if q < 247903 then (if q < 244273 then 41 else 17) else (if q < 249343 then 157 else (if q < 276161 then 23 else 23))) else (if q < 276743 then (if q < 276301 then 29 else 17) else (if q < 294143 then 17 else (if q < 303103 then 107 else 47)))) else (if q < 368887 then (if q < 318463 then (if q < 303887 then 37 else 409) else (if q < 339881 then 31 else (if q < 340607 then 17 else 23))) else (if q < 369371 then (if q < 369311 then 293 else 23) else (if q < 371093 then 37 else (if q < 371611 then 17 else 23)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 422503 then (if q < 389887 then (if q < 374567 then (if q < 373991 then 71 else 61) else (if q < 388873 then 463 else (if q < 389821 then 19 else 457))) else (if q < 391933 then (if q < 391927 then 31 else 349) else (if q < 392191 then 31 else (if q < 393167 then 173 else 19)))) else (if q < 450511 then (if q < 433231 then (if q < 425983 then 19 else 23) else (if q < 433247 then 29 else (if q < 433343 then 41 else 23))) else (if q < 451091 then (if q < 451027 then 43 else 17) else (if q < 454567 then 317 else (if q < 454591 then 41 else 83)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 560711 then (if q < 495553 then (if q < 474863 then (if q < 455303 then 19 else 59) else (if q < 477667 then 149 else (if q < 492493 then 631 else 587))) else (if q < 524191 then (if q < 499453 then 277 else 19) else (if q < 552323 then 19 else (if q < 560467 then 127 else 137)))) else (if q < 587903 then (if q < 577663 then (if q < 576607 then 17 else 29) else (if q < 577783 then 239 else (if q < 583691 then 23 else 71))) else (if q < 588271 then (if q < 588031 then 23 else 19) else (if q < 588281 then 23 else (if q < 607757 then 241 else 47)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 681203 then (if q < 675767 then (if q < 609023 then (if q < 608983 then 127 else 37) else (if q < 631951 then 53 else (if q < 638591 then 163 else 199))) else (if q < 680191 then (if q < 675893 then 17 else 31) else (if q < 680423 then 167 else (if q < 680447 then 523 else 19)))) else (if q < 738761 then (if q < 736891 then (if q < 733043 then 571 else 53) else (if q < 737983 then 43 else (if q < 738371 then 577 else 157))) else (if q < 738767 then (if q < 738763 then 31 else 347) else (if q < 742187 then 53 else (if q < 743663 then 23 else 37)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 812023 then (if q < 779263 then (if q < 747983 then (if q < 747973 then 29 else 19) else (if q < 748031 then 17 else (if q < 749311 then 73 else 163))) else (if q < 786287 then (if q < 780271 then 17 else 41) else (if q < 811543 then 37 else (if q < 811903 then 173 else 17)))) else (if q < 902107 then (if q < 845311 then (if q < 845023 then 107 else 83) else (if q < 866687 then 887 else (if q < 902063 then 839 else 19))) else (if q < 902183 then (if q < 902171 then 419 else 37) else (if q < 902207 then 43 else (if q < 907261 then 17 else 149)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 985021 then (if q < 955291 then (if q < 938911 then (if q < 910607 then 181 else 37) else (if q < 947923 then 127 else (if q < 949727 then 29 else 97))) else (if q < 955447 then (if q < 955343 then 347 else 163) else (if q < 977287 then 71 else (if q < 984967 then 757 else 61)))) else (if q < 999421 then (if q < 998911 then (if q < 985087 then 23 else 31) else (if q < 999301 then 967 else (if q < 999391 then 181 else 97))) else (if q < 1048441 then (if q < 1040383 then 53 else 17) else (if q < 1104647 then 17 else (if q < 1120813 then 83 else 23)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 1215551 then (if q < 1176563 then (if q < 1154917 then (if q < 1146553 then 283 else 137) else (if q < 1166621 then 223 else (if q < 1168891 then 107 else 151))) else (if q < 1208453 then (if q < 1202911 then 37 else 211) else (if q < 1212193 then 53 else (if q < 1215343 then 31 else 23)))) else (if q < 1277167 then (if q < 1267583 then (if q < 1218047 then 17 else 577) else (if q < 1267963 then 37 else (if q < 1267967 then 313 else 23))) else (if q < 1277951 then (if q < 1277183 then 23 else 211) else (if q < 1350263 then 83 else (if q < 1351787 then 47 else 229)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 1482427 then (if q < 1477451 then (if q < 1475533 then (if q < 1466083 then 37 else 31) else (if q < 1475941 then 109 else (if q < 1477183 then 31 else 59))) else (if q < 1477523 then (if q < 1477481 then 23 else 53) else (if q < 1477543 then 43 else (if q < 1477627 then 23 else 509)))) else (if q < 1496023 then (if q < 1487323 then (if q < 1486447 then 47 else 83) else (if q < 1487327 then 29 else (if q < 1495807 then 43 else 109))) else (if q < 1498271 then (if q < 1496063 then 29 else 59) else (if q < 1498591 then 199 else (if q < 1499083 then 41 else 41)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 1620727 then (if q < 1572671 then (if q < 1559287 then (if q < 1499131 then 373 else 59) else (if q < 1567711 then 113 else (if q < 1572541 then 29 else 89))) else (if q < 1608073 then (if q < 1572863 then 23 else 71) else (if q < 1611271 then 53 else (if q < 1611373 then 499 else 1009)))) else (if q < 1733131 then (if q < 1690111 then (if q < 1623121 then 277 else 43) else (if q < 1703623 then 701 else (if q < 1719833 then 509 else 71))) else (if q < 1804111 then (if q < 1733351 then 821 else 19) else (if q < 1804223 then 311 else (if q < 1804343 then 521 else 1109)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 1954783 then (if q < 1818493 then (if q < 1818301 then (if q < 1818253 then 241 else 193) else (if q < 1818367 then 541 else (if q < 1818463 then 31 else 167))) else (if q < 1911883 then (if q < 1818623 then 151 else 19) else (if q < 1911901 then 29 else (if q < 1954471 then 37 else 23)))) else (if q < 1970047 then (if q < 1969663 then (if q < 1968991 then 107 else 17) else (if q < 1969927 then 379 else (if q < 1969951 then 23 else 59))) else (if q < 1979167 then (if q < 1970167 then 139 else 19) else (if q < 1998481 then 37 else (if q < 1998847 then 37 else 991)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 2351567 then (if q < 2306431 then (if q < 2213951 then (if q < 2096767 then 71 else 233) else (if q < 2241383 then 769 else (if q < 2242831 then 47 else 29))) else (if q < 2337787 then (if q < 2311093 then 31 else 107) else (if q < 2337791 then 311 else (if q < 2351563 then 103 else 59)))) else (if q < 2430661 then (if q < 2353151 then (if q < 2352127 then 31 else 37) else (if q < 2405503 then 881 else (if q < 2416907 then 97 else 17))) else (if q < 2431031 then (if q < 2430941 then 43 else 491) else (if q < 2431103 then 19 else (if q < 2434631 then 953 else 181)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 2720831 then (if q < 2554367 then (if q < 2535023 then (if q < 2527807 then 67 else 349) else (if q < 2535167 then 17 else (if q < 2549221 then 1097 else 883))) else (if q < 2593231 then (if q < 2555383 then 71 else 173) else (if q < 2700527 then 17 else (if q < 2719351 then 19 else 31)))) else (if q < 2810963 then (if q < 2721647 then (if q < 2721643 then 23 else 71) else (if q < 2721791 then 101 else (if q < 2724863 then 1187 else 1217))) else (if q < 2945791 then (if q < 2931701 then 97 else 17) else (if q < 2954921 then 29 else (if q < 2954971 then 1013 else 23)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 2992127 then (if q < 2974847 then (if q < 2968751 then (if q < 2955263 then 23 else 17) else (if q < 2973323 then 719 else (if q < 2974843 then 61 else 23))) else (if q < 2990461 then (if q < 2988511 then 17 else 53) else (if q < 2991487 then 283 else (if q < 2991607 then 37 else 19)))) else (if q < 3113023 then (if q < 2996731 then (if q < 2996723 then 113 else 73) else (if q < 2997661 then 41 else (if q < 2998271 then 17 else 47))) else (if q < 3137503 then (if q < 3121147 then 17 else 937) else (if q < 3145151 then 17 else (if q < 3145213 then 41 else 761)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 3466703 then (if q < 3439301 then (if q < 3246247 then (if q < 3241261 then 61 else 47) else (if q < 3379213 then 127 else (if q < 3381247 then 251 else 1069))) else (if q < 3459647 then (if q < 3457171 then 107 else 17) else (if q < 3464753 then 79 else (if q < 3465983 then 17 else 199)))) else (if q < 3608831 then (if q < 3608431 then (if q < 3600703 then 43 else 457) else (if q < 3608447 then 31 else (if q < 3608687 then 23 else 67))) else (if q < 3629047 then (if q < 3628861 then 101 else 1427) else (if q < 3636803 then 307 else (if q < 3637247 then 29 else 61)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 3909313 then (if q < 3821567 then (if q < 3755281 then (if q < 3747943 then 439 else 599) else (if q < 3791707 then 101 else (if q < 3793997 then 157 else 31))) else (if q < 3908551 then (if q < 3908161 then 827 else 41) else (if q < 3908917 then 23 else (if q < 3909151 then 367 else 359)))) else (if q < 3997207 then (if q < 3940087 then (if q < 3939967 then 149 else 53) else (if q < 3958081 then 19 else (if q < 3966463 then 1249 else 41))) else (if q < 4160773 then (if q < 3997687 then 53 else 317) else (if q < 4193767 then 113 else (if q < 4418591 then 41 else 1663)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 4862183 then (if q < 4586221 then (if q < 4420253 then (if q < 4418681 then 53 else 557) else (if q < 4427903 then 53 else (if q < 4447283 then 1259 else 53))) else (if q < 4667503 then (if q < 4666993 then 809 else 17) else (if q < 4703227 then 17 else (if q < 4824221 then 31 else 47)))) else (if q < 5065201 then (if q < 4869383 then (if q < 4862201 then 257 else 1153) else (if q < 4869691 then 277 else (if q < 4872191 then 61 else 109))) else (if q < 5070047 then (if q < 5068823 then 17 else 29) else (if q < 5095063 then 59 else (if q < 5095141 then 59 else 317)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 5863397 then (if q < 5406143 then (if q < 5111807 then (if q < 5108671 then 109 else 839) else (if q < 5183627 then 31 else (if q < 5185757 then 89 else 43))) else (if q < 5441503 then (if q < 5437741 then 293 else 31) else (if q < 5441647 then 137 else (if q < 5615293 then 29 else 971)))) else (if q < 5902207 then (if q < 5864351 then (if q < 5863723 then 389 else 19) else (if q < 5891551 then 29 else (if q < 5893603 then 1009 else 137))) else (if q < 5909951 then (if q < 5903767 then 1153 else 109) else (if q < 5910007 then 157 else (if q < 5910131 then 19 else 701)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 5993447 then (if q < 5980927 then (if q < 5910511 then (if q < 5910503 then 17 else 587) else (if q < 5929711 then 233 else (if q < 5945791 then 31 else 1117))) else (if q < 5983871 then (if q < 5982967 then 179 else 19) else (if q < 5993087 then 1609 else (if q < 5993443 then 23 else 881)))) else (if q < 5996531 then (if q < 5995567 then (if q < 5994367 then 31 else 19) else (if q < 5995811 then 337 else (if q < 5996351 then 19 else 103))) else (if q < 6237151 then (if q < 6221983 then 1453 else 17) else (if q < 6238207 then 313 else (if q < 6241541 then 107 else 829)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 6482527 then (if q < 6290653 then (if q < 6290287 then (if q < 6270973 then 73 else 23) else (if q < 6290303 then 1019 else (if q < 6290651 then 29 else 29))) else (if q < 6291407 then (if q < 6290663 then 19 else 17) else (if q < 6291443 then 1873 else (if q < 6442201 then 23 else 17)))) else (if q < 6492901 then (if q < 6482911 then (if q < 6482743 then 23 else 19) else (if q < 6482941 then 73 else (if q < 6492487 then 23 else 17))) else (if q < 6760447 then (if q < 6760063 then 61 else 191) else (if q < 6814903 then 19 else (if q < 6878237 then 953 else 43)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 7217471 then (if q < 7208191 then (if q < 6931711 then (if q < 6919291 then 17 else 61) else (if q < 6933281 then 53 else (if q < 6933391 then 23 else 2089))) else (if q < 7216457 then (if q < 7216393 then 1367 else 1367) else (if q < 7216463 then 23 else (if q < 7216511 then 139 else 71)))) else (if q < 7273163 then (if q < 7217663 then (if q < 7217647 then 107 else 59) else (if q < 7255543 then 19 else (if q < 7257727 then 73 else 593))) else (if q < 7273471 then (if q < 7273207 then 127 else 83) else (if q < 7284863 then 113 else (if q < 7506781 then 197 else 953)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 7991293 then (if q < 7818373 then (if q < 7642751 then (if q < 7642231 then 89 else 17) else (if q < 7643147 then 61 else (if q < 7643557 then 313 else 17))) else (if q < 7879903 then (if q < 7818823 then 73 else 19) else (if q < 7880701 then 1307 else (if q < 7990783 then 283 else 59)))) else (if q < 8837363 then (if q < 8387551 then (if q < 7993927 then 2647 else 17) else (if q < 8388607 then 137 else (if q < 8786621 then 47 else 23))) else (if q < 8842703 then (if q < 8837371 then 47 else 163) else (if q < 8855807 then 17 else (if q < 8971327 then 43 else 433)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 9712663 then (if q < 9351151 then (if q < 9172447 then (if q < 9172081 then 83 else 59) else (if q < 9333991 then 457 else (if q < 9339067 then 421 else 107))) else (if q < 9623293 then (if q < 9412607 then 79 else 223) else (if q < 9637267 then 37 else (if q < 9699253 then 409 else 19)))) else (if q < 9738527 then (if q < 9723787 then (if q < 9713023 then 109 else 41) else (if q < 9724367 then 29 else (if q < 9724397 then 29 else 137))) else (if q < 9739391 then (if q < 9738731 then 227 else 613) else (if q < 9743743 then 1153 else (if q < 10110721 then 23 else 139)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 10372927 then (if q < 10189603 then (if q < 10140287 then (if q < 10140271 then 23 else 59) else (if q < 10140671 then 2113 else (if q < 10143743 then 97 else 43))) else (if q < 10221943 then (if q < 10190863 then 647 else 23) else (if q < 10222363 then 19 else (if q < 10222367 then 79 else 71)))) else (if q < 10883071 then (if q < 10802111 then (if q < 10797067 then 233 else 3259) else (if q < 10812287 then 23 else (if q < 10814303 then 1499 else 29))) else (if q < 10887143 then (if q < 10887103 then 23 else 89) else (if q < 10887167 then 107 else (if q < 10899263 then 239 else 23)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 11820223 then (if q < 11797321 then (if q < 11727941 then (if q < 11726753 then 29 else 17) else (if q < 11787343 then 431 else (if q < 11790271 then 97 else 937))) else (if q < 11819131 then (if q < 11813951 then 23 else 491) else (if q < 11819711 then 17 else (if q < 11820007 then 31 else 53)))) else (if q < 11892533 then (if q < 11868403 then (if q < 11820287 then 19 else 17) else (if q < 11875007 then 883 else (if q < 11885491 then 29 else 59))) else (if q < 11898493 then (if q < 11895073 then 383 else 101) else (if q < 11965951 then 2339 else (if q < 11966431 then 29 else 61)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 12468223 then (if q < 11990647 then (if q < 11986151 then (if q < 11968511 then 59 else 31) else (if q < 11986927 then 23 else (if q < 11986943 then 37 else 83))) else (if q < 11993063 then (if q < 11993053 then 3371 else 881) else (if q < 11993087 then 31 else (if q < 12443713 then 43 else 23)))) else (if q < 12581311 then (if q < 12484607 then (if q < 12483083 then 37 else 17) else (if q < 12541951 then 23 else (if q < 12548611 then 563 else 71))) else (if q < 12582883 then (if q < 12581363 then 61 else 19) else (if q < 12582887 then 19 else (if q < 12864337 then 47 else 23)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 13757207 then (if q < 12992383 then (if q < 12984991 then (if q < 12965503 then 1223 else 37) else (if q < 12984997 then 17 else (if q < 12990463 then 137 else 29))) else (if q < 13524991 then (if q < 13516861 then 3449 else 2113) else (if q < 13629823 then 29 else (if q < 13631461 then 23 else 557)))) else (if q < 14434751 then (if q < 13866563 then (if q < 13864933 then 59 else 103) else (if q < 13866751 then 431 else (if q < 14396203 then 19 else 1447))) else (if q < 14511103 then (if q < 14510953 then 17 else 23) else (if q < 14515447 then 97 else (if q < 14516191 then 359 else 191)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 15285463 then (if q < 14570581 then (if q < 14546431 then (if q < 14546327 then 1873 else 23) else (if q < 14548991 then 41 else (if q < 14569663 then 17 else 17))) else (if q < 14991733 then (if q < 14903641 then 17 else 197) else (if q < 15021493 then 101 else (if q < 15166831 then 3527 else 43)))) else (if q < 15634207 then (if q < 15295471 then (if q < 15285497 then 149 else 41) else (if q < 15295487 then 73 else (if q < 15632647 then 43 else 157))) else (if q < 15638143 then (if q < 15636493 then 19 else 31) else (if q < 15758521 then 61 else (if q < 15759871 then 71 else 541)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 17674751 then (if q < 16775071 then (if q < 15988831 then (if q < 15982591 then 107 else 19) else (if q < 15990661 then 29 else (if q < 16646143 then 223 else 113))) else (if q < 16777087 then (if q < 16775167 then 1447 else 1531) else (if q < 17573243 then 71 else (if q < 17674367 then 167 else 107)))) else (if q < 17931071 then (if q < 17683321 then (if q < 17675761 then 653 else 29) else (if q < 17683327 then 89 else (if q < 17685407 then 47 else 31))) else (if q < 17942767 then (if q < 17942293 then 83 else 17) else (if q < 17942783 then 47 else (if q < 18342943 then 19 else 149)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 19296887 then (if q < 18822151 then (if q < 18665887 then (if q < 18489343 then 311 else 109) else (if q < 18713983 then 157 else (if q < 18812831 then 1229 else 19))) else (if q < 19246321 then (if q < 18825203 then 1571 else 1373) else (if q < 19246327 then 1571 else (if q < 19246333 then 37 else 1259)))) else (if q < 19477463 then (if q < 19448623 then (if q < 19447583 then 17 else 19) else (if q < 19448831 then 1381 else (if q < 19476811 then 571 else 53))) else (if q < 20221447 then (if q < 19478783 then 787 else 131) else (if q < 20260831 then 3547 else (if q < 20260861 then 179 else 23)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 21754783 then (if q < 20443483 then (if q < 20380663 then (if q < 20380567 then 1061 else 41) else (if q < 20434937 then 67 else (if q < 20434943 then 19 else 691))) else (if q < 20443903 then (if q < 20443487 then 1021 else 19) else (if q < 20444657 then 3299 else (if q < 20745733 then 3499 else 1061)))) else (if q < 21774331 then (if q < 21766631 then (if q < 21764023 then 79 else 3187) else (if q < 21773183 then 419 else (if q < 21774287 then 19 else 101))) else (if q < 21798883 then (if q < 21798527 then 17 else 101) else (if q < 22461367 then 37 else (if q < 22462387 then 1847 else 97)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 23634943 then (if q < 23566303 then (if q < 23454911 then (if q < 23382223 then 2179 else 467) else (if q < 23456137 then 19 else (if q < 23565823 then 191 else 23))) else (if q < 23615071 then (if q < 23579011 then 1423 else 53) else (if q < 23615461 then 2797 else (if q < 23627887 then 19 else 19)))) else (if q < 23640031 then (if q < 23639423 then (if q < 23639227 then 313 else 751) else (if q < 23639711 then 23 else (if q < 23639773 then 439 else 97))) else (if q < 23640823 then (if q < 23640703 then 743 else 53) else (if q < 23642111 then 3371 else (if q < 23745697 then 4049 else 97)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 23972303 then (if q < 23907973 then (if q < 23786591 then (if q < 23785067 then 53 else 67) else (if q < 23798783 then 2423 else (if q < 23907607 then 223 else 223))) else (if q < 23931871 then (if q < 23909923 then 107 else 19) else (if q < 23936767 then 1231 else (if q < 23972293 then 23 else 571)))) else (if q < 24903937 then (if q < 23973881 then (if q < 23973791 then 47 else 17) else (if q < 23985343 then 31 else (if q < 23985407 then 23 else 29))) else (if q < 25095691 then (if q < 24948733 then 47 else 941) else (if q < 25160671 then 23 else (if q < 25161151 then 2531 else 2027)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 25781761 then (if q < 25165747 then (if q < 25162727 then (if q < 25162723 then 31 else 227) else (if q < 25162751 then 113 else (if q < 25165631 then 787 else 233))) else (if q < 25728421 then (if q < 25165823 then 19 else 19) else (if q < 25729183 then 23 else (if q < 25768807 then 1777 else 19)))) else (if q < 25956103 then (if q < 25930111 then (if q < 25782013 then 59 else 17) else (if q < 25931263 then 73 else (if q < 25931767 then 47 else 619))) else (if q < 25984183 then (if q < 25971607 then 103 else 191) else (if q < 27259543 then 109 else (if q < 27259621 then 53 else 4007)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 28865831 then (if q < 27733567 then (if q < 27661783 then (if q < 27657373 then 59 else 89) else (if q < 27726847 then 103 else (if q < 27733127 then 17 else 31))) else (if q < 28795471 then (if q < 27733631 then 2203 else 269) else (if q < 28832767 then 23 else (if q < 28838143 then 4073 else 19)))) else (if q < 28869887 then (if q < 28866583 then (if q < 28866337 then 71 else 41) else (if q < 28867577 then 41 else (if q < 28867583 then 43 else 3391))) else (if q < 28870507 then (if q < 28870063 then 269 else 17) else (if q < 28870591 then 61 else (if q < 29021911 then 103 else 19)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 30568927 then (if q < 29095903 then (if q < 29065207 then (if q < 29057023 then 17 else 19) else (if q < 29092831 then 2267 else (if q < 29093887 then 17 else 41))) else (if q < 29980693 then (if q < 29097983 then 29 else 877) else (if q < 30044221 then 29 else (if q < 30351983 then 1523 else 3257)))) else (if q < 30590431 then (if q < 30572543 then (if q < 30571007 then 173 else 151) else (if q < 30577663 then 23 else (if q < 30590143 then 127 else 59))) else (if q < 31271341 then (if q < 31265887 then 73 else 19) else (if q < 31271551 then 3733 else (if q < 31272733 then 17 else 37)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 33550207 then (if q < 31522807 then (if q < 31519231 then (if q < 31518973 then 31 else 1571) else (if q < 31520767 then 467 else (if q < 31522681 then 29 else 29))) else (if q < 31977541 then (if q < 31913983 then 101 else 139) else (if q < 31981561 then 79 else (if q < 33288223 then 467 else 887)))) else (if q < 35366647 then (if q < 33554431 then (if q < 33550303 then 761 else 29) else (if q < 35146487 then 31 else (if q < 35349311 then 2459 else 43))) else (if q < 36667093 then (if q < 35885543 then 17 else 23) else (if q < 36689791 then 19 else (if q < 36957301 then 17 else 31)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 38488063 then (if q < 37642771 then (if q < 37356271 then (if q < 37335967 then 71 else 59) else (if q < 37404671 then 31 else (if q < 37625647 then 5897 else 5077))) else (if q < 37649407 then (if q < 37643537 then 521 else 29) else (if q < 37650047 then 17 else (if q < 37650407 then 67 else 73)))) else (if q < 38797237 then (if q < 38492647 then (if q < 38490103 then 257 else 41) else (if q < 38494207 then 61 else (if q < 38792353 then 211 else 151))) else (if q < 38890591 then (if q < 38851363 then 73 else 3209) else (if q < 38895071 then 41 else (if q < 38895151 then 19 else 257)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 40574923 then (if q < 40521727 then (if q < 40442887 then (if q < 38957411 then 31 else 29) else (if q < 40444927 then 19 else (if q < 40469311 then 157 else 3779))) else (if q < 40550591 then (if q < 40523983 then 17 else 1979) else (if q < 40560383 then 43 else (if q < 40574767 then 19 else 17)))) else (if q < 40889413 then (if q < 40869887 then (if q < 40787941 then 109 else 101) else (if q < 40886143 then 17 else (if q < 40889237 then 29 else 157))) else (if q < 40894411 then (if q < 40889423 then 1019 else 23) else (if q < 40894463 then 709 else (if q < 41466553 then 3121 else 17)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 43533263 then (if q < 43193207 then (if q < 43186313 then (if q < 41486063 then 23 else 19) else (if q < 43191937 then 373 else (if q < 43193203 then 1721 else 397))) else (if q < 43208447 then (if q < 43208383 then 163 else 41) else (if q < 43528063 then 1327 else (if q < 43532287 then 47 else 19)))) else (if q < 43590727 then (if q < 43546303 then (if q < 43533311 then 29 else 17) else (if q < 43546367 then 1283 else (if q < 43548671 then 17 else 79))) else (if q < 43597823 then (if q < 43597811 then 23 else 23) else (if q < 46763203 then 3061 else (if q < 46794973 then 149 else 37)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 47278267 then (if q < 47161033 then (if q < 46909823 then (if q < 46886621 then 1559 else 463) else (if q < 46912783 then 53 else (if q < 47132671 then 101 else 563))) else (if q < 47217133 then (if q < 47189287 then 149 else 887) else (if q < 47217661 then 29 else (if q < 47255807 then 37 else 53)))) else (if q < 47281141 then (if q < 47278831 then (if q < 47278271 then 37 else 23) else (if q < 47279423 then 1493 else (if q < 47280031 then 1123 else 97))) else (if q < 47282173 then (if q < 47281151 then 53 else 73) else (if q < 47283967 then 73 else (if q < 47284031 then 61 else 383)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 47847391 then (if q < 47597503 then (if q < 47500031 then (if q < 47499523 then 2239 else 227) else (if q < 47573177 then 53 else (if q < 47597323 then 23 else 29))) else (if q < 47816191 then (if q < 47597567 then 37 else 239) else (if q < 47822911 then 1303 else (if q < 47845891 then 23 else 1129)))) else (if q < 47939971 then (if q < 47865343 then (if q < 47863807 then 593 else 193) else (if q < 47865847 then 59 else (if q < 47870951 then 941 else 137))) else (if q < 47944607 then (if q < 47944591 then 389 else 751) else (if q < 47944703 then 17 else (if q < 47947583 then 41 else 19)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 50321407 then (if q < 49929283 then (if q < 49775617 then (if q < 47966251 then 59 else 71) else (if q < 49808383 then 3947 else (if q < 49897213 then 83 else 1499))) else (if q < 50167807 then (if q < 49938367 then 19 else 17) else (if q < 50194447 then 23 else (if q < 50200063 then 19 else 53)))) else (if q < 50325427 then (if q < 50323423 then (if q < 50322431 then 2213 else 17) else (if q < 50323453 then 4099 else (if q < 50325311 then 197 else 23))) else (if q < 50331251 then (if q < 50325503 then 61 else 1201) else (if q < 50331263 then 2707 else (if q < 50331503 then 97 else 53)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 54067423 then (if q < 51939967 then (if q < 50331647 then (if q < 50331583 then 19 else 1289) else (if q < 51860191 then 6563 else (if q < 51863551 then 103 else 23))) else (if q < 51940087 then (if q < 51939991 then 191 else 139) else (if q < 51968383 then 43 else (if q < 51969943 then 1087 else 29)))) else (if q < 54525847 then (if q < 54099967 then (if q < 54090061 then 59 else 211) else (if q < 54518983 then 17 else (if q < 54519217 then 17 else 29))) else (if q < 55028587 then (if q < 55025903 then 23 else 727) else (if q < 55032491 then 47 else (if q < 55314751 then 23 else 71)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 57739001 then (if q < 57731657 then (if q < 55467007 then (if q < 55466107 then 23 else 127) else (if q < 57611263 then 23 else (if q < 57675271 then 317 else 17))) else (if q < 57733183 then (if q < 57731711 then 173 else 17) else (if q < 57738971 then 2081 else (if q < 57738983 then 29 else 47)))) else (if q < 58062847 then (if q < 57739763 then (if q < 57739007 then 61 else 2671) else (if q < 57739771 then 31 else (if q < 58061791 then 239 else 31))) else (if q < 58106953 then (if q < 58064767 then 41 else 31) else (if q < 58123333 then 61 else (if q < 58130431 then 1721 else 719)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 58279483 then (if q < 58188863 then (if q < 58185311 then (if q < 58185163 then 79 else 19) else (if q < 58185727 then 7001 else (if q < 58187263 then 5233 else 23))) else (if q < 58195523 then (if q < 58191871 then 4289 else 383) else (if q < 58195967 then 41 else (if q < 58278907 then 197 else 17)))) else (if q < 61180927 then (if q < 61137623 then (if q < 60084511 then 47 else 17) else (if q < 61145023 then 101 else (if q < 61148671 then 103 else 41))) else (if q < 61181327 then (if q < 61181321 then 211 else 31) else (if q < 62505517 then 4703 else (if q < 62530591 then 31 else 3539)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 63832063 then (if q < 63034087 then (if q < 62545213 then (if q < 62542903 then 2113 else 31) else (if q < 62546431 then 41 else (if q < 62549023 then 59 else 379))) else (if q < 63329311 then (if q < 63037951 then 43 else 41) else (if q < 63430657 then 31 else (if q < 63430903 then 2143 else 71)))) else (if q < 63963013 then (if q < 63951421 then (if q < 63930367 then 47 else 3109) else (if q < 63955327 then 97 else (if q < 63961087 then 5821 else 19))) else (if q < 66576193 then (if q < 63963127 then 31 else 619) else (if q < 67096573 then 61 else (if q < 67100287 then 397 else 29)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 71771071 then (if q < 70846463 then (if q < 70145147 then (if q < 67387163 then 17 else 7547) else (if q < 70733077 then 23 else (if q < 70733287 then 41 else 6521))) else (if q < 71724271 then (if q < 71163941 then 17 else 29) else (if q < 71734367 then 71 else (if q < 71770403 then 19 else 311)))) else (if q < 73914751 then (if q < 71771087 then (if q < 71771081 then 4457 else 59) else (if q < 73367863 then 3851 else (if q < 73378567 then 383 else 107))) else (if q < 74663527 then (if q < 73943833 then 3637 else 173) else (if q < 74663803 then 67 else (if q < 74671903 then 53 else 1823)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 76986367 then (if q < 75259903 then (if q < 75246463 then (if q < 74809087 then 61 else 23) else (if q < 75251647 then 4973 else (if q < 75258907 then 19 else 103))) else (if q < 76975543 then (if q < 75288607 then 79 else 3271) else (if q < 76979017 then 211 else (if q < 76980223 then 41 else 31)))) else (if q < 77790133 then (if q < 77204971 then (if q < 77097127 then 163 else 23) else (if q < 77594401 then 67 else (if q < 77594623 then 29 else 61))) else (if q < 77795177 then (if q < 77790287 then 2203 else 3089) else (if q < 77795183 then 19 else (if q < 77795303 then 4793 else 4603)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 81521023 then (if q < 81043447 then (if q < 77909947 then (if q < 77908217 then 41 else 43) else (if q < 77910143 then 23 else (if q < 81043231 then 1171 else 8521))) else (if q < 81101183 then (if q < 81101171 then 71 else 6113) else (if q < 81122143 then 53 else (if q < 81149527 then 131 else 1439)))) else (if q < 81778831 then (if q < 81738751 then (if q < 81729797 then 83 else 1453) else (if q < 81739751 then 977 else (if q < 81772183 then 971 else 37))) else (if q < 81788303 then (if q < 81778847 then 19 else 7723) else (if q < 81788771 then 503 else (if q < 82972121 then 479 else 17)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 87097343 then (if q < 87058963 then (if q < 86384383 then (if q < 86384117 then 4099 else 53) else (if q < 86514431 then 31 else (if q < 87056383 then 23 else 67))) else (if q < 87066367 then (if q < 87064063 then 173 else 421) else (if q < 87066527 then 17 else (if q < 87066607 then 811 else 19)))) else (if q < 87195643 then (if q < 87195551 then (if q < 87179681 then 23 else 3767) else (if q < 87195623 then 3989 else (if q < 87195631 then 101 else 199))) else (if q < 89846167 then (if q < 89845471 then 37 else 19) else (if q < 90083381 then 167 else (if q < 90126401 then 271 else 17)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 94264831 then (if q < 93818201 then (if q < 93773243 then (if q < 93723967 then 19 else 431) else (if q < 93813121 then 59 else (if q < 93813953 then 103 else 59))) else (if q < 93819647 then (if q < 93819631 then 59 else 67) else (if q < 93825887 then 61 else (if q < 93829627 then 1933 else 23)))) else (if q < 94511551 then (if q < 94435273 then (if q < 94265491 then 31 else 139) else (if q < 94461847 then 811 else (if q < 94461943 then 53 else 23))) else (if q < 94556921 then (if q < 94551703 then 17 else 79) else (if q < 94556927 then 307 else (if q < 94557487 then 1423 else 29)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 95694847 then (if q < 95000063 then (if q < 94568191 then (if q < 94568063 then 61 else 439) else (if q < 94568447 then 1879 else (if q < 94941103 then 2143 else 2383))) else (if q < 95146367 then (if q < 95140271 then 17 else 29) else (if q < 95162623 then 173 else (if q < 95192087 then 61 else 1009)))) else (if q < 95889407 then (if q < 95730563 then (if q < 95727487 then 89 else 53) else (if q < 95731711 then 149 else (if q < 95741903 then 127 else 37))) else (if q < 95895167 then (if q < 95895103 then 419 else 3929) else (if q < 95909887 then 5431 else (if q < 95929081 then 157 else 19)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 100401151 then (if q < 95944703 then (if q < 95941631 then (if q < 95941501 then 43 else 53) else (if q < 95943971 then 1429 else (if q < 95944447 then 17 else 17))) else (if q < 99874783 then (if q < 99864671 then 73 else 31) else (if q < 99876863 then 1597 else (if q < 100333567 then 19 else 23)))) else (if q < 100651007 then (if q < 100650463 then (if q < 100642687 then 131 else 23) else (if q < 100650863 then 4451 else (if q < 100650911 then 17 else 5821))) else (if q < 100663007 then (if q < 100662503 then 6761 else 41) else (if q < 100663103 then 19 else (if q < 103059433 then 17 else 43)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 108167167 then (if q < 103877623 then (if q < 103128061 then (if q < 103124761 then 17 else 19) else (if q < 103720447 then 43 else (if q < 103726591 then 41 else 29))) else (if q < 103880191 then (if q < 103879807 then 29 else 1373) else (if q < 103921063 then 449 else (if q < 108134911 then 83 else 89)))) else (if q < 110067343 then (if q < 110051803 then (if q < 109038463 then 709 else 29) else (if q < 110051807 then 23 else (if q < 110066447 then 73 else 59))) else (if q < 110932511 then (if q < 110932363 then 149 else 8647) else (if q < 115177291 then 29 else (if q < 115463423 then 3257 else 61)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 116129791 then (if q < 115479527 then (if q < 115477931 then (if q < 115465351 then 113 else 3529) else (if q < 115478003 then 107 else (if q < 115479523 then 139 else 179))) else (if q < 116088757 then (if q < 116088703 then 23 else 8069) else (if q < 116123647 then 1181 else (if q < 116125663 then 97 else 19)))) else (if q < 116371327 then (if q < 116246671 then (if q < 116206813 then 37 else 59) else (if q < 116260831 then 149 else (if q < 116370623 then 2411 else 199))) else (if q < 116377061 then (if q < 116375551 then 37 else 19) else (if q < 116377727 then 887 else (if q < 116391787 then 67 else 47)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 122297311 then (if q < 120176887 then (if q < 116564653 then (if q < 116557823 then 31 else 67) else (if q < 120107461 then 47 else (if q < 120108511 then 5741 else 311))) else (if q < 122275501 then (if q < 122275247 then 3673 else 47) else (if q < 122284031 then 31 else (if q < 122290367 then 23 else 17)))) else (if q < 125085271 then (if q < 122362637 then (if q < 122361727 then 67 else 47) else (if q < 122362651 then 53 else (if q < 125017687 then 17 else 157))) else (if q < 125091697 then (if q < 125086207 then 37 else 89) else (if q < 125092837 then 41 else (if q < 125097031 then 23 else 61)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 127845127 then (if q < 126090751 then (if q < 126076927 then (if q < 125102821 then 29 else 19) else (if q < 126083071 then 41 else (if q < 126090301 then 3673 else 23))) else (if q < 126926593 then (if q < 126666751 then 17 else 29) else (if q < 127663153 then 19 else (if q < 127837321 then 349 else 47)))) else (if q < 133152133 then (if q < 127902847 then (if q < 127860703 then 97 else 23) else (if q < 127910533 then 29 else (if q < 127926247 then 17 else 43))) else (if q < 134193151 then (if q < 133168897 then 19 else 109) else (if q < 134200831 then 1381 else (if q < 134216671 then 41 else 229)))))

private def factor63 (q : ℕ) : ℕ :=
  (if q < 142327883 then (if q < 141398237 then (if q < 134774327 then (if q < 134217463 then 31 else 19) else (if q < 140270951 then 457 else (if q < 141397231 then 23 else 31))) else (if q < 141467177 then (if q < 141466207 then 3907 else 37) else (if q < 141475603 then 443 else (if q < 141692927 then 53 else 29)))) else (if q < 146753311 then (if q < 143542163 then (if q < 143540807 then 59 else 29) else (if q < 143542207 then 73 else (if q < 143542271 then 19 else 17))) else (if q < 147607423 then (if q < 146759167 then 29 else 107) else (if q < 147912703 then 283 else (if q < 149327071 then 229 else 151)))))

private def factor64 (q : ℕ) : ℕ :=
  (if q < 150601727 then (if q < 150582577 then (if q < 149686531 then (if q < 149425151 then 31 else 367) else (if q < 150493183 then 41 else (if q < 150571087 then 79 else 23))) else (if q < 150597631 then (if q < 150583343 then 953 else 11311) else (if q < 150601631 then 257 else (if q < 150601721 then 23 else 71)))) else (if q < 153972703 then (if q < 153948637 then (if q < 153941653 then 29 else 127) else (if q < 153951103 then 23 else (if q < 153970573 then 829 else 43))) else (if q < 154409917 then (if q < 154375103 then 3701 else 23) else (if q < 155170153 then 37 else (if q < 155188063 then 61 else 157)))))

private def factor65 (q : ℕ) : ℕ :=
  (if q < 163151767 then (if q < 155909701 then (if q < 155816447 then (if q < 155580563 then 67 else 29) else (if q < 155819711 then 31 else (if q < 155820283 then 47 else 17))) else (if q < 162086653 then (if q < 161771551 then 43 else 8293) else (if q < 162202267 then 17 else (if q < 162299903 then 10369 else 1063)))) else (if q < 163557263 then (if q < 163547897 then (if q < 163452943 then 29 else 17) else (if q < 163547903 then 7253 else (if q < 163556951 then 8737 else 2153))) else (if q < 163576603 then (if q < 163576591 then 19 else 47) else (if q < 163576607 then 53 else (if q < 163577647 then 199 else 8747)))))

private def factor66 (q : ℕ) : ℕ :=
  (if q < 187027933 then (if q < 174133247 then (if q < 172670083 then (if q < 165944243 then 17 else 12841) else (if q < 172765937 then 37 else (if q < 174133207 then 47 else 23))) else (if q < 174391103 then (if q < 174185371 then 2069 else 23) else (if q < 174391247 then 47 else (if q < 179925121 then 1637 else 4751)))) else (if q < 187636403 then (if q < 187517851 then (if q < 187447927 then 37 else 151) else (if q < 187546487 then 12289 else (if q < 187627907 then 12953 else 19))) else (if q < 187640213 then (if q < 187638463 then 1093 else 139) else (if q < 187642753 then 89 else (if q < 187647071 then 17 else 17)))))

private def factor67 (q : ℕ) : ℕ :=
  (if q < 189115327 then (if q < 188625967 then (if q < 187659257 then (if q < 187658501 then 179 else 9749) else (if q < 188597503 then 19 else (if q < 188621371 then 1279 else 12329))) else (if q < 189023143 then (if q < 188870551 then 23 else 5827) else (if q < 189023231 then 47 else (if q < 189113843 then 103 else 23)))) else (if q < 190291973 then (if q < 189124567 then (if q < 189117661 then 17 else 23) else (if q < 189136127 then 421 else (if q < 190000127 then 19 else 2357))) else (if q < 190390027 then (if q < 190383667 then 19 else 19) else (if q < 190390271 then 503 else (if q < 191264767 then 37 else 79)))))

private def factor68 (q : ℕ) : ℕ :=
  (if q < 191865983 then (if q < 191752081 then (if q < 191387743 then (if q < 191383567 then 337 else 1229) else (if q < 191389567 then 223 else (if q < 191496191 then 31 else 4219))) else (if q < 191791051 then (if q < 191767691 then 23 else 29) else (if q < 191823871 then 43 else (if q < 191858167 then 41 else 673)))) else (if q < 191889163 then (if q < 191883247 then (if q < 191883007 then 179 else 659) else (if q < 191889023 then 61 else (if q < 191889041 then 23 else 73))) else (if q < 199099423 then (if q < 191889407 then 31 else 67) else (if q < 199491583 then 19 else (if q < 199717151 then 17 else 19)))))

private def factor69 (q : ℕ) : ℕ :=
  (if q < 201289727 then (if q < 200671231 then (if q < 199752703 then (if q < 199752197 then 547 else 97) else (if q < 199753727 then 17 else (if q < 200667127 then 109 else 12823))) else (if q < 201269251 then (if q < 200765533 then 67 else 19) else (if q < 201285631 then 23 else (if q < 201289721 then 47 else 23)))) else (if q < 201326207 then (if q < 201300863 then (if q < 201293821 then 31 else 17) else (if q < 201300991 then 3089 else (if q < 201301823 then 19 else 1319))) else (if q < 205833217 then (if q < 201326591 then 29 else 1223) else (if q < 206136493 then 43 else (if q < 207440383 then 2099 else 12919)))))

private def factor70 (q : ℕ) : ℕ :=
  (if q < 216399871 then (if q < 207759967 then (if q < 207453943 then (if q < 207453823 then 113 else 1451) else (if q < 207454207 then 7069 else (if q < 207755263 then 59 else 277))) else (if q < 207773641 then (if q < 207760351 then 79 else 47) else (if q < 216269791 then 4919 else (if q < 216360247 then 29 else 73)))) else (if q < 218077183 then (if q < 218063863 then (if q < 217932823 then 31 else 313) else (if q < 218076871 then 2503 else (if q < 218076973 then 1307 else 3229))) else (if q < 220103591 then (if q < 219440251 then 14639 else 223) else (if q < 221259007 then 29 else (if q < 221743811 then 263 else 1103)))))

private def factor71 (q : ℕ) : ℕ :=
  (if q < 230955863 then (if q < 230704897 then (if q < 230363521 then (if q < 221869051 then 149 else 79) else (if q < 230363773 then 1879 else (if q < 230701087 then 89 else 131))) else (if q < 230940623 then (if q < 230927581 then 19 else 863) else (if q < 230944927 then 409 else (if q < 230948737 then 83 else 10369)))) else (if q < 230965243 then (if q < 230956031 then (if q < 230955887 then 17 else 19) else (if q < 230959103 then 59 else (if q < 230960437 then 29 else 29))) else (if q < 232177663 then (if q < 230965247 then 103 else 17) else (if q < 232247167 then 19 else (if q < 232251391 then 29 else 1709)))))

private def factor72 (q : ℕ) : ℕ :=
  (if q < 233129311 then (if q < 232745833 then (if q < 232521727 then (if q < 232517503 then 2311 else 1931) else (if q < 232741247 then 37 else (if q < 232742911 then 379 else 23))) else (if q < 232755233 then (if q < 232745983 then 47 else 523) else (if q < 232767487 then 47 else (if q < 232783427 then 10223 else 3529)))) else (if q < 240222943 then (if q < 240211021 then (if q < 238477303 then 23 else 19) else (if q < 240213697 then 5323 else (if q < 240222343 then 4099 else 97))) else (if q < 244551007 then (if q < 240338047 then 3919 else 1801) else (if q < 244567423 then 3671 else (if q < 244568047 then 17 else 43)))))

private def factor73 (q : ℕ) : ℕ :=
  (if q < 250212343 then (if q < 244725311 then (if q < 244719583 then (if q < 244594687 then 67 else 6551) else (if q < 244723711 then 683 else (if q < 244725287 then 41 else 29))) else (if q < 250183903 then (if q < 250061983 then 719 else 19) else (if q < 250202341 then 23 else (if q < 250205623 then 761 else 19)))) else (if q < 252181471 then (if q < 252151807 then (if q < 252030901 then 7741 else 71) else (if q < 252157951 then 643 else (if q < 252165631 then 449 else 43))) else (if q < 253317247 then (if q < 252182527 then 19 else 13331) else (if q < 253722631 then 137 else (if q < 253837183 then 31 else 17)))))

private def factor74 (q : ℕ) : ℕ :=
  (if q < 280541893 then (if q < 255852031 then (if q < 255805687 then (if q < 255674647 then 17 else 23) else (if q < 255819847 then 71 else (if q < 255821311 then 4861 else 491))) else (if q < 266336263 then (if q < 266305537 then 9013 else 41) else (if q < 266337541 then 17 else (if q < 268401151 then 131 else 17)))) else (if q < 282789823 then (if q < 280722577 then (if q < 280541903 then 139 else 9199) else (if q < 280722823 then 31 else (if q < 281171903 then 191 else 163))) else (if q < 282932863 then (if q < 282932057 then 97 else 47) else (if q < 282933247 then 103 else (if q < 284654791 then 2161 else 1811)))))

private def factor75 (q : ℕ) : ℕ :=
  (if q < 293508937 then (if q < 287075351 then (if q < 286897151 then (if q < 286897147 then 29 else 23) else (if q < 286937471 then 17 else (if q < 286950427 then 263 else 53))) else (if q < 287084327 then (if q < 287083777 then 19 else 17) else (if q < 287084543 then 2011 else (if q < 293506501 then 29 else 73)))) else (if q < 295658413 then (if q < 293514271 then (if q < 293510521 then 47 else 23) else (if q < 293517823 then 13451 else (if q < 293518207 then 911 else 131))) else (if q < 295829503 then (if q < 295820023 then 71 else 151) else (if q < 298654207 then 89 else (if q < 298844173 then 79 else 17)))))

private def factor76 (q : ℕ) : ℕ :=
  (if q < 301203437 then (if q < 301147537 then (if q < 301006751 then (if q < 301006591 then 773 else 397) else (if q < 301006843 then 43 else (if q < 301006847 then 71 else 47))) else (if q < 301200343 then (if q < 301154431 then 17 else 509) else (if q < 301203257 then 461 else (if q < 301203263 then 19 else 17)))) else (if q < 307941343 then (if q < 307916071 then (if q < 301203443 then 59 else 17047) else (if q < 307941181 then 19 else (if q < 307941247 then 23 else 17))) else (if q < 308750207 then (if q < 307953661 then 29 else 10771) else (if q < 308819887 then 307 else (if q < 310321663 then 2029 else 29)))))

private def factor77 (q : ℕ) : ℕ :=
  (if q < 323536561 then (if q < 311622917 then (if q < 310829011 then (if q < 310820863 then 23 else 1283) else (if q < 311161343 then 431 else (if q < 311180711 then 1217 else 2351))) else (if q < 311639947 then (if q < 311639423 then 37 else 29) else (if q < 311640557 then 53 else (if q < 311660287 then 10993 else 19)))) else (if q < 324404543 then (if q < 323559931 then (if q < 323543167 then 23 else 17) else (if q < 324173053 then 29 else (if q < 324173791 then 47 else 16433))) else (if q < 324540371 then (if q < 324404687 then 733 else 67) else (if q < 324560183 then 101 else (if q < 324598117 then 821 else 31)))))

private def factor78 (q : ℕ) : ℕ :=
  (if q < 327114527 then (if q < 326892583 then (if q < 326104321 then (if q < 326090623 then 3181 else 97) else (if q < 326300383 then 691 else (if q < 326303743 then 43 else 3517))) else (if q < 326959007 then (if q < 326919191 then 23 else 61) else (if q < 327095807 then 23 else (if q < 327113903 then 53 else 61)))) else (if q < 331752191 then (if q < 327153187 then (if q < 327153137 then 17 else 31) else (if q < 327153191 then 61 else (if q < 327155711 then 19 else 211))) else (if q < 345382291 then (if q < 331933507 then 3943 else 29) else (if q < 345504007 then 53 else (if q < 345505021 then 41 else 1877)))))

private def factor79 (q : ℕ) : ℕ :=
  (if q < 348782143 then (if q < 348209737 then (if q < 345733183 then (if q < 345545663 then 1861 else 41) else (if q < 346055953 then 73 else (if q < 348014893 then 23 else 307))) else (if q < 348266431 then (if q < 348257023 then 5119 else 19) else (if q < 348370751 then 31 else (if q < 348738241 then 59 else 2791)))) else (if q < 375252487 then (if q < 348782527 then (if q < 348782207 then 23 else 4357) else (if q < 348782591 then 9901 else (if q < 359673463 then 17 else 113))) else (if q < 375281443 then (if q < 375280427 then 5507 else 313) else (if q < 375298207 then 17 else (if q < 375318511 then 1997 else 97)))))

private def factor80 (q : ℕ) : ℕ :=
  (if q < 378046463 then (if q < 377245807 then (if q < 377060863 then (if q < 377059327 then 3407 else 223) else (if q < 377061967 then 839 else (if q < 377241211 then 4177 else 2999))) else (if q < 377736703 then (if q < 377250403 then 101 else 191) else (if q < 377741311 then 59 else (if q < 377847703 then 829 else 23)))) else (if q < 378227701 then (if q < 378207223 then (if q < 378187651 then 61 else 4027) else (if q < 378226171 then 31 else (if q < 378227687 then 853 else 3449))) else (if q < 378230623 then (if q < 378227711 then 59 else 109) else (if q < 378235327 then 43 else (if q < 378235391 then 1181 else 23)))))

private def factor81 (q : ℕ) : ℕ :=
  (if q < 382581763 then (if q < 380585423 then (if q < 378273767 then (if q < 378272767 then 19 else 19) else (if q < 379594363 then 29 else (if q < 380583947 then 797 else 17))) else (if q < 380768351 then (if q < 380767843 then 79 else 139) else (if q < 380779781 then 919 else (if q < 380780537 then 149 else 89)))) else (if q < 383504167 then (if q < 382909951 then (if q < 382779391 then 809 else 1873) else (if q < 382989461 then 89 else (if q < 382992383 then 14821 else 31))) else (if q < 383556857 then (if q < 383556703 then 409 else 17) else (if q < 383556863 then 19 else (if q < 383557631 then 4621 else 349)))))

private def factor82 (q : ℕ) : ℕ :=
  (if q < 383778767 then (if q < 383777717 then (if q < 383716327 then (if q < 383700727 then 17 else 17) else (if q < 383730013 then 907 else (if q < 383766007 then 137 else 17))) else (if q < 383777791 then (if q < 383777773 then 53 else 109) else (if q < 383778047 then 71 else (if q < 383778763 then 31 else 37)))) else (if q < 399245311 then (if q < 398463007 then (if q < 383778803 then 601 else 83) else (if q < 398980123 then 857 else (if q < 399179743 then 17 else 23))) else (if q < 399442177 then (if q < 399434303 then 31 else 17597) else (if q < 399442423 then 6329 else (if q < 399458687 then 3673 else 23)))))

private def factor83 (q : ℕ) : ℕ :=
  (if q < 402603583 then (if q < 401604583 then (if q < 399506941 then (if q < 399506693 then 53 else 233) else (if q < 401339401 then 23 else (if q < 401531071 then 7019 else 29))) else (if q < 402513931 then (if q < 401604607 then 17 else 127) else (if q < 402578431 then 157 else (if q < 402602491 then 31 else 1321)))) else (if q < 402653183 then (if q < 402652031 then (if q < 402604031 then 71 else 103) else (if q < 402652387 then 967 else (if q < 402652391 then 43 else 2551))) else (if q < 411666943 then (if q < 411666181 then 47 else 37) else (if q < 412176031 then 181 else (if q < 412264351 then 23 else 23)))))

private def factor84 (q : ℕ) : ℕ :=
  (if q < 415520767 then (if q < 414900223 then (if q < 412508191 then (if q < 412499047 then 7211 else 163) else (if q < 414881503 then 1091 else (if q < 414881581 then 181 else 359))) else (if q < 414908287 then (if q < 414906367 then 61 else 3823) else (if q < 415497223 then 67 else (if q < 415519231 then 2377 else 1069)))) else (if q < 435945343 then (if q < 432539647 then (if q < 415545727 then 37 else 29) else (if q < 432668671 then 227 else (if q < 432746911 then 191 else 79))) else (if q < 436127743 then (if q < 435945463 then 31 else 79) else (if q < 436153951 then 409 else (if q < 440265767 then 277 else 101)))))

private def factor85 (q : ℕ) : ℕ :=
  (if q < 461856767 then (if q < 461401921 then (if q < 443487623 then (if q < 442584157 then 509 else 19) else (if q < 443730047 then 53 else (if q < 443738111 then 19 else 103))) else (if q < 461845913 then (if q < 461410303 then 2551 else 1361) else (if q < 461853311 then 149 else (if q < 461855311 then 19 else 239)))) else (if q < 461912063 then (if q < 461897983 then (if q < 461879293 then 23 else 47) else (if q < 461911721 then 23 else (if q < 461911871 then 2749 else 71))) else (if q < 464298643 then (if q < 461918111 then 43 else 20107) else (if q < 464350591 then 541 else (if q < 464460691 then 59 else 251)))))

private def factor86 (q : ℕ) : ℕ :=
  (if q < 479691103 then (if q < 465510467 then (if q < 465473023 then (if q < 465039907 then 373 else 7757) else (if q < 465485311 then 283 else (if q < 465502207 then 137 else 79))) else (if q < 465526783 then (if q < 465510911 then 233 else 31) else (if q < 476672221 then 31 else (if q < 479582407 then 37 else 23)))) else (if q < 489160081 then (if q < 480444703 then (if q < 480429847 then 41 else 31) else (if q < 480445453 then 151 else (if q < 480445813 then 1543 else 29))) else (if q < 489189247 then (if q < 489160703 then 29 else 17) else (if q < 489446911 then 37 else (if q < 489450607 then 7001 else 59)))))

private def factor87 (q : ℕ) : ℕ :=
  (if q < 504332287 then (if q < 500424703 then (if q < 500366791 then (if q < 500123671 then 523 else 107) else (if q < 500388127 then 43 else (if q < 500411287 then 29 else 107))) else (if q < 504239941 then (if q < 504061951 then 199 else 17) else (if q < 504254341 then 17 else (if q < 504328183 then 211 else 29)))) else (if q < 511380511 then (if q < 506634241 then (if q < 504363007 then 79 else 389) else (if q < 507674623 then 83 else (if q < 511349287 then 19 else 37))) else (if q < 511640671 then (if q < 511439041 then 1429 else 29) else (if q < 511701061 then 353 else (if q < 511705087 then 53 else 29)))))

private def factor88 (q : ℕ) : ℕ :=
  (if q < 574153471 then (if q < 562343807 then (if q < 536870911 then (if q < 536803327 then 19 else 5197) else (if q < 539097311 then 233 else (if q < 561083807 then 733 else 173))) else (if q < 566771087 then (if q < 565865983 then 5813 else 541) else (if q < 573794303 then 487 else (if q < 574149937 then 41 else 41)))) else (if q < 574272211 then (if q < 574168631 then (if q < 574163231 then 149 else 79) else (if q < 574168703 then 193 else (if q < 574169087 then 379 else 53))) else (if q < 587021047 then (if q < 587021023 then 23 else 47) else (if q < 587021053 then 139 else (if q < 591586783 then 31 else 103)))))

private def factor89 (q : ℕ) : ℕ :=
  (if q < 602013497 then (if q < 597308407 then (if q < 597268807 then (if q < 591658933 then 421 else 3917) else (if q < 597307903 then 23 else (if q < 597308287 then 17 else 18691))) else (if q < 597310463 then (if q < 597310457 then 2531 else 3571) else (if q < 597697543 then 43 else (if q < 597700351 then 17 else 277)))) else (if q < 615809023 then (if q < 602390527 then (if q < 602284351 then 2371 else 977) else (if q < 602400703 then 53 else (if q < 602406911 then 53 else 31))) else (if q < 615882367 then (if q < 615841663 then 16699 else 1289) else (if q < 615890941 then 29 else (if q < 617460791 then 23 else 17)))))

private def factor90 (q : ℕ) : ℕ :=
  (if q < 623281151 then (if q < 623265743 then (if q < 621656491 then (if q < 621640483 then 79 else 41) else (if q < 622362623 then 127 else (if q < 623257981 then 53 else 7523))) else (if q < 623265791 then (if q < 623265781 then 53 else 17) else (if q < 623281051 then 293 else (if q < 623281081 then 157 else 17)))) else (if q < 648801343 then (if q < 647306293 then (if q < 647073127 then 89 else 1031) else (if q < 647508991 then 83 else (if q < 648347647 then 37 else 71))) else (if q < 648809087 then (if q < 648809071 then 41 else 131) else (if q < 648809467 then 4903 else (if q < 648809471 then 37 else 17)))))

private def factor91 (q : ℕ) : ℕ :=
  (if q < 654178303 then (if q < 652600831 then (if q < 649196287 then (if q < 649080743 then 211 else 43) else (if q < 652181503 then 677 else (if q < 652213027 then 31 else 211))) else (if q < 653838377 then (if q < 652607071 then 71 else 31) else (if q < 653910013 then 17 else (if q < 653918203 then 47 else 263)))) else (if q < 654309547 then (if q < 654227807 then (if q < 654191591 then 19 else 251) else (if q < 654231551 then 821 else (if q < 654306383 then 7489 else 137))) else (if q < 654311417 then (if q < 654310171 then 163 else 47) else (if q < 663461807 then 19 else (if q < 663504377 then 6133 else 19)))))

private def factor92 (q : ℕ) : ℕ :=
  (if q < 696532547 then (if q < 696410431 then (if q < 691072531 then (if q < 691012351 then 59 else 31) else (if q < 691091327 then 73 else (if q < 692114693 then 17 else 17))) else (if q < 696449023 then (if q < 696419623 then 661 else 617) else (if q < 696516607 then 103 else (if q < 696532223 then 107 else 71)))) else (if q < 697559861 then (if q < 696741823 then (if q < 696532831 then 4813 else 31) else (if q < 697435681 then 41 else (if q < 697480031 then 37 else 20641))) else (if q < 748214911 then (if q < 721011211 then 17 else 59) else (if q < 749791711 then 11731 else (if q < 750071407 then 2113 else 283)))))

private def factor93 (q : ℕ) : ℕ :=
  (if q < 754490083 then (if q < 750607103 then (if q < 750550187 then (if q < 750185951 then 307 else 3259) else (if q < 750551707 then 17 else (if q < 750607097 then 317 else 43))) else (if q < 750635023 then (if q < 750634007 then 17 else 19) else (if q < 750636547 then 31 else (if q < 754008313 then 17 else 73)))) else (if q < 756452287 then (if q < 755482591 then (if q < 755028607 then 43 else 2423) else (if q < 755681887 then 4099 else (if q < 755694781 then 5081 else 31))) else (if q < 756460031 then (if q < 756455423 then 15217 else 1367) else (if q < 756470647 then 15013 else (if q < 756470773 then 179 else 31)))))

private def factor94 (q : ℕ) : ℕ :=
  (if q < 761155333 then (if q < 760168987 then (if q < 756544511 then (if q < 756498271 then 41 else 61) else (if q < 759951743 then 5813 else (if q < 760000511 then 151 else 5153))) else (if q < 760671487 then (if q < 760671481 then 41 else 263) else (if q < 761061373 then 79 else (if q < 761120651 then 5867 else 17)))) else (if q < 765557251 then (if q < 761534671 then (if q < 761300863 then 19 else 37) else (if q < 761536703 then 2683 else (if q < 761559563 then 83 else 61))) else (if q < 765680701 then (if q < 765558271 then 43 else 1237) else (if q < 765820927 then 37 else (if q < 765842117 then 43 else 4073)))))

private def factor95 (q : ℕ) : ℕ :=
  (if q < 767401471 then (if q < 767070767 then (if q < 765978923 then (if q < 765853567 then 1283 else 331) else (if q < 765984767 then 4297 else (if q < 767008327 then 37 else 29))) else (if q < 767115263 then (if q < 767113727 then 103 else 1129) else (if q < 767161337 then 103 else (if q < 767163391 then 79 else 79)))) else (if q < 767557607 then (if q < 767461003 then (if q < 767459543 then 17 else 17) else (if q < 767556077 then 617 else (if q < 767557487 then 13007 else 9403))) else (if q < 798490591 then (if q < 796934143 then 53 else 17) else (if q < 798868591 then 31 else (if q < 798868607 then 23 else 17)))))

private def factor96 (q : ℕ) : ℕ :=
  (if q < 805175263 then (if q < 803201023 then (if q < 803106571 then (if q < 798998527 then 2819 else 929) else (if q < 803108101 then 17 else (if q < 803111167 then 17 else 151))) else (if q < 803207683 then (if q < 803203087 then 17 else 31) else (if q < 804995101 then 83 else (if q < 805158911 then 17 else 109)))) else (if q < 805304063 then (if q < 805206847 then (if q < 805204991 then 5059 else 53) else (if q < 805206911 then 1201 else (if q < 805300031 then 7681 else 3037))) else (if q < 805305343 then (if q < 805304783 then 47 else 113) else (if q < 805306367 then 211 else (if q < 823317631 then 15683 else 5939)))))

private def factor97 (q : ℕ) : ℕ :=
  (if q < 831514423 then (if q < 831039871 then (if q < 829763071 then (if q < 829664887 then 19 else 19) else (if q < 829763167 then 53 else (if q < 829816831 then 29 else 71))) else (if q < 831094573 then (if q < 831094567 then 109 else 257) else (if q < 831094783 then 107 else (if q < 831494143 then 163 else 8693)))) else (if q < 865231711 then (if q < 865078783 then (if q < 831520741 then 19 else 29) else (if q < 865079041 then 23 else (if q < 865079167 then 487 else 823))) else (if q < 865440991 then (if q < 865288183 then 17 else 43) else (if q < 865492807 then 157 else (if q < 871784503 then 19 else 67)))))

private def factor98 (q : ℕ) : ℕ :=
  (if q < 921778183 then (if q < 880531583 then (if q < 872412733 then (if q < 872307487 then 271 else 229) else (if q < 872415223 then 157 else (if q < 877761007 then 547 else 283))) else (if q < 887476207 then (if q < 887460071 then 191 else 173) else (if q < 921454087 then 331 else (if q < 921747457 then 4703 else 89)))) else (if q < 923823443 then (if q < 923691827 then (if q < 922819591 then 503 else 1289) else (if q < 923710327 then 197 else (if q < 923779711 then 19 else 17))) else (if q < 923824127 then (if q < 923823743 then 53 else 137) else (if q < 923836223 then 167 else (if q < 923860991 then 887 else 3691)))))

private def factor99 (q : ℕ) : ℕ :=
  (if q < 931128383 then (if q < 930962623 then (if q < 929817673 then (if q < 929036287 then 41 else 79) else (if q < 929916607 then 127 else (if q < 929969827 then 71 else 61))) else (if q < 931020491 then (if q < 930971647 then 79 else 173) else (if q < 931020787 then 61 else (if q < 931128161 then 307 else 349)))) else (if q < 978320383 then (if q < 960890911 then (if q < 931135483 then 19 else 11471) else (if q < 961352191 then 31 else (if q < 978310687 then 31 else 47))) else (if q < 978322937 then (if q < 978321391 then 179 else 21881) else (if q < 978365803 then 5569 else (if q < 978901103 then 19 else 277)))))

private def factor100 (q : ℕ) : ℕ :=
  (if q < 1008492301 then (if q < 1000822783 then (if q < 1000747807 then (if q < 1000489471 then 41 else 43) else (if q < 1000809367 then 919 else (if q < 1000809463 then 79 else 229))) else (if q < 1000849153 then (if q < 1000845343 then 271 else 5387) else (if q < 1008123607 then 389 else (if q < 1008460273 then 29 else 59)))) else (if q < 1014894337 then (if q < 1008662527 then (if q < 1008607231 then 47 else 5009) else (if q < 1008730111 then 18353 else (if q < 1014829567 then 31 else 29))) else (if q < 1021313023 then (if q < 1015414783 then 31 else 2137) else (if q < 1022885881 then 19 else (if q < 1022885887 then 19 else 7417)))))

private def factor101 (q : ℕ) : ℕ :=
  (if q < 1078125437 then (if q < 1073545183 then (if q < 1023285247 then (if q < 1023283783 then 19 else 2423) else (if q < 1023402361 then 2797 else (if q < 1023408103 then 9007 else 97))) else (if q < 1073610751 then (if q < 1073604607 then 1483 else 43) else (if q < 1073733613 then 19 else (if q < 1073733631 then 29 else 8941)))) else (if q < 1147588591 then (if q < 1131728231 then (if q < 1131152641 then 23 else 37) else (if q < 1133405051 then 547 else (if q < 1147588241 then 43 else 619))) else (if q < 1148337257 then (if q < 1148306911 then 3067 else 59) else (if q < 1148337403 then 19 else (if q < 1173425047 then 17 else 19)))))

private def factor102 (q : ℕ) : ℕ :=
  (if q < 1204617727 then (if q < 1203943423 then (if q < 1183101343 then (if q < 1174072831 then 1223 else 47) else (if q < 1194616831 then 47 else (if q < 1195368703 then 1543 else 137))) else (if q < 1204026973 then (if q < 1204026367 then 211 else 457) else (if q < 1204158463 then 22441 else (if q < 1204567171 then 53 else 29)))) else (if q < 1231589101 then (if q < 1204666751 then (if q < 1204666747 then 19 else 19) else (if q < 1204813823 then 6449 else (if q < 1231556341 then 41 else 22937))) else (if q < 1235000831 then (if q < 1231805257 then 19 else 317) else (if q < 1241511541 then 101 else (if q < 1241513983 then 67 else 29)))))

private def factor103 (q : ℕ) : ℕ :=
  (if q < 1297618943 then (if q < 1246559807 then (if q < 1246531217 then (if q < 1246491671 then 23 else 7537) else (if q < 1246531487 then 4513 else (if q < 1246531567 then 41 else 139))) else (if q < 1246562231 then (if q < 1246562111 then 571 else 17) else (if q < 1296693247 then 673 else (if q < 1296695167 then 19 else 2311)))) else (if q < 1304424811 then (if q < 1298399231 then (if q < 1297932287 then 2297 else 37) else (if q < 1304268067 then 67 else (if q < 1304417287 then 17 else 31))) else (if q < 1307826437 then (if q < 1305214117 then 8783 else 17) else (if q < 1307836391 then 23 else (if q < 1308383183 then 73 else 197)))))

private def factor104 (q : ℕ) : ℕ :=
  (if q < 1327008751 then (if q < 1308612751 then (if q < 1308458111 then (if q < 1308456031 then 43 else 409) else (if q < 1308463103 then 27191 else (if q < 1308612551 then 163 else 227))) else (if q < 1308619933 then (if q < 1308612863 then 7393 else 101) else (if q < 1308620273 then 101 else (if q < 1308620351 then 29 else 23)))) else (if q < 1393064447 then (if q < 1382145887 then (if q < 1382020063 then 149 else 353) else (if q < 1392819331 then 29 else (if q < 1393064443 then 109 else 47))) else (if q < 1395128593 then (if q < 1395119723 then 83 else 59) else (if q < 1437538681 then 43 else (if q < 1437592831 then 2699 else 27509)))))

private def factor105 (q : ℕ) : ℕ :=
  (if q < 1501213583 then (if q < 1501103423 then (if q < 1499583487 then (if q < 1441334777 then 43 else 59) else (if q < 1500331991 then 41 else (if q < 1500371903 then 17 else 23))) else (if q < 1501121711 then (if q < 1501113343 then 29 else 269) else (if q < 1501192831 then 31 else (if q < 1501213577 then 19 else 17)))) else (if q < 1510964383 then (if q < 1501274111 then (if q < 1501214207 then 607 else 101) else (if q < 1508242303 then 61 else (if q < 1509007711 then 397 else 25057))) else (if q < 1511389567 then (if q < 1511206681 then 193 else 4157) else (if q < 1511391103 then 71 else (if q < 1512827263 then 17 else 17)))))

private def factor106 (q : ℕ) : ℕ :=
  (if q < 1520001023 then (if q < 1513089023 then (if q < 1512910813 then (if q < 1512910807 then 137 else 8761) else (if q < 1512920053 then 23 else (if q < 1512920063 then 29 else 31))) else (if q < 1513095071 then (if q < 1513091071 then 71 else 347) else (if q < 1513095167 then 293 else (if q < 1519903487 then 271 else 1279)))) else (if q < 1523073407 then (if q < 1522074013 then (if q < 1521342967 then 23 else 43) else (if q < 1522244341 then 23 else (if q < 1522334773 then 89 else 73))) else (if q < 1531068541 then (if q < 1523122151 then 17167 else 73) else (if q < 1531116343 then 1621 else (if q < 1531116583 then 6761 else 5077)))))

private def factor107 (q : ℕ) : ℕ :=
  (if q < 1535111167 then (if q < 1534919083 then (if q < 1534328413 then (if q < 1534230527 then 47 else 6547) else (if q < 1534328447 then 19 else (if q < 1534328827 then 2467 else 23))) else (if q < 1535066107 then (if q < 1534926163 then 83 else 53) else (if q < 1535103551 then 19 else (if q < 1535110903 then 1091 else 36947)))) else (if q < 1593852031 then (if q < 1592827393 then (if q < 1535112167 then 37 else 47) else (if q < 1592827903 then 17 else (if q < 1593673723 then 17 else 3271))) else (if q < 1595728723 then (if q < 1593867271 then 19 else 23) else (if q < 1596688831 then 15439 else (if q < 1596710911 then 127 else 1777)))))

private def factor108 (q : ℕ) : ℕ :=
  (if q < 1605337021 then (if q < 1597834687 then (if q < 1597801987 then (if q < 1597737191 then 67 else 151) else (if q < 1597826623 then 8849 else (if q < 1597833227 then 20521 else 151))) else (if q < 1598017583 then (if q < 1597834751 then 157 else 37) else (if q < 1598026267 then 307 else (if q < 1598027791 then 53 else 43)))) else (if q < 1606418431 then (if q < 1605369343 then (if q < 1605337087 then 29 else 53) else (if q < 1606216207 then 461 else (if q < 1606406167 then 1319 else 19))) else (if q < 1610350591 then (if q < 1610317823 then 29 else 1663) else (if q < 1610406911 then 839 else (if q < 1610407933 then 163 else 31)))))

private def factor109 (q : ℕ) : ℕ :=
  (if q < 1649093983 then (if q < 1610600447 then (if q < 1610414591 then (if q < 1610414587 then 31 else 137) else (if q < 1610600423 then 3929 else (if q < 1610600443 then 71 else 31))) else (if q < 1610608127 then (if q < 1610607871 then 1823 else 43) else (if q < 1610609551 then 349 else (if q < 1646664727 then 197 else 17)))) else (if q < 1659621001 then (if q < 1650032767 then (if q < 1650032743 then 163 else 181) else (if q < 1659329761 then 17 else (if q < 1659527167 then 17 else 79))) else (if q < 1662078973 then (if q < 1659630463 then 41 else 2897) else (if q < 1662079717 then 71 else (if q < 1662182911 then 89 else 181)))))

private def factor110 (q : ℕ) : ℕ :=
  (if q < 1770298003 then (if q < 1761053627 then (if q < 1731195673 then (if q < 1731185767 then 19 else 863) else (if q < 1744825471 then 7529 else (if q < 1744830463 then 23 else 229))) else (if q < 1761063167 then (if q < 1761062801 then 19 else 137) else (if q < 1769343073 then 17 else (if q < 1769345023 then 31 else 17)))) else (if q < 1847646887 then (if q < 1774920143 then (if q < 1774615903 then 43 else 19) else (if q < 1843556383 then 23 else (if q < 1847589901 then 431 else 43))) else (if q < 1847672447 then (if q < 1847648063 then 17 else 157) else (if q < 1847672831 then 29 else (if q < 1847721971 then 41 else 2579)))))

private def factor111 (q : ℕ) : ℕ :=
  (if q < 1864921451 then (if q < 1860173311 then (if q < 1859415433 then (if q < 1857638161 then 71 else 17) else (if q < 1859833207 then 31 else (if q < 1859936107 then 83 else 431))) else (if q < 1862043647 then (if q < 1861941247 then 379 else 61) else (if q < 1862256323 then 53 else (if q < 1862266831 then 5749 else 1783)))) else (if q < 1956402101 then (if q < 1918329631 then (if q < 1864928111 then 227 else 97) else (if q < 1921672567 then 31 else (if q < 1921779703 then 20369 else 283))) else (if q < 1956627887 then (if q < 1956403963 then 13567 else 89) else (if q < 1956637217 then 61 else (if q < 1956640327 then 24179 else 37)))))

private def factor112 (q : ℕ) : ℕ :=
  (if q < 2017206271 then (if q < 2001618103 then (if q < 2001332293 then (if q < 2000494687 then 283 else 137) else (if q < 2001552001 then 17 else (if q < 2001617461 then 17 else 61))) else (if q < 2016682033 then (if q < 2001618943 then 1013 else 31) else (if q < 2016968221 then 4483 else (if q < 2017017367 then 31 else 29)))) else (if q < 2029655071 then (if q < 2017255423 then (if q < 2017230847 then 89 else 23) else (if q < 2017329151 then 149 else (if q < 2026668031 then 857 else 227))) else (if q < 2030814073 then (if q < 2029789183 then 701 else 353) else (if q < 2042622151 then 19219 else (if q < 2045397181 then 19 else 71)))))

private def factor113 (q : ℕ) : ℕ :=
  (if q < 2130702367 then (if q < 2046445567 then (if q < 2045640703 then (if q < 2045522047 then 19603 else 29) else (if q < 2045767873 then 89 else (if q < 2045771263 then 307 else 659))) else (if q < 2046804247 then (if q < 2046568543 then 17 else 23) else (if q < 2046819967 then 23 else (if q < 2046820081 then 47 else 41)))) else (if q < 2244335167 then (if q < 2147213311 then (if q < 2147090431 then 61 else 7247) else (if q < 2147466751 then 71 else (if q < 2147479423 then 31 else 17))) else (if q < 2249374711 then (if q < 2245790143 then 3929 else 47) else (if q < 2249375231 then 27407 else (if q < 2263333903 then 89 else 19)))))

private def factor114 (q : ℕ) : ℕ :=
  (if q < 2389075231 then (if q < 2296613623 then (if q < 2267086847 then (if q < 2266810103 then 19 else 23) else (if q < 2295176483 then 15271 else (if q < 2296599751 then 853 else 17))) else (if q < 2296676351 then (if q < 2296675327 then 17 else 23) else (if q < 2348084191 then 167 else (if q < 2366603263 then 23 else 191)))) else (if q < 2390802431 then (if q < 2389241093 then (if q < 2389233631 then 179 else 41) else (if q < 2390801407 then 41 else (if q < 2390802367 then 19 else 23))) else (if q < 2408579071 then (if q < 2408053951 then 3457 else 173) else (if q < 2409324311 then 41 else (if q < 2409333491 then 1031 else 883)))))

private def factor115 (q : ℕ) : ℕ :=
  (if q < 2463529183 then (if q < 2409627547 then (if q < 2409620753 then (if q < 2409609263 then 19141 else 109) else (if q < 2409624583 then 199 else (if q < 2409626111 then 43 else 227))) else (if q < 2462785063 then (if q < 2409627551 then 281 else 31) else (if q < 2463217663 then 389 else (if q < 2463348373 then 631 else 2081)))) else (if q < 2483008357 then (if q < 2470001663 then (if q < 2463529213 then 379 else 151) else (if q < 2482715383 then 31 else (if q < 2482724863 then 31 else 17))) else (if q < 2492983343 then (if q < 2489290751 then 15601 else 47) else (if q < 2493031927 then 17 else (if q < 2493063127 then 659 else 23)))))

private def factor116 (q : ℕ) : ℕ :=
  (if q < 2608861183 then (if q < 2596322923 then (if q < 2593070971 then (if q < 2493124607 then 14753 else 26711) else (if q < 2595236351 then 2741 else (if q < 2595237871 then 37 else 613))) else (if q < 2608534891 then (if q < 2596785151 then 12659 else 509) else (if q < 2608538623 then 29 else (if q < 2608837183 then 109 else 40253)))) else (if q < 2615672783 then (if q < 2610428287 then (if q < 2610402943 then 89 else 113) else (if q < 2610429823 then 2887 else (if q < 2615343557 then 46771 else 37))) else (if q < 2616766367 then (if q < 2615672831 then 37 else 67) else (if q < 2616922621 then 29 else (if q < 2617225097 then 41 else 6689)))))

private def factor117 (q : ℕ) : ℕ :=
  (if q < 2654017511 then (if q < 2617240687 then (if q < 2617238201 then (if q < 2617225727 then 9431 else 29) else (if q < 2617239871 then 19 else (if q < 2617240547 then 647 else 37))) else (if q < 2617245691 then (if q < 2617245671 then 6569 else 137) else (if q < 2634708217 then 311 else (if q < 2654014613 then 157 else 503)))) else (if q < 2768461183 then (if q < 2764284031 then (if q < 2655459733 then 37 else 23) else (if q < 2764290127 then 17 else (if q < 2764365311 then 2711 else 223))) else (if q < 2784114313 then (if q < 2768461823 then 107 else 19) else (if q < 2786066431 then 2393 else (if q < 2787098623 then 373 else 23)))))

private def factor118 (q : ℕ) : ℕ :=
  (if q < 3002251297 then (if q < 2994871861 then (if q < 2875001167 then (if q < 2790257663 then 983 else 53) else (if q < 2875185637 then 457 else (if q < 2884044847 then 1109 else 11311))) else (if q < 3000663983 then (if q < 2999166721 then 17 else 139) else (if q < 3000743807 then 71 else (if q < 3002206783 then 67 else 17)))) else (if q < 3021930367 then (if q < 3002427151 then (if q < 3002384647 then 21803 else 37) else (if q < 3017941951 then 307 else (if q < 3018089023 then 6577 else 1607))) else (if q < 3022727551 then (if q < 3022413367 then 977 else 109) else (if q < 3022779127 then 17 else (if q < 3022782463 then 29 else 173)))))

private def factor119 (q : ℕ) : ℕ :=
  (if q < 3044245381 then (if q < 3026190137 then (if q < 3024371711 then (if q < 3024370823 then 23 else 223) else (if q < 3025821503 then 13043 else (if q < 3025846267 then 151 else 53))) else (if q < 3040002047 then (if q < 3026190143 then 1303 else 15541) else (if q < 3042685927 then 593 else (if q < 3044148031 then 42589 else 541)))) else (if q < 3046244303 then (if q < 3044683013 then (if q < 3044245471 then 97 else 17) else (if q < 3044683391 then 367 else (if q < 3046244297 then 17 else 17))) else (if q < 3060236287 then (if q < 3046244351 then 29 else 42689) else (if q < 3060470263 then 3877 else (if q < 3062137087 then 137 else 17)))))

private def factor120 (q : ℕ) : ℕ :=
  (if q < 3068454863 then (if q < 3063368471 then (if q < 3062233183 then (if q < 3062233087 then 829 else 23) else (if q < 3062235013 then 37 else (if q < 3063283711 then 11827 else 71))) else (if q < 3063414271 then (if q < 3063377983 then 29947 else 223) else (if q < 3063742463 then 3407 else (if q < 3063939071 then 347 else 43)))) else (if q < 3070132223 then (if q < 3069605887 then (if q < 3068454911 then 23 else 659) else (if q < 3069757451 then 21269 else (if q < 3069844031 then 149 else 457))) else (if q < 3070221743 then (if q < 3070206371 then 67 else 19) else (if q < 3070224383 then 17 else (if q < 3070224671 then 19 else 71)))))

private def factor121 (q : ℕ) : ℕ :=
  (if q < 3196053547 then (if q < 3193962367 then (if q < 3187704031 then (if q < 3070230131 then 53 else 73) else (if q < 3193377631 then 37 else (if q < 3193938127 then 17 else 181))) else (if q < 3195474383 then (if q < 3195466303 then 23 else 19) else (if q < 3195652231 then 1847 else (if q < 3195994111 then 17 else 269)))) else (if q < 3220701151 then (if q < 3196059583 then (if q < 3196053551 then 29 else 239) else (if q < 3212215813 then 53 else (if q < 3212432407 then 281 else 5167))) else (if q < 3220819933 then (if q < 3220813823 then 79 else 19) else (if q < 3220819967 then 73 else (if q < 3220827391 then 79 else 971)))))

private def factor122 (q : ℕ) : ℕ :=
  (if q < 3324084223 then (if q < 3293124223 then (if q < 3221200847 then (if q < 3221200841 then 29 else 691) else (if q < 3221218303 then 73 else (if q < 3221225471 then 227 else 431))) else (if q < 3318659527 then (if q < 3318649177 then 41 else 37) else (if q < 3319054327 then 229 else (if q < 3319267327 then 37 else 2113)))) else (if q < 3325558783 then (if q < 3324165631 then (if q < 3324157951 then 23 else 17) else (if q < 3324365797 then 101 else (if q < 3324378271 then 59 else 17))) else (if q < 3326082943 then (if q < 3326050303 then 523 else 1051) else (if q < 3326082967 then 19 else (if q < 3461955481 then 293 else 83)))))

private def factor123 (q : ℕ) : ℕ :=
  (if q < 3522126287 then (if q < 3489231583 then (if q < 3462397951 then (if q < 3462371431 then 59 else 31) else (if q < 3487124743 then 37 else (if q < 3489021847 then 41 else 4261))) else (if q < 3489654061 then (if q < 3489234943 then 23 else 89) else (if q < 3522125597 then 59 else (if q < 3522125603 then 157 else 17)))) else (if q < 3694593841 then (if q < 3549840383 then (if q < 3543140863 then 31 else 2017) else (if q < 3685722367 then 89 else (if q < 3694544701 then 181 else 241))) else (if q < 3694842421 then (if q < 3694789663 then 43 else 43) else (if q < 3694854143 then 42611 else (if q < 3695034367 then 2341 else 19)))))

private def factor124 (q : ℕ) : ℕ :=
  (if q < 3716145151 then (if q < 3695443967 then (if q < 3695345663 then (if q < 3695296511 then 23 else 17) else (if q < 3695425021 then 19 else (if q < 3695443943 then 29 else 83))) else (if q < 3714840253 then (if q < 3714804733 then 3877 else 1291) else (if q < 3714842401 then 163 else (if q < 3714842623 then 23 else 31)))) else (if q < 3724083743 then (if q < 3720337003 then (if q < 3720280063 then 67 else 43) else (if q < 3723886591 then 241 else (if q < 3724081967 then 56509 else 25703))) else (if q < 3724512647 then (if q < 3724275703 then 53 else 59) else (if q < 3729842903 then 59 else (if q < 3814366111 then 31 else 4481)))))

private def factor125 (q : ℕ) : ℕ :=
  (if q < 3913940983 then (if q < 3912803581 then (if q < 3843557503 then (if q < 3843376351 then 43 else 29) else (if q < 3845408767 then 7753 else (if q < 3912802337 then 18181 else 137))) else (if q < 3913278167 then (if q < 3913278163 then 61 else 10313) else (if q < 3913285631 then 23 else (if q < 3913291751 then 41 else 5087)))) else (if q < 4002909697 then (if q < 3915604981 then (if q < 3915604471 then 1237 else 113) else (if q < 4000991143 then 4507 else (if q < 4001957887 then 241 else 23))) else (if q < 4003237471 then (if q < 4002991231 then 79 else 19) else (if q < 4033788487 then 19 else (if q < 4034018353 then 4211 else 1607)))))

private def factor126 (q : ℕ) : ℕ :=
  (if q < 4093509631 then (if q < 4091027713 then (if q < 4061394943 then (if q < 4059318271 then 71 else 103) else (if q < 4084504063 then 3217 else (if q < 4085240407 then 61 else 19))) else (if q < 4091250193 then (if q < 4091040193 then 17 else 17449) else (if q < 4091543527 then 83 else (if q < 4092891013 then 17 else 79)))) else (if q < 4093640167 then (if q < 4093609447 then (if q < 4093608373 then 149 else 31) else (if q < 4093628983 then 239 else (if q < 4093632511 then 19 else 53281))) else (if q < 4093640701 then (if q < 4093640191 then 3833 else 101) else (if q < 4261380223 then 241 else (if q < 4261404481 then 23 else 3931)))))

private def factor127 (q : ℕ) : ℕ :=
  (if q < 4527452191 then (if q < 4312778443 then (if q < 4294443007 then (if q < 4294436863 then 37 else 21407) else (if q < 4294959103 then 33601 else (if q < 4294967293 then 59 else 9241))) else (if q < 4498750463 then (if q < 4488670463 then 10061 else 17) else (if q < 4524049883 then 113 else (if q < 4524193573 then 23 else 59)))) else (if q < 4593227263 then (if q < 4534173691 then (if q < 4534168703 then 179 else 59) else (if q < 4590854143 then 53 else (if q < 4591206847 then 37 else 17))) else (if q < 4696143007 then (if q < 4593348607 then 17 else 23) else (if q < 4696168447 then 11119 else (if q < 4733120383 then 29 else 47)))))

private def factor128 (q : ℕ) : ℕ :=
  (if q < 4818648623 then (if q < 4816105471 then (if q < 4781604703 then (if q < 4781598727 then 41 else 173) else (if q < 4781604727 then 31 else (if q < 4815751903 then 389 else 157))) else (if q < 4816570111 then (if q < 4816109567 then 31 else 41) else (if q < 4818225673 then 15581 else (if q < 4818268687 then 23197 else 131)))) else (if q < 4819241507 then (if q < 4819206143 then (if q < 4818660113 then 17 else 46307) else (if q < 4819218511 then 4253 else (if q < 4819218527 then 257 else 22469))) else (if q < 4819252223 then (if q < 4819252127 then 443 else 151) else (if q < 4819255003 then 1381 else (if q < 4926114133 then 29 else 47)))))

private def factor129 (q : ℕ) : ℕ :=
  (if q < 4966046167 then (if q < 4927127551 then (if q < 4927058431 then (if q < 4926628957 then 199 else 23) else (if q < 4927058911 then 113 else (if q < 4927059967 then 18517 else 419))) else (if q < 4939144807 then (if q < 4927258591 then 23 else 61) else (if q < 4965430783 then 61 else (if q < 4966016863 then 2683 else 17)))) else (if q < 4986239231 then (if q < 4978900991 then (if q < 4973532121 then 677 else 17) else (if q < 4985554183 then 137 else (if q < 4986063871 then 71 else 37))) else (if q < 4986248983 then (if q < 4986248447 then 41 else 631) else (if q < 5186741611 then 19 else (if q < 5186780671 then 29 else 12253)))))

private def factor130 (q : ℕ) : ℕ :=
  (if q < 5220856471 then (if q < 5217057343 then (if q < 5193557141 then (if q < 5190474251 then 193 else 73) else (if q < 5193557147 then 61 else (if q < 5193596921 then 19 else 29))) else (if q < 5217699247 then (if q < 5217072271 then 467 else 211) else (if q < 5217704221 then 23 else (if q < 5217719041 then 37 else 563)))) else (if q < 5231345653 then (if q < 5231339011 then (if q < 5231280127 then 61 else 19) else (if q < 5231344123 then 7901 else (if q < 5231344127 then 37 else 34589))) else (if q < 5233532771 then (if q < 5231345663 then 23 else 83) else (if q < 5233832447 then 89 else (if q < 5234450051 then 37 else 37)))))

private def factor131 (q : ℕ) : ℕ :=
  (if q < 5310919021 then (if q < 5234491391 then (if q < 5234481407 then (if q < 5234481401 then 1223 else 1097) else (if q < 5234484733 then 17 else (if q < 5234491343 then 947 else 37))) else (if q < 5308029227 then (if q < 5307694463 then 31 else 29) else (if q < 5308035023 then 1439 else (if q < 5308035071 then 1229 else 1801)))) else (if q < 5573932031 then (if q < 5536923631 then (if q < 5536247753 then 1559 else 41) else (if q < 5536923647 then 12841 else (if q < 5572263713 then 17 else 1021))) else (if q < 5580515323 then (if q < 5579808323 then 1831 else 17) else (if q < 5580515327 then 23 else (if q < 5580521467 then 19 else 43)))))

private def factor132 (q : ℕ) : ℕ :=
  (if q < 6040225537 then (if q < 6004033201 then (if q < 5985688867 then (if q < 5768089727 then 19 else 4909) else (if q < 5985719293 then 61 else (if q < 6001327951 then 66491 else 1049))) else (if q < 6004771327 then (if q < 6004486847 then 251 else 43) else (if q < 6004856831 then 571 else (if q < 6035932927 then 191 else 593)))) else (if q < 6051643391 then (if q < 6045558271 then (if q < 6045518803 then 127 else 70921) else (if q < 6048743423 then 67 else (if q < 6051315583 then 19 else 41))) else (if q < 6051766267 then (if q < 6051766207 then 17 else 43) else (if q < 6051766271 then 17 else (if q < 6051948031 then 97 else 17)))))

private def factor133 (q : ℕ) : ℕ :=
  (if q < 6120276583 then (if q < 6085371871 then (if q < 6052364287 then (if q < 6052052983 then 19 else 67) else (if q < 6076428283 then 157 else (if q < 6079613951 then 929 else 1039))) else (if q < 6092285503 then (if q < 6089366783 then 12479 else 43) else (if q < 6092293631 then 113 else (if q < 6092488607 then 31 else 23)))) else (if q < 6121308223 then (if q < 6120460327 then (if q < 6120276607 then 61 else 17) else (if q < 6120470623 then 127 else (if q < 6121270303 then 4297 else 419))) else (if q < 6127484911 then (if q < 6126736943 then 19 else 113) else (if q < 6127484927 then 401 else (if q < 6127860611 then 1301 else 47)))))

private def factor134 (q : ℕ) : ℕ :=
  (if q < 6140444671 then (if q < 6139688063 then (if q < 6137307523 then (if q < 6136066687 then 127 else 577) else (if q < 6137315263 then 79 else (if q < 6139688053 then 439 else 7069))) else (if q < 6140264447 then (if q < 6140264443 then 19 else 107) else (if q < 6140414171 then 19 else (if q < 6140414183 then 57809 else 97)))) else (if q < 6140460223 then (if q < 6140448767 then (if q < 6140448763 then 7351 else 41) else (if q < 6140459887 then 353 else (if q < 6140459903 then 863 else 937))) else (if q < 6140460863 then (if q < 6140460251 then 19 else 12791) else (if q < 6375472897 then 317 else (if q < 6383718511 then 29 else 173)))))

private def factor135 (q : ℕ) : ℕ :=
  (if q < 6425655343 then (if q < 6392069003 then (if q < 6391078783 then (if q < 6391076863 then 7741 else 1999) else (if q < 6391302431 then 29 else (if q < 6391338727 then 29 else 31))) else (if q < 6392107103 then (if q < 6392070527 then 17 else 101) else (if q < 6392111071 then 73 else (if q < 6424889311 then 131 else 19)))) else (if q < 6441658351 then (if q < 6441091081 then (if q < 6425673343 then 193 else 5179) else (if q < 6441132031 then 29 else (if q < 6441402367 then 19 else 29))) else (if q < 6441664511 then (if q < 6441658367 then 3109 else 47) else (if q < 6442400023 then 30431 else (if q < 6442400057 then 193 else 13789)))))

private def factor136 (q : ℕ) : ℕ :=
  (if q < 6648331903 then (if q < 6637319047 then (if q < 6442438271 then (if q < 6442438207 then 23 else 23) else (if q < 6442450943 then 59 else (if q < 6596392063 then 101 else 113))) else (if q < 6647955583 then (if q < 6638108671 then 23 else 29) else (if q < 6648307711 then 1693 else (if q < 6648318871 then 23 else 47)))) else (if q < 6923950591 then (if q < 6648756607 then (if q < 6648332287 then 311 else 83) else (if q < 6652147111 then 76963 else (if q < 6921038023 then 30949 else 677))) else (if q < 6974236183 then (if q < 6924743071 then 3691 else 653) else (if q < 6975125503 then 45757 else (if q < 6978043903 then 43 else 67)))))

private def factor137 (q : ℕ) : ℕ :=
  (if q < 7371444727 then (if q < 7044252343 then (if q < 6979308541 then (if q < 6979301887 then 3313 else 1367) else (if q < 7044214511 then 50647 else (if q < 7044250963 then 80567 else 23))) else (if q < 7371346687 then (if q < 7099680767 then 23 else 6577) else (if q < 7371369553 then 31 else (if q < 7371443203 then 29 else 2957)))) else (if q < 7390359607 then (if q < 7382564863 then (if q < 7371640813 then 211 else 73) else (if q < 7389161803 then 23 else (if q < 7390068703 then 163 else 31))) else (if q < 7390691303 then (if q < 7390689791 then 31 else 971) else (if q < 7390887787 then 211 else (if q < 7390887887 then 89 else 17)))))

private def factor138 (q : ℕ) : ℕ :=
  (if q < 7448551423 then (if q < 7439787007 then (if q < 7437683017 then (if q < 7431913471 then 283 else 43) else (if q < 7438576861 then 619 else (if q < 7438598143 then 2333 else 41))) else (if q < 7440695293 then (if q < 7440681103 then 17791 else 6959) else (if q < 7447568383 then 23 else (if q < 7447764991 then 23 else 17)))) else (if q < 7825576063 then (if q < 7686877567 then (if q < 7449027071 then 73 else 17) else (if q < 7687102993 then 6299 else (if q < 7690786303 then 17 else 487))) else (if q < 7825615871 then (if q < 7825608407 then 43 else 1429) else (if q < 7826511551 then 33329 else (if q < 7826548871 then 73 else 55661)))))

private def factor139 (q : ℕ) : ℕ :=
  (if q < 8067839071 then (if q < 8005868671 then (if q < 7831208831 then (if q < 7826583497 then 31 else 23) else (if q < 7831209983 then 17 else (if q < 8003915701 then 47 else 10891))) else (if q < 8006469847 then (if q < 8005941631 then 19 else 17) else (if q < 8006470783 then 107 else (if q < 8006580607 then 37799 else 43)))) else (if q < 8069300221 then (if q < 8068857343 then (if q < 8067872887 then 19 else 9413) else (if q < 8068923391 then 193 else (if q < 8068992901 then 433 else 409))) else (if q < 8105187751 then (if q < 8069808127 then 167 else 14561) else (if q < 8106672127 then 19 else (if q < 8118620287 then 281 else 31)))))

private def factor140 (q : ℕ) : ℕ :=
  (if q < 8186281981 then (if q < 8182041367 then (if q < 8123318143 then (if q < 8123318017 then 271 else 73) else (if q < 8169979903 then 37 else (if q < 8181532753 then 89 else 19))) else (if q < 8183087071 then (if q < 8183024671 then 17 else 19) else (if q < 8185782013 then 17 else (if q < 8186265601 then 17 else 31643)))) else (if q < 8187280351 then (if q < 8187257983 then (if q < 8187216991 then 1249 else 1523) else (if q < 8187279871 then 79 else (if q < 8187280327 then 71 else 31))) else (if q < 8521264897 then (if q < 8187281407 then 14303 else 103) else (if q < 8521265023 then 3079 else (if q < 8521773151 then 191 else 2267)))))

private def factor141 (q : ℕ) : ℕ :=
  (if q < 8978533301 then (if q < 8589866743 then (if q < 8558169827 then (if q < 8521785343 then 821 else 29) else (if q < 8588296201 then 29251 else (if q < 8588869633 then 61 else 1447))) else (if q < 8589868927 then (if q < 8589867007 then 17 else 43) else (if q < 8625003503 then 761 else (if q < 8625556991 then 5717 else 23)))) else (if q < 9108953221 then (if q < 9049241107 then (if q < 8983160503 then 229 else 75407) else (if q < 9053855743 then 331 else (if q < 9068347391 then 97 else 8171))) else (if q < 9186679363 then (if q < 9186455293 then 89 else 19) else (if q < 9186701311 then 29 else (if q < 9392285761 then 53 else 191)))))

private def factor142 (q : ℕ) : ℕ :=
  (if q < 9634288723 then (if q < 9563209727 then (if q < 9556967423 then (if q < 9392456701 then 31 else 17) else (if q < 9563203631 then 11783 else (if q < 9563209471 then 37 else 199))) else (if q < 9632216053 then (if q < 9632215807 then 97 else 41863) else (if q < 9632216063 then 449 else (if q < 9632219131 then 2239 else 55217)))) else (if q < 9637320227 then (if q < 9637297223 then (if q < 9634316287 then 647 else 29) else (if q < 9637297231 then 599 else (if q < 9637297247 then 313 else 18013))) else (if q < 9638412283 then (if q < 9638248447 then 28559 else 17) else (if q < 9638437007 then 19 else (if q < 9638489143 then 787 else 131)))))

private def factor143 (q : ℕ) : ℕ :=
  (if q < 9854442061 then (if q < 9854117887 then (if q < 9638510207 then (if q < 9638510191 then 229 else 109) else (if q < 9852944383 then 83 else (if q < 9853276711 then 53 else 2969))) else (if q < 9854124031 then (if q < 9854119927 then 173 else 83857) else (if q < 9854255071 then 223 else (if q < 9854441767 then 17 else 283)))) else (if q < 9932033431 then (if q < 9854517247 then (if q < 9854489053 then 73 else 103) else (if q < 9930292951 then 26489 else (if q < 9930885247 then 71 else 31))) else (if q < 9932083453 then (if q < 9932083423 then 1759 else 59) else (if q < 9932092927 then 53 else (if q < 9945449461 then 19 else 4943)))))

private def factor144 (q : ℕ) : ℕ :=
  (if q < 10387114291 then (if q < 10380951487 then (if q < 9972478463 then (if q < 9957801983 then 67763 else 7919) else (if q < 10374139903 then 53 else (if q < 10380945151 then 23 else 79))) else (if q < 10383458297 then (if q < 10383457663 then 11903 else 23) else (if q < 10385866451 then 5431 else (if q < 10385925887 then 463 else 131)))) else (if q < 10435408447 then (if q < 10387193647 then (if q < 10387174043 then 17 else 211) else (if q < 10434904063 then 17 else (if q < 10435338301 then 19 else 131))) else (if q < 10441719181 then (if q < 10441613311 then 53 else 431) else (if q < 10461283087 then 31 else (if q < 10462560223 then 1511 else 17)))))

private def factor145 (q : ℕ) : ℕ :=
  (if q < 10468962191 then (if q < 10467644927 then (if q < 10462691263 then (if q < 10462691101 then 29 else 101) else (if q < 10462691311 then 3041 else (if q < 10466852863 then 29 else 83))) else (if q < 10467664891 then (if q < 10467651583 then 127 else 2917) else (if q < 10467704831 then 59 else (if q < 10468900103 then 17 else 163)))) else (if q < 11057160511 then (if q < 10532456201 then (if q < 10468982767 then 43 else 19) else (if q < 11051152543 then 113 else (if q < 11056197631 then 1051 else 229))) else (if q < 11072495507 then (if q < 11071819613 then 2383 else 67) else (if q < 11144525311 then 271 else (if q < 11160957791 then 2347 else 281)))))

private def factor146 (q : ℕ) : ℕ :=
  (if q < 12064133023 then (if q < 12008066407 then (if q < 11500004671 then (if q < 11410893103 then 39241 else 2017) else (if q < 11500729993 then 17 else (if q < 11996667901 then 17 else 3499))) else (if q < 12009005191 then (if q < 12008079361 then 103 else 23) else (if q < 12009542527 then 4283 else (if q < 12009713663 then 34721 else 53)))) else (if q < 12097486831 then (if q < 12071742733 then (if q < 12064229713 then 29 else 631) else (if q < 12072061951 then 34919 else (if q < 12088915903 then 3631 else 97))) else (if q < 12103385087 then (if q < 12097486847 then 2129 else 23) else (if q < 12103532521 then 31 else (if q < 12103532527 then 59 else 5119)))))

private def factor147 (q : ℕ) : ℕ :=
  (if q < 12184587263 then (if q < 12159227903 then (if q < 12104105983 then (if q < 12103896037 then 43 else 26881) else (if q < 12144923893 then 73 else (if q < 12157781627 then 61 else 251))) else (if q < 12178672663 then (if q < 12160008191 then 419 else 71) else (if q < 12178733551 then 331 else (if q < 12180813823 then 3019 else 23)))) else (if q < 12253247263 then (if q < 12184977163 then (if q < 12184884077 then 46769 else 17209) else (if q < 12242665471 then 151 else (if q < 12248940541 then 79 else 3583))) else (if q < 12253512191 then (if q < 12253473887 then 23 else 43) else (if q < 12255659861 then 41 else (if q < 12255721223 then 467 else 12227)))))

private def factor148 (q : ℕ) : ℕ :=
  (if q < 12280888831 then (if q < 12276692683 then (if q < 12272283523 then (if q < 12272084233 then 23 else 63439) else (if q < 12273819647 then 61417 else (if q < 12275158933 then 17 else 109))) else (if q < 12279376063 then (if q < 12276727807 then 43 else 883) else (if q < 12279376127 then 17 else (if q < 12280828367 then 29 else 1381)))) else (if q < 12280922111 then (if q < 12280898687 then (if q < 12280897247 then 79 else 19) else (if q < 12280919743 then 28439 else (if q < 12280921727 then 19 else 607))) else (if q < 12750945541 then (if q < 12742619167 then 17 else 109) else (if q < 12750946303 then 10589 else (if q < 12781896703 then 19 else 47)))))

private def factor149 (q : ℕ) : ℕ :=
  (if q < 12842954623 then (if q < 12784140671 then (if q < 12782659723 then (if q < 12782149693 then 61 else 73) else (if q < 12782659727 then 1621 else (if q < 12782677471 then 53 else 383))) else (if q < 12784214207 then (if q < 12784199983 then 19 else 269) else (if q < 12784222207 then 113 else (if q < 12784238591 then 17 else 149)))) else (if q < 12851216383 then (if q < 12849729631 then (if q < 12842958847 then 17 else 547) else (if q < 12849760303 then 23 else (if q < 12849778687 then 37 else 53549))) else (if q < 12851346943 then (if q < 12851322943 then 97973 else 29) else (if q < 12880691521 then 569 else (if q < 12882280447 then 37273 else 8039)))))

private def factor150 (q : ℕ) : ℕ :=
  (if q < 12884800127 then (if q < 12883309567 then (if q < 12882804223 then (if q < 12882542591 then 59 else 17) else (if q < 12883259383 then 229 else (if q < 12883263487 then 367 else 55163))) else (if q < 12883329023 then (if q < 12883329013 then 163 else 101) else (if q < 12884800063 then 1237 else (if q < 12884800111 then 2837 else 293)))) else (if q < 12884862943 then (if q < 12884803367 then (if q < 12884800507 then 97 else 41) else (if q < 12884803391 then 6203 else (if q < 12884803583 then 47 else 19))) else (if q < 12884865023 then (if q < 12884865017 then 37 else 31) else (if q < 12884877311 then 84067 else (if q < 12884901881 then 23 else 109)))))

private def factor151 (q : ℕ) : ℕ :=
  (if q < 13303906303 then (if q < 13296631807 then (if q < 13199969527 then (if q < 13192784383 then 43189 else 23) else (if q < 13199969533 then 29 else (if q < 13274638207 then 1097 else 17))) else (if q < 13296662527 then (if q < 13296637951 then 1289 else 18587) else (if q < 13297463191 then 71 else (if q < 13297513183 then 227 else 46549)))) else (if q < 13841268733 then (if q < 13304331871 then (if q < 13304294197 then 397 else 17) else (if q < 13841266687 then 95527 else (if q < 13841268481 then 97 else 193))) else (if q < 13844611063 then (if q < 13844610943 then 73 else 17) else (if q < 13847821927 then 251 else (if q < 13849482841 then 19 else 31)))))

private def factor152 (q : ℕ) : ℕ :=
  (if q < 13958643583 then (if q < 13956087391 then (if q < 13948538887 then (if q < 13849591807 then 55793 else 17) else (if q < 13950228493 then 53 else (if q < 13950255103 then 41491 else 10939))) else (if q < 13958536183 then (if q < 13958533471 then 109 else 269) else (if q < 13958616247 then 167 else (if q < 13958617087 then 19 else 4519)))) else (if q < 14199361151 then (if q < 14088429023 then (if q < 14088429007 then 421 else 58321) else (if q < 14153851903 then 17 else (if q < 14162496961 then 97 else 18217))) else (if q < 14747959327 then (if q < 14742889471 then 241 else 29) else (if q < 14763327343 then 71 else (if q < 14765125663 then 6961 else 19)))))

private def factor153 (q : ℕ) : ℕ :=
  (if q < 14863818751 then (if q < 14781381613 then (if q < 14781184511 then (if q < 14780719231 then 73 else 863) else (if q < 14781186047 then 43 else (if q < 14781379583 then 8707 else 109))) else (if q < 14781382607 then (if q < 14781381631 then 101 else 113) else (if q < 14781775871 then 23 else (if q < 14859360727 then 293 else 31)))) else (if q < 14896327871 then (if q < 14877082783 then (if q < 14864082943 then 16927 else 2753) else (if q < 14878665727 then 19 else (if q < 14881273507 then 17 else 263))) else (if q < 15257464381 then (if q < 14898167807 then 49697 else 7237) else (if q < 15373397287 then 311 else (if q < 15651193687 then 19 else 47)))))

private def factor154 (q : ℕ) : ℕ :=
  (if q < 15662419963 then (if q < 15653162507 then (if q < 15653097743 then (if q < 15653023103 then 31 else 139) else (if q < 15653122621 then 181 else (if q < 15653126143 then 19 else 31))) else (if q < 15660241843 then (if q < 15654060031 then 101 else 233) else (if q < 15662417663 then 113 else (if q < 15662417887 then 23 else 92957)))) else (if q < 16012550143 then (if q < 16010983423 then (if q < 15662419967 then 23 else 19) else (if q < 16011574783 then 103 else (if q < 16012416031 then 313 else 829))) else (if q < 16129977727 then (if q < 16012941463 then 19 else 53) else (if q < 16137650173 then 59 else (if q < 16137723661 then 47 else 31)))))

private def factor155 (q : ℕ) : ℕ :=
  (if q < 16339835143 then (if q < 16238311423 then (if q < 16212303871 then (if q < 16138602433 then 709 else 61) else (if q < 16238248447 then 23 else (if q < 16238309407 then 2477 else 17))) else (if q < 16246603777 then (if q < 16246116343 then 113 else 35081) else (if q < 16246636543 then 62143 else (if q < 16337965183 then 10369 else 419)))) else (if q < 16366045441 then (if q < 16340883703 then (if q < 16339928641 then 113 else 17) else (if q < 16340976241 then 15017 else (if q < 16363034293 then 59 else 17))) else (if q < 16371564031 then (if q < 16366108663 then 70663 else 3109) else (if q < 16372039741 then 127 else (if q < 16372470271 then 59 else 42017)))))

private def factor156 (q : ℕ) : ℕ :=
  (if q < 17043554431 then (if q < 16374530047 then (if q < 16374437791 then (if q < 16374437641 then 23 else 4133) else (if q < 16374437887 then 17 else (if q < 16374529783 then 10267 else 19))) else (if q < 16374562807 then (if q < 16374531583 then 23 else 47) else (if q < 17043473143 then 10289 else (if q < 17043505663 then 193 else 251)))) else (if q < 17116339147 then (if q < 17045517343 then (if q < 17045516833 then 331 else 41) else (if q < 17045521153 then 131 else (if q < 17045602687 then 61 else 17))) else (if q < 17176722943 then (if q < 17176690693 then 751 else 263) else (if q < 17177640967 then 23 else (if q < 17177673727 then 67 else 73)))))

private def factor157 (q : ℕ) : ℕ :=
  (if q < 18109808767 then (if q < 17251113983 then (if q < 17179738111 then (if q < 17179737823 then 17 else 59) else (if q < 17179820023 then 61 else (if q < 17250007007 then 29 else 151))) else (if q < 17957070331 then (if q < 17954681663 then 131 else 129097) else (if q < 17995001347 then 1553 else (if q < 17995001803 then 17 else 41)))) else (if q < 18785135911 then (if q < 18372822527 then (if q < 18136694783 then 37 else 17) else (if q < 18784572031 then 37 else (if q < 18784673407 then 30313 else 98887))) else (if q < 19113928243 then (if q < 18930170953 then 269 else 19) else (if q < 19113928747 then 7561 else (if q < 19113928751 then 1747 else 1583)))))

private def factor158 (q : ℕ) : ℕ :=
  (if q < 19274646583 then (if q < 19264432111 then (if q < 19126418693 then (if q < 19126222351 then 19 else 17) else (if q < 19126418911 then 2689 else (if q < 19263094783 then 61 else 953))) else (if q < 19266480301 then (if q < 19264432127 then 2503 else 29) else (if q < 19266535423 then 19 else (if q < 19274143807 then 61 else 101)))) else (if q < 19705851181 then (if q < 19277020031 then (if q < 19274649643 then 31 else 59) else (if q < 19704512917 then 2087 else (if q < 19704901471 then 29741 else 1601))) else (if q < 19706515831 then (if q < 19706104381 then 3911 else 23) else (if q < 19706600413 then 71 else (if q < 19706937343 then 17 else 283)))))

private def factor159 (q : ℕ) : ℕ :=
  (if q < 20770583807 then (if q < 19760013311 then (if q < 19708883527 then (if q < 19708510207 then 31 else 281) else (if q < 19708884127 then 313 else (if q < 19708996903 then 743 else 17))) else (if q < 19943866751 then (if q < 19864166911 then 149 else 19) else (if q < 19944993791 then 67 else (if q < 20761903103 then 131 else 13003)))) else (if q < 20870816887 then (if q < 20774228591 then (if q < 20774228567 then 199 else 23) else (if q < 20774387287 then 8221 else (if q < 20774387687 then 14783 else 53))) else (if q < 20883438781 then (if q < 20870883343 then 17 else 929) else (if q < 20922798353 then 43 else (if q < 20925120511 then 122839 else 101)))))

private def factor160 (q : ℕ) : ℕ :=
  (if q < 20937918943 then (if q < 20935296511 then (if q < 20925382271 then (if q < 20925376501 then 23 else 6329) else (if q < 20934131087 then 19 else (if q < 20934131711 then 19 else 79))) else (if q < 20937800831 then (if q < 20935329791 then 27361 else 173) else (if q < 20937805771 then 17 else (if q < 20937905663 then 11831 else 29)))) else (if q < 21232140287 then (if q < 20937965567 then (if q < 20937925607 then 433 else 79) else (if q < 21066259321 then 23 else (if q < 21232116887 then 467 else 53))) else (if q < 22114921903 then (if q < 21243676021 then 683 else 89) else (if q < 22143639227 then 17 else (if q < 22288400383 then 349 else 269)))))

private def factor161 (q : ℕ) : ℕ :=
  (if q < 24017813503 then (if q < 22322043311 then (if q < 22295728093 then (if q < 22295728087 then 499 else 19) else (if q < 22319361023 then 173 else (if q < 22322043307 then 23 else 17))) else (if q < 22322085881 then (if q < 22322085871 then 40543 else 29) else (if q < 22322085887 then 4561 else (if q < 23060095931 then 67 else 88499)))) else (if q < 24179169403 then (if q < 24131796991 then (if q < 24017947391 then 17 else 113) else (if q < 24143534083 then 107 else (if q < 24144123391 then 163 else 29))) else (if q < 24207064831 then (if q < 24194973547 then 5153 else 181) else (if q < 24207065087 then 6203 else (if q < 24207792061 then 1531 else 19)))))

private def factor162 (q : ℕ) : ℕ :=
  (if q < 24497864701 then (if q < 24369954431 then (if q < 24361631743 then (if q < 24356970751 then 701 else 19) else (if q < 24369174527 then 29 else (if q < 24369954053 then 19 else 17))) else (if q < 24483512461 then (if q < 24481106431 then 1153 else 163) else (if q < 24497096671 then 19 else (if q < 24497861503 then 563 else 379)))) else (if q < 24511442447 then (if q < 24497881087 then (if q < 24497864983 then 269 else 37) else (if q < 24507024383 then 163 else (if q < 24509939711 then 167 else 37))) else (if q < 24549228541 then (if q < 24544266751 then 23 else 2767) else (if q < 24549255167 then 157 else (if q < 24550317871 then 31 else 673)))))

private def factor163 (q : ℕ) : ℕ :=
  (if q < 25485246463 then (if q < 24561770047 then (if q < 24561057727 then (if q < 24558752221 then 149 else 47) else (if q < 24561057791 then 37 else (if q < 24561656687 then 1279 else 19))) else (if q < 24561774583 then (if q < 24561773903 then 181 else 113) else (if q < 24561794623 then 11971 else (if q < 24561839551 then 33469 else 181)))) else (if q < 25563795007 then (if q < 25531659583 then (if q < 25501632223 then 2713 else 83) else (if q < 25547374591 then 19 else (if q < 25563794693 then 23 else 17))) else (if q < 25564831807 then (if q < 25564299391 then 36307 else 89) else (if q < 25565209727 then 457 else (if q < 25565319407 then 73877 else 257)))))

private def factor164 (q : ℕ) : ℕ :=
  (if q < 25685909503 then (if q < 25568404031 then (if q < 25568275253 then (if q < 25565356027 then 53 else 71) else (if q < 25568282111 then 229 else (if q < 25568344063 then 461 else 17))) else (if q < 25568477177 then (if q < 25568444287 then 3181 else 89899) else (if q < 25568477183 then 839 else (if q < 25685393407 then 23 else 104891)))) else (if q < 25702498687 then (if q < 25699459327 then (if q < 25699295263 then 107 else 103) else (if q < 25702236673 then 31 else (if q < 25702492687 then 23 else 19))) else (if q < 25702694911 then (if q < 25702498813 then 439 else 563) else (if q < 25765019647 then 29959 else (if q < 25765085183 then 17 else 39983)))))

private def factor165 (q : ℕ) : ℕ :=
  (if q < 25769601007 then (if q < 25766559487 then (if q < 25766510591 then (if q < 25766461463 then 17 else 1303) else (if q < 25766518783 then 31 else (if q < 25766526943 then 89 else 19))) else (if q < 25766633471 then (if q < 25766621183 then 7019 else 17) else (if q < 25766658031 then 181 else (if q < 25769600231 then 37 else 19)))) else (if q < 25769725951 then (if q < 25769606783 then (if q < 25769601023 then 139 else 4241) else (if q < 25769607103 then 37 else (if q < 25769607167 then 311 else 3259))) else (if q < 25769754623 then (if q < 25769754613 then 449 else 10667) else (if q < 26549193421 then 17 else (if q < 26552434687 then 107 else 431)))))

private def factor166 (q : ℕ) : ℕ :=
  (if q < 27917066917 then (if q < 27699130783 then (if q < 27679141873 then (if q < 26595026431 then 23 else 23) else (if q < 27682537471 then 23 else (if q < 27695802367 then 647 else 61))) else (if q < 27897064471 then (if q < 27699183583 then 257 else 73) else (if q < 27900297343 then 53 else (if q < 27913846783 then 89 else 283)))) else (if q < 28309489183 then (if q < 27917234167 then (if q < 27917207551 then 173 else 37) else (if q < 27917287423 then 33479 else (if q < 28177004783 then 19 else 43))) else (if q < 28309520383 then (if q < 28309489213 then 1871 else 509) else (if q < 28378239313 then 19 else (if q < 28398723071 then 59 else 31)))))

private def factor167 (q : ℕ) : ℕ :=
  (if q < 29718433663 then (if q < 29562759167 then (if q < 29496902143 then (if q < 29485778911 then 23 else 17) else (if q < 29524852303 then 1847 else (if q < 29560368427 then 7283 else 829))) else (if q < 29562763231 then (if q < 29562763063 then 19 else 1031) else (if q < 29562765307 then 89 else (if q < 29562765311 then 88657 else 607)))) else (if q < 29729161213 then (if q < 29718739807 then (if q < 29718437887 then 73 else 13967) else (if q < 29727653887 then 3691 else (if q < 29728169983 then 31 else 293))) else (if q < 29750732071 then (if q < 29750646943 then 17 else 37) else (if q < 29758977727 then 17 else (if q < 29759148031 then 59 else 19)))))

private def factor168 (q : ℕ) : ℕ :=
  (if q < 31306333991 then (if q < 30747510271 then (if q < 29792655743 then (if q < 29791059967 then 5903 else 281) else (if q < 29840551423 then 131 else (if q < 30746887693 then 31 else 19))) else (if q < 31305482743 then (if q < 31302418703 then 22369 else 149) else (if q < 31306046207 then 293 else (if q < 31306225343 then 67 else 839)))) else (if q < 32015662807 then (if q < 31318866661 then (if q < 31306334011 then 19 else 23) else (if q < 31324602367 then 17033 else (if q < 31324835263 then 50839 else 43))) else (if q < 32023277581 then (if q < 32015663101 then 151 else 152953) else (if q < 32023474687 then 113 else (if q < 32023766527 then 1663 else 167)))))

private def factor169 (q : ℕ) : ℕ :=
  (if q < 32476496641 then (if q < 32276156293 then (if q < 32259964327 then (if q < 32025903103 then 1361 else 59) else (if q < 32271630541 then 29 else (if q < 32276086783 then 173 else 23))) else (if q < 32420649661 then (if q < 32277200887 then 17 else 479) else (if q < 32420751007 then 6619 else (if q < 32426440141 then 139 else 29023)))) else (if q < 32681758657 then (if q < 32493025183 then (if q < 32476618807 then 271 else 61) else (if q < 32493208063 then 57457 else (if q < 32676031537 then 193 else 59))) else (if q < 32726354911 then (if q < 32681767423 then 43 else 211) else (if q < 32730251263 then 137 else (if q < 32732285983 then 16661 else 31)))))

private def factor170 (q : ℕ) : ℕ :=
  (if q < 34086946303 then (if q < 32748875647 then (if q < 32745062407 then (if q < 32745003007 then 19 else 163) else (if q < 32747827207 then 29 else (if q < 32748875287 then 19 else 97))) else (if q < 32749121407 then (if q < 32749059583 then 103 else 67931) else (if q < 32749121533 then 2953 else (if q < 32749125631 then 2389 else 353)))) else (if q < 34355281951 then (if q < 34087092607 then (if q < 34087092541 then 31 else 41) else (if q < 34091033671 then 182803 else (if q < 34353184807 then 74887 else 89519))) else (if q < 34359670783 then (if q < 34355412991 then 53 else 131) else (if q < 34359738367 then 33773 else (if q < 34502226943 then 31 else 5659)))))

private def factor171 (q : ℕ) : ℕ :=
  (if q < 37569143047 then (if q < 36266747711 then (if q < 35914133207 then (if q < 35909363327 then 191 else 88843) else (if q < 35914140671 then 17 else (if q < 35990003711 then 23 else 37))) else (if q < 36435812887 then (if q < 36273389567 then 92899 else 59) else (if q < 36729654781 then 17 else (if q < 36745645051 then 79 else 97)))) else (if q < 38549188927 then (if q < 38227738111 then (if q < 37569272401 then 17 else 167) else (if q < 38252822527 then 40787 else (if q < 38526015103 then 17 else 47))) else (if q < 38553739031 then (if q < 38553649151 then 37 else 19) else (if q < 38553748031 then 31 else (if q < 38554017727 then 39313 else 79801)))))

private def factor172 (q : ℕ) : ℕ :=
  (if q < 39417012223 then (if q < 39413200753 then (if q < 39411534181 then (if q < 38554042363 then 397 else 443) else (if q < 39412058401 then 19801 else (if q < 39413106847 then 5189 else 83))) else (if q < 39416471551 then (if q < 39416467423 then 19 else 19) else (if q < 39416719687 then 59 else (if q < 39416945233 then 41 else 463)))) else (if q < 39728144383 then (if q < 39723446143 then (if q < 39721171807 then 383 else 3637) else (if q < 39728133727 then 10837 else (if q < 39728143717 then 47 else 43))) else (if q < 39831093977 then (if q < 39823914623 then 107 else 168769) else (if q < 39887733503 then 41 else (if q < 39889010443 then 2239 else 17)))))

private def factor173 (q : ℕ) : ℕ :=
  (if q < 41741778943 then (if q < 41548656551 then (if q < 41523780607 then (if q < 41425249687 then 31 else 31) else (if q < 41541166783 then 85819 else (if q < 41543465701 then 29 else 41))) else (if q < 41736617983 then (if q < 41736558271 then 40093 else 17) else (if q < 41741394943 then 499 else (if q < 41741752333 then 61 else 7219)))) else (if q < 41766877567 then (if q < 41766453247 then (if q < 41766447103 then 73 else 73) else (if q < 41766851773 then 17 else (if q < 41766876727 then 313 else 409))) else (if q < 41845610011 then (if q < 41845596707 then 17 else 151) else (if q < 41850638923 then 109 else (if q < 41850753023 then 9199 else 59)))))

private def factor174 (q : ℕ) : ℕ :=
  (if q < 44295378943 then (if q < 41875811323 then (if q < 41850765247 then (if q < 41850764413 then 17 else 43) else (if q < 41870592997 then 23 else (if q < 41870659583 then 53129 else 191))) else (if q < 41875851211 then (if q < 41875848743 then 17 else 373) else (if q < 42132519073 then 19 else (if q < 44227629041 then 131 else 31)))) else (if q < 44578108823 then (if q < 44576460673 then (if q < 44295389183 then 23 else 47) else (if q < 44576899063 then 149 else (if q < 44578101247 then 787 else 43))) else (if q < 44638466591 then (if q < 44591456191 then 96233 else 227) else (if q < 44638722047 then 37 else (if q < 44643820523 then 83911 else 29)))))

private def factor175 (q : ℕ) : ℕ :=
  (if q < 48035104861 then (if q < 44644171763 then (if q < 44644044047 then (if q < 44644044043 then 23 else 31) else (if q < 44644086623 then 139 else (if q < 44644122617 then 193 else 5419))) else (if q < 46120191863 then (if q < 46002970207 then 31 else 17) else (if q < 47885510941 then 79 else (if q < 47996443927 then 307 else 17)))) else (if q < 48413144063 then (if q < 48037337503 then (if q < 48035894783 then 2851 else 31) else (if q < 48389947327 then 37 else (if q < 48389947391 then 19 else 4861))) else (if q < 48414130111 then (if q < 48414130087 then 2609 else 4657) else (if q < 48640032767 then 37 else (if q < 48707927551 then 163 else 97)))))

private def factor176 (q : ℕ) : ℕ :=
  (if q < 49022639447 then (if q < 48994193407 then (if q < 48962683201 then (if q < 48714939907 then 168071 else 199) else (if q < 48967024927 then 251 else (if q < 48989594221 then 17 else 31))) else (if q < 48995729407 then (if q < 48995723263 then 41 else 19) else (if q < 49014048767 then 83269 else (if q < 49019879263 then 347 else 67)))) else (if q < 49123549183 then (if q < 49117593611 then (if q < 49023025151 then 29 else 1571) else (if q < 49122115583 then 457 else (if q < 49123547807 then 43 else 19267))) else (if q < 49123594697 then (if q < 49123590143 then 19 else 47) else (if q < 50970476671 then 31 else (if q < 51003264511 then 53 else 29)))))

private def factor177 (q : ℕ) : ℕ :=
  (if q < 51136954303 then (if q < 51136552031 then (if q < 51127589983 then (if q < 51103397887 then 17 else 83) else (if q < 51127590911 then 211 else (if q < 51135905791 then 577 else 359))) else (if q < 51136564223 then (if q < 51136564217 then 751 else 23) else (if q < 51136692223 then 19 else (if q < 51136856831 then 17 else 151)))) else (if q < 51532922927 then (if q < 51371835373 then (if q < 51371431207 then 71 else 22721) else (if q < 51395976703 then 17 else (if q < 51530168831 then 233 else 19))) else (if q < 51533118943 then (if q < 51533053951 then 84533 else 283) else (if q < 51533119487 then 67 else (if q < 51533168657 then 151 else 67)))))

private def factor178 (q : ℕ) : ℕ :=
  (if q < 51539213567 then (if q < 51539200511 then (if q < 51533242367 then (if q < 51533242363 then 23 else 149) else (if q < 51533266937 then 31 else (if q < 51533266943 then 5051 else 93893))) else (if q < 51539202047 then (if q < 51539202031 then 41 else 211) else (if q < 51539213471 then 73061 else (if q < 51539213503 then 383 else 499)))) else (if q < 52769821561 then (if q < 51539509247 then (if q < 51539492863 then 119653 else 1487) else (if q < 51539607527 then 211 else (if q < 52689987583 then 1667 else 59))) else (if q < 53098552831 then (if q < 52799878111 then 101863 else 17) else (if q < 53104869247 then 125803 else (if q < 53108125303 then 61 else 59)))))

private def factor179 (q : ℕ) : ℕ :=
  (if q < 55365058687 then (if q < 53207583181 then (if q < 53186551807 then (if q < 53185347583 then 2089 else 4129) else (if q < 53190052351 then 83 else (if q < 53207583103 then 107 else 137))) else (if q < 53217176863 then (if q < 53217176791 then 31 else 4271) else (if q < 53217327487 then 198083 else (if q < 53217329023 then 19 else 17)))) else (if q < 55391287717 then (if q < 55365073927 then (if q < 55365066751 then 383 else 83) else (if q < 55388223487 then 191 else (if q < 55391287711 then 79 else 23))) else (if q < 55398367231 then (if q < 55397931367 then 61 else 31139) else (if q < 55793995903 then 1039 else (if q < 55800581383 then 17 else 28387)))))

private def factor180 (q : ℕ) : ℕ :=
  (if q < 56618978431 then (if q < 55834574821 then (if q < 55834147927 then (if q < 55827759103 then 29 else 149) else (if q < 55834464991 then 23 else (if q < 55834468351 then 29 else 19))) else (if q < 56353716031 then (if q < 56176704511 then 67 else 6803) else (if q < 56354009563 then 9721 else (if q < 56354009567 then 17 else 23)))) else (if q < 59117591131 then (if q < 58966250143 then (if q < 56787708631 then 17 else 103) else (if q < 59112715231 then 41 else (if q < 59117478751 then 17 else 269))) else (if q < 59124744191 then (if q < 59122876927 then 2339 else 307) else (if q < 59125526143 then 57179 else (if q < 59437478431 then 19 else 3319)))))

private def factor181 (q : ℕ) : ℕ :=
  (if q < 59592671167 then (if q < 59525496703 then (if q < 59501180383 then (if q < 59458322431 then 31 else 31) else (if q < 59508752383 then 43 else (if q < 59525392063 then 37 else 4073))) else (if q < 59587428343 then (if q < 59525562367 then 31 else 23) else (if q < 59588411263 then 1193 else (if q < 59592671101 then 1201 else 151)))) else (if q < 62604837401 then (if q < 61526290303 then (if q < 59677486457 then 139 else 1693) else (if q < 61526540287 then 239 else (if q < 62604774751 then 23 else 317))) else (if q < 62612450623 then (if q < 62610965503 then 59 else 15439) else (if q < 62612450687 then 2297 else (if q < 62612667983 then 5309 else 2969)))))

private def factor182 (q : ℕ) : ℕ :=
  (if q < 64519910911 then (if q < 64047079423 then (if q < 64014151687 then (if q < 62649679871 then 41 else 419) else (if q < 64019601721 then 40883 else (if q < 64031326207 then 43 else 4871))) else (if q < 64049664127 then (if q < 64049664061 then 19 else 9319) else (if q < 64051799551 then 331 else (if q < 64519437601 then 269 else 229)))) else (if q < 64551387007 then (if q < 64542712543 then (if q < 64519929853 then 563 else 2633) else (if q < 64544293663 then 5927 else (if q < 64550894647 then 16901 else 127))) else (if q < 64953237631 then (if q < 64552435711 then 191 else 29) else (if q < 64953253633 then 1511 else (if q < 64978551271 then 172001 else 29)))))

private def factor183 (q : ℕ) : ℕ :=
  (if q < 65497750453 then (if q < 65464696831 then (if q < 65363904967 then (if q < 65351486743 then 59 else 9161) else (if q < 65456689153 then 1171 else (if q < 65464696447 then 809 else 23039))) else (if q < 65486256223 then (if q < 65486256127 then 29 else 29) else (if q < 65495654407 then 17 else (if q < 65496154111 then 937 else 1571)))) else (if q < 65498126263 then (if q < 65497751167 then (if q < 65497750567 then 83063 else 29) else (if q < 65497751287 then 37 else (if q < 65497751551 then 101 else 74381))) else (if q < 65498243071 then (if q < 65498242687 then 827 else 2143) else (if q < 68174185087 then 53 else (if q < 68182083583 then 53 else 17)))))

private def factor184 (q : ℕ) : ℕ :=
  (if q < 71865277513 then (if q < 68710301761 then (if q < 68182605823 then (if q < 68182471711 then 17 else 43) else (if q < 68465358623 then 17 else (if q < 68706369631 then 179 else 139))) else (if q < 68710694911 then (if q < 68710563871 then 151 else 373) else (if q < 68719345663 then 17 else (if q < 68719476703 then 20897 else 17)))) else (if q < 75138679543 then (if q < 72533495423 then (if q < 71980007423 then 19 else 43) else (if q < 73449141763 then 3881 else (if q < 75138679423 then 701 else 17))) else (if q < 75732201463 then (if q < 75729926143 then 67 else 53) else (if q < 76504889407 then 13567 else (if q < 76505675647 then 67 else 173)))))

private def factor185 (q : ℕ) : ℕ :=
  (if q < 78824401153 then (if q < 77105399311 then (if q < 77098377217 then (if q < 77057728511 then 23 else 61) else (if q < 77098377787 then 1697 else (if q < 77098377791 then 4201 else 59359))) else (if q < 78823404727 then (if q < 77108035583 then 33769 else 17) else (if q < 78824116807 then 8389 else (if q < 78824342353 then 313 else 11987)))) else (if q < 79025580581 then (if q < 78833439361 then (if q < 78832992253 then 503 else 8641) else (if q < 78833439367 then 127 else (if q < 78835536511 then 109 else 2281))) else (if q < 79442343583 then (if q < 79040053247 then 61 else 31) else (if q < 79446892543 then 163 else (if q < 79447081981 then 19 else 67)))))

private def factor186 (q : ℕ) : ℕ :=
  (if q < 83086931407 then (if q < 79657303871 then (if q < 79647829243 then (if q < 79563595591 then 29 else 93581) else (if q < 79657303801 then 53 else (if q < 79657303867 then 17 else 479))) else (if q < 79778020351 then (if q < 79662415871 then 601 else 17) else (if q < 79779827711 then 29 else (if q < 82988490751 then 6113 else 59)))) else (if q < 83701505983 then (if q < 83097550847 then (if q < 83097549151 then 1153 else 619) else (if q < 83483187967 then 29129 else (if q < 83532898303 then 809 else 13441))) else (if q < 83701528831 then (if q < 83701506047 then 17 else 53) else (if q < 83701530463 then 17 else (if q < 83701530623 then 17 else 19)))))

private def factor187 (q : ℕ) : ℕ :=
  (if q < 88459669663 then (if q < 84265037287 then (if q < 83741212567 then (if q < 83736526847 then 17 else 29) else (if q < 83751697487 then 911 else (if q < 83751697531 then 25409 else 17))) else (if q < 84913010267 then (if q < 84265056767 then 149 else 41) else (if q < 84928560127 then 43 else (if q < 88455258083 then 47 else 83)))) else (if q < 89288343527 then (if q < 88574556911 then (if q < 88574555137 then 53 else 157) else (if q < 89153798143 then 101 else (if q < 89276933183 then 281 else 19))) else (if q < 95771021887 then (if q < 92076406783 then 44383 else 337) else (if q < 95973343231 then 19213 else (if q < 96070209727 then 107 else 41)))))

private def factor188 (q : ℕ) : ℕ :=
  (if q < 96828260351 then (if q < 96728854351 then (if q < 96576493567 then (if q < 96077709311 then 19 else 29) else (if q < 96717231103 then 547 else (if q < 96728300863 then 37 else 337))) else (if q < 96826288123 then (if q < 96729038821 then 9041 else 727) else (if q < 96826288127 then 541 else (if q < 96828259063 then 71 else 89)))) else (if q < 97924425343 then (if q < 96832847743 then (if q < 96831168253 then 19 else 29753) else (if q < 97162471033 then 1597 else (if q < 97365949951 then 20441 else 691))) else (if q < 97933853761 then (if q < 97927529983 then 32621 else 3433) else (if q < 97934049847 then 139 else (if q < 97991326723 then 61 else 75611)))))

private def factor189 (q : ℕ) : ℕ :=
  (if q < 98235008863 then (if q < 98178236977 then (if q < 98045275973 then (if q < 98039758591 then 53 else 17) else (if q < 98045769791 then 701 else (if q < 98046050303 then 17 else 19))) else (if q < 98197020671 then (if q < 98196913663 then 23 else 17) else (if q < 98197044223 then 1621 else (if q < 98227387903 then 17 else 29)))) else (if q < 98247363583 then (if q < 98246626931 then (if q < 98235008887 then 5791 else 797) else (if q < 98247180223 then 79 else (if q < 98247180287 then 283 else 29))) else (if q < 102255180031 then (if q < 98247373823 then 31 else 3863) else (if q < 102255181817 then 179 else (if q < 102255181823 then 131 else 133103)))))

private def factor190 (q : ℕ) : ℕ :=
  (if q < 102810773503 then (if q < 102742862407 then (if q < 102273616127 then (if q < 102273101003 then 17 else 53) else (if q < 102273778687 then 43 else (if q < 102742859353 then 41 else 17))) else (if q < 102809970751 then (if q < 102798228991 then 167 else 23) else (if q < 102809994733 then 29959 else (if q < 102810712063 then 17 else 41)))) else (if q < 103065845807 then (if q < 103060045877 then (if q < 102810779647 then 17 else 77617) else (if q < 103060337647 then 197 else (if q < 103060337663 then 37 else 29))) else (if q < 103066237951 then (if q < 103066042367 then 29 else 207497) else (if q < 103066517503 then 59 else (if q < 103066533887 then 103 else 233)))))

private def factor191 (q : ℕ) : ℕ :=
  (if q < 105536294893 then (if q < 103078920143 then (if q < 103078400927 then (if q < 103066632191 then 79 else 19) else (if q < 103078426943 then 101 else (if q < 103078903783 then 17 else 1567))) else (if q < 103079215103 then (if q < 103079011327 then 61 else 109) else (if q < 105379974913 then 53 else (if q < 105386737663 then 43 else 17093)))) else (if q < 106373101951 then (if q < 106209738751 then (if q < 106196773687 then 41 else 31) else (if q < 106215718801 then 349 else (if q < 106370482303 then 743 else 19))) else (if q < 106415166181 then (if q < 106373316607 then 499 else 23) else (if q < 110782575487 then 29 else (if q < 110795889151 then 541 else 71)))))

private def factor192 (q : ℕ) : ℕ :=
  (if q < 111668930047 then (if q < 111602038783 then (if q < 111588311101 then (if q < 111588257887 then 193373 else 167) else (if q < 111601159441 then 227 else (if q < 111601721533 then 16061 else 17))) else (if q < 111655092223 then (if q < 111648702463 then 179 else 37) else (if q < 111668271103 then 631 else (if q < 111668295847 then 461 else 15217)))) else (if q < 118245753727 then (if q < 113238080503 then (if q < 112708015423 then 17 else 31) else (if q < 117943091263 then 17 else (if q < 118121037823 then 29 else 191))) else (if q < 118250159063 then (if q < 118250159051 then 162263 else 811) else (if q < 118251036671 then 173 else (if q < 118254206827 then 53309 else 41)))))

private def factor193 (q : ℕ) : ℕ :=
  (if q < 123052580863 then (if q < 119051124727 then (if q < 119036592127 then (if q < 119017336201 then 31 else 53) else (if q < 119050216447 then 127 else (if q < 119050897663 then 53 else 643))) else (if q < 119176822783 then (if q < 119164239871 then 132637 else 421) else (if q < 119185342447 then 19 else (if q < 119354972927 then 1231 else 23)))) else (if q < 125225140223 then (if q < 125209734521 then (if q < 123053080453 then 1459 else 1597) else (if q < 125224901323 then 577 else (if q < 125225140217 then 103 else 98893))) else (if q < 125232480223 then (if q < 125225335967 then 17 else 41) else (if q < 125275466647 then 29 else (if q < 125298409471 then 19 else 2753)))))

private def factor194 (q : ℕ) : ℕ :=
  (if q < 129102774271 then (if q < 128095066111 then (if q < 128011263277 then (if q < 125299359743 then 44357 else 277) else (if q < 128028329983 then 23 else (if q < 128031716863 then 19 else 53))) else (if q < 128103531607 then (if q < 128099328127 then 3457 else 59) else (if q < 129039857311 then 37 else (if q < 129086891533 then 258499 else 2677)))) else (if q < 130704126151 then (if q < 129705760567 then (if q < 129108015103 then 179 else 23) else (if q < 129906507013 then 167 else (if q < 129972096823 then 1637 else 71))) else (if q < 130919974993 then (if q < 130727034631 then 67 else 2819) else (if q < 130920630487 then 59 else (if q < 130928359633 then 67 else 182603)))))

private def factor195 (q : ℕ) : ℕ :=
  (if q < 136348435423 then (if q < 130996237303 then (if q < 130991308831 then (if q < 130980495361 then 199 else 3041) else (if q < 130995501151 then 23 else (if q < 130995502591 then 112997 else 43))) else (if q < 136340238367 then (if q < 130996477951 then 15641 else 48121) else (if q < 136340240383 then 210437 else (if q < 136348370167 then 34883 else 67)))) else (if q < 137413787647 then (if q < 136364171263 then (if q < 136364168977 then 29 else 569) else (if q < 136364951551 then 17 else (if q < 136930717247 then 23 else 50683))) else (if q < 137421651967 then (if q < 137421127807 then 19 else 619) else (if q < 137421914143 then 28627 else (if q < 137437642753 then 7817 else 89)))))

private def factor196 (q : ℕ) : ℕ :=
  (if q < 146987188211 then (if q < 143960014831 then (if q < 138008911871 then (if q < 137438953471 then 31 else 223) else (if q < 143656412323 then 2383 else (if q < 143664983071 then 23117 else 5521))) else (if q < 145093558271 then (if q < 145066990847 then 15461 else 139537) else (if q < 145743251551 then 23 else (if q < 146986869823 then 2833 else 47)))) else (if q < 152910823423 then (if q < 150277089607 then (if q < 150276572191 then 41 else 31) else (if q < 150277359103 then 30113 else (if q < 150277387261 then 131 else 100823))) else (if q < 153011351551 then (if q < 153011290111 then 17 else 126757) else (if q < 153011352583 then 19 else (if q < 154149060607 then 17 else 19)))))

private def factor197 (q : ℕ) : ℕ :=
  (if q < 157665886207 then (if q < 154216163071 then (if q < 154211975167 then (if q < 154211533963 then 31 else 331) else (if q < 154214596607 then 41 else (if q < 154214992103 then 124529 else 149))) else (if q < 157647110143 then (if q < 157646136727 then 41 else 28979) else (if q < 157648233607 then 71 else (if q < 157655465983 then 19 else 31)))) else (if q < 158912574871 then (if q < 157666878751 then (if q < 157666878727 then 2887 else 47) else (if q < 157671068221 then 3061 else (if q < 157672275967 then 31 else 521))) else (if q < 158913789877 then (if q < 158913335263 then 6607 else 109) else (if q < 159314607607 then 198571 else (if q < 159314607743 then 5393 else 181)))))

private def factor198 (q : ℕ) : ℕ :=
  (if q < 167403060991 then (if q < 166965534991 then (if q < 166193794103 then (if q < 165700998751 then 19 else 2683) else (if q < 166194626207 then 107 else (if q < 166946233087 then 2381 else 45553))) else (if q < 166967114623 then (if q < 166967105797 then 109 else 37) else (if q < 167403012031 then 3709 else (if q < 167403057631 then 127 else 37)))) else (if q < 167503395071 then (if q < 167482425127 then (if q < 167473048703 then 109 else 139) else (if q < 167502401663 then 10211 else (if q < 167503245311 then 19 else 130483))) else (if q < 167503724543 then (if q < 167503724287 then 5659 else 7477) else (if q < 168530113523 then 31 else (if q < 169856935103 then 907 else 22247)))))

private def factor199 (q : ℕ) : ℕ :=
  (if q < 191542043767 then (if q < 178543988731 then (if q < 176818440703 then (if q < 169949909263 then 683 else 107) else (if q < 176914178047 then 386731 else (if q < 178543983413 then 61 else 107))) else (if q < 178575276773 then (if q < 178553866367 then 2549 else 142433) else (if q < 182574289663 then 1597 else (if q < 184011880831 then 168781 else 281)))) else (if q < 193559785423 then (if q < 193422654463 then (if q < 191653059181 then 199 else 541) else (if q < 193456555603 then 44971 else (if q < 193457524207 then 1213 else 31))) else (if q < 193653915163 then (if q < 193559789197 then 863 else 197) else (if q < 193655043221 then 37 else (if q < 193656520703 then 3413 else 37)))))

private def factor200 (q : ℕ) : ℕ :=
  (if q < 196369055263 then (if q < 195976773631 then (if q < 194831710207 then (if q < 194560131071 then 53 else 251969) else (if q < 194959632431 then 719 else (if q < 195848850943 then 31 else 89))) else (if q < 196090551947 then (if q < 195982917631 then 10313 else 31) else (if q < 196090557791 then 113 else (if q < 196091539583 then 163 else 29)))) else (if q < 196470017791 then (if q < 196394041343 then (if q < 196381114367 then 659 else 31) else (if q < 196402542943 then 571 else (if q < 196427644927 then 131 else 57847))) else (if q < 203881906687 then (if q < 196494715903 then 809 else 257) else (if q < 203881969663 then 229 else (if q < 204013058047 then 17 else 967)))))

private def factor201 (q : ℕ) : ℕ :=
  (if q < 204547817471 then (if q < 204510363647 then (if q < 204015140863 then (if q < 204015128671 then 25733 else 479) else (if q < 204510357551 then 17 else (if q < 204510359551 then 19 else 199))) else (if q < 204521742847 then (if q < 204521677823 then 17 else 1667) else (if q < 204547427327 then 23 else (if q < 204547817423 then 29 else 179)))) else (if q < 205596164863 then (if q < 205487341561 then (if q < 205485724831 then 7559 else 19) else (if q < 205487341567 then 1861 else (if q < 205595674111 then 2099 else 17))) else (if q < 205618873861 then (if q < 205596262903 then 131 else 29) else (if q < 205619462143 then 188677 else (if q < 205621551103 then 17 else 17)))))

private def factor202 (q : ℕ) : ℕ :=
  (if q < 206158024703 then (if q < 206132969407 then (if q < 206124867583 then (if q < 206124744703 then 31 else 31) else (if q < 206132477951 then 223211 else (if q < 206132969401 then 43 else 401161))) else (if q < 206156808127 then (if q < 206133264383 then 19 else 13103) else (if q < 206156808191 then 31 else (if q < 206158022647 then 1151 else 23)))) else (if q < 212393547391 then (if q < 206158168063 then (if q < 206158036991 then 53 else 113) else (if q < 206158430207 then 29 else (if q < 211079286247 then 23 else 16369))) else (if q < 212394211327 then (if q < 212394203533 then 859 else 419) else (if q < 212419476991 then 251 else (if q < 212431437607 then 43 else 85621)))))

private def factor203 (q : ℕ) : ℕ :=
  (if q < 221591725471 then (if q < 212760209383 then (if q < 212746207231 then (if q < 212746203877 then 1759 else 17) else (if q < 212746227433 then 23 else (if q < 212746633207 then 373 else 53))) else (if q < 221460295711 then (if q < 212760209407 then 19 else 3671) else (if q < 221552893951 then 61 else (if q < 221591718841 then 19 else 43)))) else (if q < 223204081663 then (if q < 221593468927 then (if q < 221592834943 then 41 else 37) else (if q < 223203642631 then 23 else (if q < 223203655903 then 47 else 19))) else (if q < 223309332583 then (if q < 223297398271 then 331 else 617) else (if q < 223310774143 then 607 else (if q < 223336535341 then 61 else 167)))))

private def factor204 (q : ℕ) : ℕ :=
  (if q < 236213237503 then (if q < 224706818047 then (if q < 223337660311 then (if q < 223337659903 then 503 else 67) else (if q < 223337859967 then 23 else (if q < 223338299287 then 47 else 37))) else (if q < 226598138383 then (if q < 225282723377 then 6143 else 308291) else (if q < 235854856183 then 41 else (if q < 235892505091 then 1013 else 19319)))) else (if q < 236502105823 then (if q < 236498976761 then (if q < 236470364527 then 23 else 503) else (if q < 236498976767 then 23 else (if q < 236502073343 then 709 else 23))) else (if q < 237749913703 then (if q < 236508413443 then 99559 else 59) else (if q < 238058651647 then 41 else (if q < 238071821821 then 11317 else 17)))))

private def factor205 (q : ℕ) : ℕ :=
  (if q < 256198656001 then (if q < 250449802751 then (if q < 238370684407 then (if q < 238102249471 then 41 else 3533) else (if q < 238370684413 then 3617 else (if q < 246105161143 then 52069 else 29))) else (if q < 250450668301 then (if q < 250450280447 then 74611 else 101) else (if q < 250464960511 then 17 else (if q < 256186220671 then 47 else 2293)))) else (if q < 258205024183 then (if q < 256207198207 then (if q < 256198656247 then 317 else 17) else (if q < 258077750431 then 2437 else (if q < 258171916033 then 17 else 59))) else (if q < 258208201777 then (if q < 258205548031 then 89 else 1567) else (if q < 258209004103 then 114217 else (if q < 259811975167 then 31 else 31)))))

private def factor206 (q : ℕ) : ℕ :=
  (if q < 261991002271 then (if q < 261857736703 then (if q < 261407442943 then (if q < 259946184703 then 157 else 727) else (if q < 261841485823 then 93997 else (if q < 261841510687 then 41 else 9931))) else (if q < 261945024511 then (if q < 261858785791 then 853 else 227) else (if q < 261982555201 then 73 else (if q < 261984616447 then 88721 else 17)))) else (if q < 261993004927 then (if q < 261992480767 then (if q < 261991005151 then 9829 else 89) else (if q < 261992505343 then 54493 else (if q < 261992972287 then 4451 else 17))) else (if q < 272728269343 then (if q < 272680484863 then 17 else 31) else (if q < 274827567103 then 23 else (if q < 274841993473 then 677 else 4507)))))

private def factor207 (q : ℕ) : ℕ :=
  (if q < 293965989391 then (if q < 276017823743 then (if q < 274875736063 then (if q < 274844352511 then 347 else 23) else (if q < 274877120383 then 79 else (if q < 276017519543 then 1511 else 17))) else (if q < 287920028863 then (if q < 287313125311 then 6637 else 37) else (if q < 290186286311 then 149 else (if q < 290187116543 then 23 else 47)))) else (if q < 308264566783 then (if q < 302917401673 then (if q < 300554776567 then 17 else 101) else (if q < 305822951443 then 179 else (if q < 308230326463 then 17 else 29))) else (if q < 308393511421 then (if q < 308390366597 then 6449 else 2477) else (if q < 308421597247 then 2003 else (if q < 308429984207 then 6163 else 100669)))))

private def factor208 (q : ℕ) : ℕ :=
  (if q < 317827579903 then (if q < 315333757447 then (if q < 315293618911 then (if q < 315291672001 then 23 else 6427) else (if q < 315296467231 then 61 else (if q < 315331770367 then 47 else 29))) else (if q < 315344549887 then (if q < 315333757471 then 29 else 43) else (if q < 315344551861 then 19 else (if q < 317826954751 then 12923 else 47)))) else (if q < 318647156411 then (if q < 318591316991 then (if q < 318254382367 then 1439 else 83) else (if q < 318629215207 then 89 else (if q < 318629215423 then 37 else 47))) else (if q < 318649663487 then (if q < 318648751823 then 19 else 149) else (if q < 319119310847 then 157 else (if q < 332329331021 then 823 else 26953)))))

private def factor209 (q : ℕ) : ℕ :=
  (if q < 333934018687 then (if q < 332390203381 then (if q < 332387578301 then (if q < 332329340927 then 113 else 47) else (if q < 332387588207 then 103 else (if q < 332387657471 then 17 else 67))) else (if q < 333892466143 then (if q < 332390203391 then 491 else 79) else (if q < 333933070201 then 1019 else (if q < 333933070333 then 426691 else 73)))) else (if q < 334806115327 then (if q < 333934225423 then (if q < 333934133503 then 47 else 193) else (if q < 334129076761 then 109 else (if q < 334806024031 then 17669 else 829))) else (if q < 335004803327 then (if q < 335004803311 then 103 else 523) else (if q < 335006789951 then 181 else (if q < 335006790143 then 10853 else 397)))))

private def factor210 (q : ℕ) : ℕ :=
  (if q < 357150553547 then (if q < 339898816351 then (if q < 337060227043 then (if q < 335007449087 then 31 else 29) else (if q < 339713870207 then 17 else (if q < 339714244607 then 523 else 239))) else (if q < 354363112447 then (if q < 353828356087 then 113 else 17) else (if q < 356613385861 then 313 else (if q < 356624870443 then 1447 else 63521)))) else (if q < 368023764991 then (if q < 357153374183 then (if q < 357153374111 then 17 else 484153) else (if q < 367956377827 then 83 else (if q < 368023359391 then 3229 else 1213))) else (if q < 386916155287 then (if q < 383893372927 then 37 else 63901) else (if q < 387233749873 then 19 else (if q < 387313040767 then 331 else 31)))))

private def factor211 (q : ℕ) : ℕ :=
  (if q < 392159034367 then (if q < 389711532031 then (if q < 389119148861 then (if q < 387324672991 then 67883 else 8563) else (if q < 389120254351 then 37 else (if q < 389120262143 then 41 else 19))) else (if q < 391965835231 then (if q < 391965785983 then 631 else 71) else (if q < 391965839743 then 31 else (if q < 391966023871 then 5279 else 367)))) else (if q < 392805085951 then (if q < 392183079143 then (if q < 392181115583 then 29 else 41) else (if q < 392712947911 then 257 else (if q < 392762228731 then 4177 else 19))) else (if q < 392988713983 then (if q < 392988382463 then 83 else 19) else (if q < 407760820183 then 137 else (if q < 408030265471 then 17 else 515843)))))

private def factor212 (q : ℕ) : ℕ :=
  (if q < 411238139911 then (if q < 409095634943 then (if q < 409087115263 then (if q < 409043485687 then 19 else 17) else (if q < 409095114751 then 967 else (if q < 409095634847 then 19 else 373))) else (if q < 410974552063 then (if q < 410971449631 then 103 else 23) else (if q < 410974683127 then 251 else (if q < 411235786783 then 1009 else 17)))) else (if q < 412264300543 then (if q < 411239979001 then (if q < 411239718913 then 53 else 107) else (if q < 411243118591 then 23 else (if q < 412232974333 then 59 else 751))) else (if q < 412264955887 then (if q < 412264951807 then 179 else 41) else (if q < 412264955903 then 19 else (if q < 412265938807 then 17 else 53)))))

private def factor213 (q : ℕ) : ℕ :=
  (if q < 412316860223 then (if q < 412315680703 then (if q < 412313190403 then (if q < 412266528511 then 23 else 17093) else (if q < 412313603711 then 47293 else (if q < 412313616383 then 5011 else 97))) else (if q < 412316049407 then (if q < 412315680767 then 109 else 23) else (if q < 412316073823 then 37 else (if q < 412316073853 then 239 else 4903)))) else (if q < 425481919237 then (if q < 424788409993 then (if q < 421469763103 then 1627 else 29) else (if q < 424862862553 then 17 else (if q < 424862875207 then 37 else 37))) else (if q < 425493266431 then (if q < 425482772863 then 19 else 1259) else (if q < 425520418783 then 183761 else (if q < 425660664727 then 37 else 17)))))

private def factor214 (q : ℕ) : ℕ :=
  (if q < 446673190903 then (if q < 446404757503 then (if q < 443130301951 then (if q < 443027554303 then 109 else 839) else (if q < 443132837887 then 40933 else (if q < 443183543293 then 210127 else 19))) else (if q < 446621548543 then (if q < 446593532137 then 19 else 971) else (if q < 446673070687 then 569263 else (if q < 446673190783 then 17 else 311197)))) else (if q < 452952326143 then (if q < 446675746303 then (if q < 446675720191 then 461 else 199) else (if q < 446676598783 then 239 else (if q < 452951827423 then 367 else 827))) else (if q < 471772463101 then (if q < 471772461571 then 17 else 101) else (if q < 472397636863 then 29 else (if q < 472997953523 then 37 else 103)))))

private def factor215 (q : ℕ) : ℕ :=
  (if q < 476204498911 then (if q < 473004244927 then (if q < 473004146687 then (if q < 473004130303 then 4013 else 601) else (if q < 473004209023 then 131 else (if q < 473004211711 then 71 else 29))) else (if q < 475499836927 then (if q < 475494940663 then 92077 else 31) else (if q < 476117289103 then 31 else (if q < 476200738063 then 17 else 29303)))) else (if q < 501197438431 then (if q < 491960164351 then (if q < 476737731583 then 251201 else 19) else (if q < 500900560871 then 19 else (if q < 501197364223 then 107 else 613))) else (if q < 512380264183 then (if q < 512045053111 then 19 else 1123) else (if q < 512414070271 then 321721 else (if q < 512414126431 then 29 else 19)))))

private def factor216 (q : ℕ) : ℕ :=
  (if q < 523717574521 then (if q < 522908153983 then (if q < 519626031103 then (if q < 516411097087 then 773 else 7393) else (if q < 522816504607 then 4951 else (if q < 522908138527 then 401 else 89))) else (if q < 522910772221 then (if q < 522910772191 then 117251 else 19) else (if q < 523716575743 then 79 else (if q < 523717572607 then 29 else 1879)))) else (if q < 523984953343 then (if q < 523965235327 then (if q < 523904522263 then 23 else 47) else (if q < 523982004607 then 17 else (if q < 523983962113 then 157483 else 16561))) else (if q < 523985942527 then (if q < 523985911807 then 29 else 223) else (if q < 523985944543 then 22643 else (if q < 523986010111 then 151 else 47)))))

private def factor217 (q : ℕ) : ℕ :=
  (if q < 549684511231 then (if q < 545459286013 then (if q < 545391140863 then (if q < 545390100733 then 109537 else 542071) else (if q < 545393481727 then 181 else (if q < 545456538751 then 37 else 4093))) else (if q < 549650826007 then (if q < 545459806207 then 23 else 19) else (if q < 549655150591 then 43 else (if q < 549684510853 then 18719 else 1451)))) else (if q < 552035647487 then (if q < 549751611391 then (if q < 549751488511 then 19 else 19) else (if q < 549754732543 then 18583 else (if q < 551934566741 then 17 else 41))) else (if q < 580372572623 then (if q < 580267963391 then 919 else 1021) else (if q < 582973006207 then 47 else (if q < 587603122571 then 1297 else 17)))))

private def factor218 (q : ℕ) : ℕ :=
  (if q < 630663471103 then (if q < 616864283647 then (if q < 616779752737 then (if q < 601109553151 then 71 else 241) else (if q < 616780733207 then 271 else (if q < 616847900671 then 19 else 37))) else (if q < 616864640767 then (if q < 616864640761 then 55541 else 29) else (if q < 630583344007 then 71 else (if q < 630592934431 then 19 else 26203)))) else (if q < 630672326653 then (if q < 630667515007 then (if q < 630663540223 then 1171 else 56081) else (if q < 630671123743 then 58699 else (if q < 630672195583 then 23 else 107))) else (if q < 637258430821 then (if q < 635576655871 then 1291 else 56671) else (if q < 663906934783 then 29 else (if q < 664775314943 then 160751 else 1439)))))

private def factor219 (q : ℕ) : ℕ :=
  (if q < 670012981247 then (if q < 669612048383 then (if q < 667866140407 then (if q < 664780406783 then 251 else 41) else (if q < 667866140671 then 47 else (if q < 667868024071 then 19 else 23))) else (if q < 669612232703 then (if q < 669612230527 then 23 else 2411) else (if q < 669612242911 then 73 else (if q < 670009626623 then 103 else 28163)))) else (if q < 679304082143 then (if q < 670013580287 then (if q < 670013579903 then 1021 else 9103) else (if q < 670014897151 then 72493 else (if q < 670014897863 then 919 else 2131))) else (if q < 714306748223 then (if q < 708726063103 then 5119 else 1627) else (if q < 714306748367 then 20759 else (if q < 714306748411 then 233 else 571)))))

private def factor220 (q : ℕ) : ℕ :=
  (if q < 784368402431 then (if q < 783472398847 then (if q < 774239157247 then (if q < 774239155903 then 22963 else 17) else (if q < 774626081407 then 5081 else (if q < 774626081791 then 6131 else 953))) else (if q < 783907094527 then (if q < 783530075143 then 19 else 79) else (if q < 784366158283 then 17 else (if q < 784366158287 then 37 else 193)))) else (if q < 785977442303 then (if q < 785710579711 then (if q < 785425571717 then 127 else 359) else (if q < 785976764927 then 3323 else (if q < 785976786943 then 73 else 137))) else (if q < 818041437943 then (if q < 785978990591 then 1597 else 10949) else (if q < 818041454543 then 23 else (if q < 818074355743 then 19 else 461)))))

private def factor221 (q : ℕ) : ℕ :=
  (if q < 824522310433 then (if q < 821949366247 then (if q < 818185003003 then (if q < 818184808031 then 41 else 154267) else (if q < 818191269887 then 31 else (if q < 821949365983 then 853 else 367))) else (if q < 824465948671 then (if q < 822374310943 then 24517 else 41) else (if q < 824480367023 then 29 else (if q < 824482701311 then 17 else 97)))) else (if q < 824531877887 then (if q < 824529903103 then (if q < 824528338943 then 883 else 31) else (if q < 824529903487 then 167 else (if q < 824531877823 then 151 else 269))) else (if q < 824627207423 then (if q < 824532271007 then 41 else 359) else (if q < 824627208191 then 1907 else (if q < 824627232511 then 37 else 53)))))

private def factor222 (q : ℕ) : ℕ :=
  (if q < 850938064903 then (if q < 824633720447 then (if q < 824631885823 then (if q < 824627429363 then 43 else 131) else (if q < 824632090621 then 89 else (if q < 824632147711 then 8039 else 233))) else (if q < 849725750431 then (if q < 849576845311 then 179 else 41) else (if q < 849730004863 then 47237 else (if q < 849732435967 then 191 else 6659)))) else (if q < 886373875711 then (if q < 850986532831 then (if q < 850986401791 then 18913 else 19) else (if q < 886211575807 then 17 else (if q < 886366901887 then 37 else 19))) else (if q < 893346142207 then (if q < 893244145663 then 59 else 3463) else (if q < 893350641247 then 17 else (if q < 893351493631 then 173 else 37)))))

private def factor223 (q : ℕ) : ℕ :=
  (if q < 953482737631 then (if q < 946001272367 then (if q < 944968302337 then (if q < 901664122903 then 47 else 29) else (if q < 945881458111 then 935791 else (if q < 945995907047 then 5683 else 59))) else (if q < 952234606591 then (if q < 950989881343 then 229 else 600463) else (if q < 952406273023 then 2003 else (if q < 952408997887 then 3623 else 2243)))) else (if q < 1032311001727 then (if q < 1001677398431 then (if q < 983897426431 then 94781 else 7963) else (if q < 1001801121743 then 47 else (if q < 1024794624991 then 29 else 82471))) else (if q < 1045816308223 then (if q < 1045633040383 then 73 else 89) else (if q < 1045821544447 then 61 else (if q < 1047234095623 then 193 else 23)))))

private def factor224 (q : ℕ) : ℕ :=
  (if q < 1099369021951 then (if q < 1090913337343 then (if q < 1047969923071 then (if q < 1047930220807 then 53 else 89) else (if q < 1047971881981 then 29 else (if q < 1047972019711 then 53 else 23))) else (if q < 1090918572031 then (if q < 1090913369983 then 163 else 19) else (if q < 1099301619253 then 19 else (if q < 1099368760351 then 577007 else 43)))) else (if q < 1149252262603 then (if q < 1099373215741 then (if q < 1099371118591 then 29 else 1423) else (if q < 1099375247623 then 23 else (if q < 1103869133483 then 61 else 61))) else (if q < 1149319864543 then (if q < 1149252262607 then 293 else 17) else (if q < 1158299967361 then 29 else (if q < 1160535926783 then 151 else 37)))))

private def factor225 (q : ℕ) : ℕ :=
  (if q < 1261335029791 then (if q < 1261222424053 then (if q < 1202219106271 then (if q < 1202218897141 then 17 else 641) else (if q < 1233561466391 then 1877 else (if q < 1233729281023 then 163 else 257))) else (if q < 1261327745023 then (if q < 1261327081471 then 1087 else 929) else (if q < 1261327876063 then 199 else (if q < 1261334729287 then 53 else 613)))) else (if q < 1271153311711 then (if q < 1261344653311 then (if q < 1261344649183 then 17 else 101) else (if q < 1261378199551 then 9497 else (if q < 1264559698967 then 47 else 41))) else (if q < 1273119711103 then (if q < 1271310319021 then 99251 else 31) else (if q < 1274516860831 then 2207 else (if q < 1274516861951 then 14071 else 5821)))))

private def factor226 (q : ℕ) : ℕ :=
  (if q < 1335736872991 then (if q < 1329550313207 then (if q < 1328761769953 then (if q < 1276448095891 then 29 else 1721) else (if q < 1329317363711 then 37 else (if q < 1329550313051 then 31 else 29))) else (if q < 1329550629887 then (if q < 1329550629881 then 167 else 859) else (if q < 1329560786431 then 1061 else (if q < 1335734828983 then 739 else 17)))) else (if q < 1340019213311 then (if q < 1339224487933 then (if q < 1336361784973 then 23 else 3433) else (if q < 1339784389631 then 113 else (if q < 1339784429567 then 307 else 137))) else (if q < 1348240596607 then (if q < 1340029796351 then 149 else 37) else (if q < 1358855480831 then 1039 else (if q < 1358856978431 then 17 else 35809)))))

private def factor227 (q : ℕ) : ℕ :=
  (if q < 1549252163071 then (if q < 1460594317207 then (if q < 1428602214191 then (if q < 1428351909883 then 19 else 32839) else (if q < 1428609409531 then 173 else (if q < 1428613496831 then 31 else 23))) else (if q < 1472093437567 then (if q < 1471825511311 then 29 else 2111) else (if q < 1544208534577 then 89 else (if q < 1547652398707 then 60271 else 43)))) else (if q < 1571048914943 then (if q < 1567864095487 then (if q < 1556481017407 then 37 else 653) else (if q < 1567864193341 then 43 else (if q < 1568736804857 then 29 else 211))) else (if q < 1571954884607 then (if q < 1571951886341 then 19 else 7411) else (if q < 1636170302201 then 373 else (if q < 1636173942751 then 157 else 53)))))

private def factor228 (q : ℕ) : ℕ :=
  (if q < 1649262460543 then (if q < 1649053532927 then (if q < 1644972376063 then (if q < 1644967768063 then 227569 else 5171) else (if q < 1644972474367 then 19 else (if q < 1649053532921 then 571 else 6133))) else (if q < 1649063755231 then (if q < 1649059807231 then 107 else 89) else (if q < 1649064542011 then 619 else (if q < 1649262456823 then 61 else 449)))) else (if q < 1649267441663 then (if q < 1649262723071 then (if q < 1649262723007 then 19 else 1657) else (if q < 1649264181247 then 251 else (if q < 1649264197631 then 53 else 32839))) else (if q < 1699460009623 then (if q < 1686187802623 then 577 else 29) else (if q < 1699464856351 then 31 else (if q < 1701876629503 then 83 else 31)))))

private def factor229 (q : ℕ) : ℕ :=
  (if q < 1786701283327 then (if q < 1785618551071 then (if q < 1772423151511 then (if q < 1771682398207 then 19 else 1399) else (if q < 1772733750943 then 17 else (if q < 1785412126207 then 43 else 73))) else (if q < 1785632620543 then (if q < 1785632129023 then 23 else 499507) else (if q < 1786692337663 then 151 else (if q < 1786701283321 then 37 else 41)))) else (if q < 1892014574143 then (if q < 1811809288063 then (if q < 1811804120947 then 85363 else 797) else (if q < 1887089850361 then 29 else (if q < 1887089852407 then 47881 else 233))) else (if q < 1892016846847 then (if q < 1892016586751 then 29 else 31) else (if q < 1892016979693 then 113 else (if q < 1892016979711 then 29 else 43)))))

private def factor230 (q : ℕ) : ℕ :=
  (if q < 2091632554111 then (if q < 2064637755391 then (if q < 2003354796847 then (if q < 1904817995263 then 223 else 29) else (if q < 2004789753727 then 773057 else (if q < 2048180212447 then 29 else 573163))) else (if q < 2075291736631 then (if q < 2074928064511 then 53 else 79) else (if q < 2079502892023 then 4583 else (if q < 2091266018431 then 107827 else 17)))) else (if q < 2094870298621 then (if q < 2091643088767 then (if q < 2091643087921 then 167 else 733) else (if q < 2094861893503 then 17 else (if q < 2094870290431 then 31 else 17))) else (if q < 2095923855391 then (if q < 2095560195583 then 29 else 17) else (if q < 2095943763967 then 2539 else (if q < 2095943770111 then 137 else 1427)))))

private def factor231 (q : ℕ) : ℕ :=
  (if q < 2199023255551 then (if q < 2198740140823 then (if q < 2181826155007 then (if q < 2181573926911 then 877 else 31) else (if q < 2198603304031 then 179 else (if q < 2198734899223 then 443867 else 31))) else (if q < 2198747480581 then (if q < 2198746431487 then 24169 else 61) else (if q < 2199005886463 then 17 else (if q < 2199006478303 then 17 else 26627)))) else (if q < 2467122932783 then (if q < 2208142589951 then (if q < 2207738266967 then 13367 else 19) else (if q < 2321071853567 then 47 else (if q < 2321496932351 then 277 else 1039))) else (if q < 2467457134591 then (if q < 2467148069443 then 17 else 443) else (if q < 2467458563047 then 29 else (if q < 2522348951293 then 23 else 31)))))

private def factor232 (q : ℕ) : ℕ :=
  (if q < 2658634727261 then (if q < 2522689298431 then (if q < 2522371737727 then (if q < 2522371213633 then 43 else 31) else (if q < 2522655752191 then 311 else (if q < 2522670059647 then 61 else 31))) else (if q < 2549177175323 then (if q < 2549033723903 then 17 else 47657) else (if q < 2549197307903 then 1783 else (if q < 2658634673341 then 23 else 2017)))) else (if q < 2678448922111 then (if q < 2658634727423 then (if q < 2658634727267 then 149 else 23) else (if q < 2659100626103 then 4831 else (if q < 2671464561631 then 83 else 51001))) else (if q < 2678448975871 then (if q < 2678448971773 then 29 else 17) else (if q < 2679561192827 then 59 else (if q < 2680051924861 then 593 else 1193)))))

private def factor233 (q : ℕ) : ℕ :=
  (if q < 3142097829887 then (if q < 3133889595391 then (if q < 2857218819071 then (if q < 2717713956863 then 19 else 19) else (if q < 2857226993471 then 23 else (if q < 2944190093101 then 1609 else 31))) else (if q < 3137464633151 then (if q < 3136899121151 then 67 else 181) else (if q < 3137464633343 then 233 else (if q < 3137473609727 then 1597 else 29)))) else (if q < 3272165818367 then (if q < 3143520257047 then (if q < 3143520255583 then 17 else 23) else (if q < 3143903772683 then 29 else (if q < 3264242058751 then 571 else 59))) else (if q < 3289942851583 then (if q < 3289911394303 then 307 else 8669) else (if q < 3289944947203 then 29 else (if q < 3297904857761 then 23 else 47)))))

private def factor234 (q : ℕ) : ℕ :=
  (if q < 3298528591871 then (if q < 3298127511551 then (if q < 3298119613951 then (if q < 3298107065843 then 17 else 3709) else (if q < 3298119647071 then 479 else (if q < 3298127510527 then 17 else 31))) else (if q < 3298525445983 then (if q < 3298129084031 then 1123 else 23) else (if q < 3298525446143 then 71 else (if q < 3298528591867 then 509 else 19)))) else (if q < 3398307256543 then (if q < 3298534883263 then (if q < 3298530689023 then 59 else 113) else (if q < 3298534883323 then 31 else (if q < 3298534883327 then 74887 else 144899))) else (if q < 3398903001727 then (if q < 3398307381247 then 59 else 17) else (if q < 3398929743871 then 59 else (if q < 3403945607143 then 163 else 9103)))))

private def factor235 (q : ℕ) : ℕ :=
  (if q < 3623618608177 then (if q < 3571257446401 then (if q < 3545495502847 then (if q < 3545467607551 then 67429 else 719) else (if q < 3571238057983 then 17 else (if q < 3571255089151 then 211 else 47))) else (if q < 3573402566647 then (if q < 3572748257101 then 23 else 1151) else (if q < 3573405759487 then 31 else (if q < 3573412788607 then 53 else 17)))) else (if q < 3808938426367 then (if q < 3783525832447 then (if q < 3774091011583 then 223 else 73) else (if q < 3784033693183 then 37 else (if q < 3803998619383 then 449 else 23))) else (if q < 3813930950623 then (if q < 3813930950527 then 17 else 29) else (if q < 3819359133307 then 1531 else (if q < 3904863252967 then 19 else 241)))))

private def factor236 (q : ℕ) : ℕ :=
  (if q < 4397484474367 then (if q < 4191721882111 then (if q < 4150604254273 then (if q < 4096905708031 then 25219 else 151) else (if q < 4183298146303 then 61 else (if q < 4189740596191 then 23911 else 23))) else (if q < 4191888078943 then (if q < 4191867699223 then 1423237 else 223) else (if q < 4363652309503 then 79 else (if q < 4397241073663 then 2293 else 401)))) else (if q < 4398012882943 then (if q < 4397509640191 then (if q < 4397492862967 then 41 else 41) else (if q < 4398011777023 then 503 else (if q < 4398011908063 then 17 else 31))) else (if q < 4398012956671 then (if q < 4398012891133 then 2297 else 4421) else (if q < 4642143707083 then 311 else (if q < 4642980580991 then 349 else 1582937)))))

private def factor237 (q : ℕ) : ℕ :=
  (if q < 5085202481143 then (if q < 5045308325887 then (if q < 4934879747263 then (if q < 4642993864703 then 647 else 17) else (if q < 5044675851073 then 29 else (if q < 5044697902591 then 67 else 23))) else (if q < 5045367941377 then (if q < 5045340119167 then 79 else 27581) else (if q < 5058238795871 then 5813 else (if q < 5085202395901 then 1090711 else 53)))) else (if q < 5318243254271 then (if q < 5098067447807 then (if q < 5085241278463 then 46181 else 73) else (if q < 5098380028871 then 1019 else (if q < 5318201252831 then 104161 else 1993))) else (if q < 5342939316223 then (if q < 5342279458303 then 23 else 41) else (if q < 5342947385527 then 23 else (if q < 5342947606783 then 19 else 157)))))

private def factor238 (q : ℕ) : ℕ :=
  (if q < 6271409617651 then (if q < 5714453987327 then (if q < 5713407639487 then (if q < 5434432657151 then 19 else 19) else (if q < 5713407639551 then 251 else (if q < 5714443086097 then 9013 else 317))) else (if q < 5888380186207 then (if q < 5888002377871 then 263 else 46601) else (if q < 5888380239871 then 17 else (if q < 6267766640767 then 294347 else 53)))) else (if q < 6287814293503 then (if q < 6271456773367 then (if q < 6271439615743 then 79 else 23) else (if q < 6274929266303 then 139 else (if q < 6274929266687 then 661 else 18973))) else (if q < 6545478465023 then (if q < 6544331636351 then 193 else 84457) else (if q < 6579770823697 then 37 else (if q < 6579835502623 then 19 else 19)))))

private def factor239 (q : ℕ) : ℕ :=
  (if q < 7090936692703 then (if q < 6597048795151 then (if q < 6595861807103 then (if q < 6595727589343 then 1544729 else 129229) else (if q < 6596214131687 then 31 else (if q < 6596239294207 then 23 else 61417))) else (if q < 6796593500161 then (if q < 6597050892287 then 67 else 8971) else (if q < 7085854362583 then 29 else (if q < 7089692606047 then 455761 else 103)))) else (if q < 7142510174977 then (if q < 7141649813761 then (if q < 7141648504831 then 31 else 257) else (if q < 7142474204287 then 3583 else (if q < 7142508081157 then 163 else 179))) else (if q < 7146805133311 then (if q < 7146805133287 then 571 else 23) else (if q < 7194528567103 then 67 else (if q < 7247229231103 then 97 else 263)))))

private def factor240 (q : ℕ) : ℕ :=
  (if q < 8383775055871 then (if q < 8301166698157 then (if q < 7619271982591 then (if q < 7618298298367 then 23 else 29) else (if q < 8013419187391 then 19699 else (if q < 8013419187601 then 151 else 79))) else (if q < 8383443765247 then (if q < 8301232259071 then 17 else 139) else (if q < 8383695421567 then 209357 else (if q < 8383712073727 then 1394633 else 569729)))) else (if q < 8726295691261 then (if q < 8383776161791 then (if q < 8383775113213 then 31 else 67) else (if q < 8725775255551 then 2157709 else (if q < 8726295690751 then 103 else 5939))) else (if q < 8727373543423 then (if q < 8727373541407 then 641 else 24023) else (if q < 8794985725951 then 17 else (if q < 8796023816191 then 23 else 20333)))))

private def factor241 (q : ℕ) : ℕ :=
  (if q < 10713763537933 then (if q < 10090726259461 then (if q < 9285987728777 then (if q < 8796093022207 then 47 else 431) else (if q < 9868592282371 then 17 else (if q < 10090603160983 then 19 else 257))) else (if q < 10634538909047 then (if q < 10116477591743 then 41 else 107) else (if q < 10685864837071 then 29 else (if q < 10685895409663 then 881 else 19)))) else (if q < 10720207699931 then (if q < 10718275436543 then (if q < 10713795688447 then 5081 else 17) else (if q < 10720153706491 then 503 else (if q < 10720207699447 then 59 else 61))) else (if q < 11339619630341 then (if q < 11339617009663 then 233 else 19) else (if q < 11428907974591 then 131 else (if q < 11776760372407 then 414629 else 457)))))

private def factor242 (q : ℕ) : ℕ :=
  (if q < 13088663272703 then (if q < 12549894438911 then (if q < 12451812762821 then (if q < 12381316971703 then 31 else 131) else (if q < 12542512762903 then 47 else (if q < 12549894438901 then 227 else 43))) else (if q < 12575592611941 then (if q < 12574081028191 then 31 else 127) else (if q < 13056968235007 then 2339 else (if q < 13088663007103 then 233 else 17)))) else (if q < 13091060312111 then (if q < 13090956930047 then (if q < 13088663273471 then 37 else 233) else (if q < 13091060312101 then 59 else (if q < 13091060312107 then 283 else 23))) else (if q < 13158152438791 then (if q < 13091060318207 then 145601 else 1087) else (if q < 13158173302783 then 53 else (if q < 13159742138383 then 107 else 83)))))

private def factor243 (q : ℕ) : ℕ :=
  (if q < 13615417737223 then (if q < 13194139527103 then (if q < 13192478449663 then (if q < 13191723614207 then 17 else 19) else (if q < 13192478588287 then 79 else (if q < 13194085007407 then 2129 else 2069))) else (if q < 13594846527487 then (if q < 13194139527167 then 13649 else 29) else (if q < 13595680077823 then 212837 else (if q < 13615410027391 then 43 else 23)))) else (if q < 14291033915383 then (if q < 14181870005887 then (if q < 14179385212063 then 17 else 89) else (if q < 14181982011391 then 29 else (if q < 14284952027263 then 197 else 1967107))) else (if q < 14293623037951 then (if q < 14293610266591 then 19 else 19) else (if q < 14494474435633 then 2311333 else (if q < 15096564846463 then 149 else 2977231)))))

private def factor244 (q : ℕ) : ℕ :=
  (if q < 17590021781503 then (if q < 16767504343423 then (if q < 16387622832127 then (if q < 15619453011871 then 19 else 19) else (if q < 16757822130817 then 4289 else (if q < 16757854828543 then 193357 else 19))) else (if q < 17454747090943 then (if q < 16767518769151 then 89 else 43) else (if q < 17588825908063 then 17 else (if q < 17589937897471 then 59 else 17)))) else (if q < 20179558784863 then (if q < 17590038560767 then (if q < 17590021783423 then 6947 else 23) else (if q < 17592152489983 then 587 else (if q < 17592186036223 then 67 else 17))) else (if q < 20369915377663 then (if q < 20340809583607 then 23 else 19) else (if q < 21371789542111 then 23 else (if q < 22679239260683 then 907 else 29)))))

private def factor245 (q : ℕ) : ℕ :=
  (if q < 26319358395391 then (if q < 25085830234111 then (if q < 24903625525643 then (if q < 24762633943423 then 19 else 197) else (if q < 25071066563071 then 5059 else (if q < 25085026025503 then 19 else 2036831))) else (if q < 26177326545407 then (if q < 25151246172223 then 53 else 103) else (if q < 26177326546927 then 23 else (if q < 26182120624207 then 83 else 661)))) else (if q < 26388199309183 then (if q < 26319558017023 then (if q < 26319542812543 then 457 else 19) else (if q < 26319559589887 then 17 else (if q < 26388070662133 then 83 else 97))) else (if q < 27186374000647 then (if q < 26388199368703 then 947 else 34019) else (if q < 27189693054967 then 43 else (if q < 27191360153983 then 151 else 73)))))

private def factor246 (q : ℕ) : ℕ :=
  (if q < 33466289422333 then (if q < 30477087924223 then (if q < 28570121928703 then (if q < 28570040699911 then 263 else 79) else (if q < 28570122439687 then 5483 else (if q < 30238985682943 then 109 else 14401))) else (if q < 32775236040961 then (if q < 30477087932413 then 331 else 67) else (if q < 33466120865791 then 17 else (if q < 33466289420287 then 2591 else 349)))) else (if q < 33535100321791 then (if q < 33534772691473 then (if q < 33533775060991 then 19 else 79) else (if q < 33534848294911 then 1627 else (if q < 33535008702463 then 149 else 31))) else (if q < 34905182763007 then (if q < 34903102060543 then 41351 else 29) else (if q < 34909218480127 then 43 else (if q < 35177929637887 then 116741 else 559201)))))

private def factor247 (q : ℕ) : ℕ :=
  (if q < 42855183548383 then (if q < 39474369129487 then (if q < 35180077105153 then (if q < 35179959689311 then 107 else 937) else (if q < 37143950915111 then 13691 else (if q < 39474369111103 then 71 else 7001))) else (if q < 42743514527743 then (if q < 42743459348287 then 83 else 19) else (if q < 42849788401933 then 113 else (if q < 42855116603407 then 17 else 67)))) else (if q < 49034840193007 then (if q < 43483423306901 then (if q < 42880830799727 then 3621721 else 257) else (if q < 45715631895547 then 19 else (if q < 45715631895551 then 43 else 14887))) else (if q < 50199577755647 then (if q < 50199181298687 then 23 else 5039) else (if q < 50296324112767 then 43 else (if q < 52364141379457 then 17 else 1801)))))

private def factor248 (q : ℕ) : ℕ :=
  (if q < 60544453789711 then (if q < 52776558132223 then (if q < 52776141324271 then (if q < 52639119155263 then 17 else 17) else (if q < 52776141324287 then 257 else (if q < 52776340029631 then 47 else 31))) else (if q < 57174441066367 then (if q < 52776558133183 then 67 else 17) else (if q < 57174492151807 then 46649 else (if q < 60477971361823 then 61 else 242887)))) else (if q < 66932578844671 then (if q < 60946735153153 then (if q < 60544543350271 then 41 else 7477) else (if q < 60954175864831 then 97 else (if q < 66397698060487 then 101 else 83))) else (if q < 69806204125183 then (if q < 67070209263103 then 233 else 449) else (if q < 70359885807487 then 4007 else (if q < 70368188432383 then 7129 else 73523)))))

private def factor249 (q : ℕ) : ℕ :=
  (if q < 134139393179647 then (if q < 100343320936447 then (if q < 80724346535263 then (if q < 70368542851063 then 37 else 19) else (if q < 85699576803871 then 43 else (if q < 100343033851903 then 19 else 757))) else (if q < 108758772219871 then (if q < 105552148431907 then 37 else 357989) else (if q < 114280129298527 then 17 else (if q < 114280489758751 then 23 else 137)))) else (if q < 150496032236083 then (if q < 140719838757247 then (if q < 139620132061183 then 4259263 else 41) else (if q < 140736412516351 then 19 else (if q < 140737488355327 then 31 else 2351))) else (if q < 170974326554623 then (if q < 161452082069503 then 31 else 151) else (if q < 171399153607711 then 1873 else (if q < 171420466413631 then 38713 else 3923)))))

private def factor250 (q : ℕ) : ℕ :=
  (if q < 228560912515063 then (if q < 210556476719101 then (if q < 200568532504447 then (if q < 200568532504063 then 203309 else 157) else (if q < 200686641779443 then 47 else (if q < 210555874312183 then 19 else 1423))) else (if q < 211079657412607 then (if q < 211079655194623 then 2445721 else 400429) else (if q < 226870163393023 then 1933 else (if q < 228560325705727 then 61 else 733517)))) else (if q < 262355682035221 then (if q < 241547450908663 then (if q < 228697968607231 then 3448043 else 1389587) else (if q < 242176325725183 then 2207 else (if q < 249911248189951 then 29 else 2143))) else (if q < 281440616972287 then (if q < 281439543229951 then 7980811 else 1279661) else (if q < 281474976579583 then 19 else (if q < 322899936272383 then 19 else 37)))))

private def factor251 (q : ℕ) : ℕ :=
  (if q < 615536062889983 then (if q < 421112953438207 then (if q < 401370215529727 then (if q < 342798307215487 then 30911 else 31) else (if q < 421109734326271 then 2689 else 283)) else (if q < 536557572718591 then (if q < 483094901817343 then 347 else 8971) else (if q < 536561674354687 then 89 else (if q < 562949953421311 then 37 else 127)))) else (if q < 842225906876407 then (if q < 653459273129401 then (if q < 645803391528193 then 63409 else 27611) else (if q < 802274130017791 then 31 else (if q < 842225906484223 then 23 else 29))) else (if q < 1073123348209663 then (if q < 844423856390143 then 37 else 198689) else (if q < 1125891014918143 then 23 else (if q < 1125896685617023 then 17 else 2339)))))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 4053075967 then (if q < 134216701 then (if q < 12965023 then (if q < 1804367 then (if q < 371827 then (if q < 59711 then (if q < 9143 then factor0 q else (if q < 26623 then factor1 q else factor2 q)) else (if q < 159647 then (if q < 113401 then factor3 q else factor4 q) else (if q < 237431 then factor5 q else factor6 q))) else (if q < 909163 then (if q < 608711 then (if q < 455297 then factor7 q else factor8 q) else (if q < 747127 then factor9 q else factor10 q)) else (if q < 1360823 then (if q < 1146433 then factor11 q else factor12 q) else (if q < 1499087 then factor13 q else factor14 q)))) else (if q < 5910271 then (if q < 3145343 then (if q < 2434847 then (if q < 2080513 then factor15 q else factor16 q) else (if q < 2955247 then factor17 q else factor18 q)) else (if q < 4418663 then (if q < 3642383 then factor19 q else factor20 q) else (if q < 5095423 then factor21 q else factor22 q))) else (if q < 8971387 then (if q < 6911503 then (if q < 6242303 then factor23 q else factor24 q) else (if q < 7583423 then factor25 q else factor26 q)) else (if q < 11690857 then (if q < 10137641 then factor27 q else factor28 q) else (if q < 11967737 then factor29 q else factor30 q))))) else (if q < 47955967 then (if q < 27262897 then (if q < 20287381 then (if q < 15760351 then (if q < 14532607 then factor31 q else factor32 q) else (if q < 18478687 then factor33 q else factor34 q)) else (if q < 23783167 then (if q < 23378491 then factor35 q else factor36 q) else (if q < 25162607 then factor37 q else factor38 q))) else (if q < 38897591 then (if q < 31518847 then (if q < 29032447 then factor39 q else factor40 q) else (if q < 36974173 then factor41 q else factor42 q)) else (if q < 46861981 then (if q < 41469023 then factor43 q else factor44 q) else (if q < 47437693 then factor45 q else factor46 q)))) else (if q < 86320841 then (if q < 62542687 then (if q < 55459003 then (if q < 50331551 then factor47 q else factor48 q) else (if q < 58184053 then factor49 q else factor50 q)) else (if q < 74710543 then (if q < 67108333 then factor51 q else factor52 q) else (if q < 77795327 then factor53 q else factor54 q))) else (if q < 103066087 then (if q < 94557503 then (if q < 90127621 then factor55 q else factor56 q) else (if q < 95929087 then factor57 q else factor58 q)) else (if q < 116551723 then (if q < 115464191 then factor59 q else factor60 q) else (if q < 125097793 then factor61 q else factor62 q)))))) else (if q < 756493501 then (if q < 324598783 then (if q < 207440767 then (if q < 165874321 then (if q < 149423627 then factor63 q else (if q < 155188951 then factor64 q else factor65 q)) else (if q < 191291647 then (if q < 187649101 then factor66 q else factor67 q) else (if q < 199749631 then factor68 q else factor69 q))) else (if q < 255281503 then (if q < 232257811 then (if q < 221865023 then factor70 q else factor71 q) else (if q < 244580351 then factor72 q else factor73 q)) else (if q < 298850303 then (if q < 286897087 then factor74 q else factor75 q) else (if q < 310340311 then factor76 q else factor77 q)))) else (if q < 464958301 then (if q < 383582203 then (if q < 375318527 then (if q < 345544897 then factor78 q else factor79 q) else (if q < 378271741 then factor80 q else factor81 q)) else (if q < 412274503 then (if q < 399504407 then factor82 q else factor83 q) else (if q < 442517983 then factor84 q else factor85 q))) else (if q < 620680327 then (if q < 532579063 then (if q < 489455303 then factor86 q else factor87 q) else (if q < 591657823 then factor88 q else factor89 q)) else (if q < 663504383 then (if q < 648897373 then factor90 q else factor91 q) else (if q < 750185507 then factor92 q else factor93 q))))) else (if q < 1730987647 then (if q < 1174042087 then (if q < 872303743 then (if q < 798913057 then (if q < 765844511 then factor94 q else factor95 q) else (if q < 824549023 then factor96 q else factor97 q)) else (if q < 978901117 then (if q < 929005183 then factor98 q else factor99 q) else (if q < 1023222751 then factor100 q else factor101 q))) else (if q < 1512910591 then (if q < 1308383231 then (if q < 1244725247 then factor102 q else factor103 q) else (if q < 1441266131 then factor104 q else factor105 q)) else (if q < 1596981247 then (if q < 1531639807 then factor106 q else factor107 q) else (if q < 1610413823 then factor108 q else factor109 q)))) else (if q < 2789920127 then (if q < 2263463863 then (if q < 1957802207 then (if q < 1857402103 then factor110 q else factor111 q) else (if q < 2045514241 then factor112 q else factor113 q)) else (if q < 2493124223 then (if q < 2409603067 then factor114 q else factor115 q) else (if q < 2617225103 then factor116 q else factor117 q))) else (if q < 3221200027 then (if q < 3062229007 then (if q < 3024370303 then factor118 q else factor119 q) else (if q < 3070229951 then factor120 q else factor121 q)) else (if q < 3695296127 then (if q < 3462371281 then factor122 q else factor123 q) else (if q < 3815636863 then factor124 q else factor125 q))))))) else (if q < 97991505967 then (if q < 17179733503 then (if q < 8521777213 then (if q < 6052050943 then (if q < 4926439423 then (if q < 4294418431 then factor126 q else (if q < 4781555587 then factor127 q else factor128 q)) else (if q < 5234451007 then (if q < 5190449167 then factor129 q else factor130 q) else (if q < 5754775423 then factor131 q else factor132 q))) else (if q < 6979268503 then (if q < 6386843647 then (if q < 6127878143 then factor133 q else factor134 q) else (if q < 6442401683 then factor135 q else factor136 q)) else (if q < 7826581253 then (if q < 7429609471 then factor137 q else factor138 q) else (if q < 8123302777 then factor139 q else factor140 q)))) else (if q < 12781897727 then (if q < 10462611503 then (if q < 9638504431 then (if q < 9392336383 then factor141 q else factor142 q) else (if q < 9957162983 then factor143 q else factor144 q)) else (if q < 12103532543 then (if q < 11161042943 then factor145 q else factor146 q) else (if q < 12255756287 then factor147 q else factor148 q))) else (if q < 14779369687 then (if q < 13192036861 then (if q < 12882542207 then factor149 q else factor150 q) else (if q < 13849552183 then factor151 q else factor152 q)) else (if q < 16138600447 then (if q < 15651209351 then factor153 q else factor154 q) else (if q < 16373913601 then factor155 q else factor156 q))))) else (if q < 39889987583 then (if q < 25766461451 then (if q < 22289031103 then (if q < 19708235647 then (if q < 19125899263 then factor157 q else factor158 q) else (if q < 20925356047 then factor159 q else factor160 q)) else (if q < 24558752011 then (if q < 24207792127 then factor161 q else factor162 q) else (if q < 25565354911 then factor163 q else factor164 q))) else (if q < 32025882901 then (if q < 29485386751 then (if q < 26593275487 then factor165 q else factor166 q) else (if q < 29762554111 then factor167 q else factor168 q)) else (if q < 34502227967 then (if q < 32732348287 then factor169 q else factor170 q) else (if q < 38554040047 then factor171 q else factor172 q)))) else (if q < 59455275007 then (if q < 51069845503 then (if q < 44643831151 then (if q < 41850764407 then factor173 q else factor174 q) else (if q < 48714875137 then factor175 q else factor176 q)) else (if q < 53108277247 then (if q < 51533238271 then factor177 q else factor178 q) else (if q < 55800910657 then factor179 q else factor180 q))) else (if q < 77052030463 then (if q < 64986360247 then (if q < 62649204703 then factor181 q else factor182 q) else (if q < 68182085623 then factor183 q else factor184 q)) else (if q < 83736524351 then (if q < 79456267381 then factor185 q else factor186 q) else (if q < 96074674903 then factor187 q else factor188 q)))))) else (if q < 773737848703 then (if q < 223336535551 then (if q < 137437904893 then (if q < 110796734437 then (if q < 102259327231 then factor189 q else (if q < 103066632127 then factor190 q else factor191 q)) else (if q < 125299343101 then (if q < 118859224213 then factor192 q else factor193 q) else (if q < 130929393151 then factor194 q else factor195 q))) else (if q < 194524506047 then (if q < 159324375911 then (if q < 154195183301 then factor196 q else factor197 q) else (if q < 169857120247 then factor198 q else factor199 q)) else (if q < 206120681471 then (if q < 204015006751 then factor200 q else factor201 q) else (if q < 212433108991 then factor202 q else factor203 q)))) else (if q < 409036723723 then (if q < 308431946743 then (if q < 259914205087 then (if q < 238100376127 then factor204 q else factor205 q) else (if q < 274842190087 then factor206 q else factor207 q)) else (if q < 335007448931 then (if q < 332329334167 then factor208 q else factor209 q) else (if q < 387313041151 then factor210 q else factor211 q))) else (if q < 516410048383 then (if q < 442920599551 then (if q < 412265938943 then factor212 q else factor213 q) else (if q < 473000636183 then factor214 q else factor215 q)) else (if q < 601109486161 then (if q < 545360953471 then factor216 q else factor217 q) else (if q < 664780406767 then factor218 q else factor219 q))))) else (if q < 3935589705727 then (if q < 1644959532031 then (if q < 1047840997633 then (if q < 824627415551 then (if q < 818174492671 then factor220 q else factor221 q) else (if q < 893353197151 then factor222 q else factor223 q)) else (if q < 1274588587661 then (if q < 1160745145247 then factor224 q else factor225 q) else (if q < 1428351909871 then factor226 q else factor227 q))) else (if q < 2522353762303 then (if q < 1901999347711 then (if q < 1771682397943 then factor228 q else factor229 q) else (if q < 2181573922687 then factor230 q else factor231 q)) else (if q < 3297930903551 then (if q < 2680059592703 then factor232 q else factor233 q) else (if q < 3544846303231 then factor234 q else factor235 q)))) else (if q < 15136135837567 then (if q < 7568269229953 then (if q < 5359137718271 then (if q < 4642993864391 then factor236 q else factor237 q) else (if q < 6579839598847 then factor238 q else factor239 q)) else (if q < 12258710048251 then (if q < 8796075720703 then factor240 q else factor241 q) else (if q < 13191619431047 then factor242 q else factor243 q))) else (if q < 52639117082623 then (if q < 28569896817151 then (if q < 23552009511487 then factor244 q else factor245 q) else (if q < 35179758387583 then factor246 q else factor247 q)) else (if q < 196139360772031 then (if q < 70368207306751 then factor248 q else factor249 q) else (if q < 322899936280573 then factor250 q else factor251 q))))))))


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
    (done : smartWalk witness pick (fun t => front.contains t) 25 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 25 s done C ha Q fit

private def state0 : State := ⟨262111,[37,127,311,31231,262111],1,670950152260924227473642899827232604160,335629725463371592742964743621569801585⟩
private def state1 : State := ⟨736447,[127,8191,31231,524287,736447],1,988360444932881846877592657468876524953272320,494408304558803352105803638004382703930242415⟩
private def state2 : State := ⟨31231,[37,127,311,8191,31231],1,2559784184855802967714728436039680,1280486990104847155376785955650735⟩
private def pick2 (s : State) : Option Offer :=
  if s.den=1280486990104847155376785955650735 then some ⟨524287,25423357,25423357,872492502544043313815959928975199,[(37,386788275931762459493844102136347),(127,26769271022779443600888317575981),(311,537332072120745025001623610178660),(8191,649117583396643152748686355676436),(31231,35481612104471281666013349191385)]⟩ else none
private def state3 : State := ⟨262111,[61,311,37591,131071,262111],1,105851207863785604445121820916691212823429120,52949884760134617777735008218589713824412135⟩
private def state4 : State := ⟨9854179921,[311,499711,524287,2096893,2147483647,9854179921],1,4922348245402193724563391038843239387219291696284521794716580158155021760143032320,2462299488480881256664200852300225646332591753554062148168342342664981971826947365⟩
private def state5 : State := ⟨2147483647,[311,37591,131071,499711,524287,2096893,2147483647],1,499518811749395793563367315878732682553032412176462165749015046059458560,249873607770600523893580413580133336225147634337989082893703980571452565⟩
private def pick5 (s : State) : Option Offer :=
  if s.den=2485304807323602722531141760760407745068434797876013214890143125668925924862810795 then some ⟨12883310591,230035862695,230035862695,13204693752889799156546918931,[(37591,5583911238874795988517943128),(131071,9903595873011468038156846017),(524287,2958515797792034910892654433),(2096893,2958515797792034910892654433),(2147483647,2958515797792034910892654433),(9946247743,8553033659577211908659568449)]⟩ else none
private def state6 : State := ⟨2096893,[311,37591,131071,499711,524287,2096893],1,232606572913655915094244906622326319363448960788763205403934720,116356465912869661024981213084009731798040385421379221749996395⟩
private def pick6 (s : State) : Option Offer :=
  if s.den=116356465912869661024981213084009731798040385421379221749996395 then some ⟨7390691327,49813265845,49813265845,26412649492830279073740362836,[(311,45236108222791247884068608385),(37591,34531779375197207020690830601),(131071,34531779375197207020690830601),(499711,23188161058986001348534431162),(524287,13662319109121180467077428476),(2096893,29514540194060112721688380233)]⟩ else none
private def state7 : State := ⟨2147483647,[311,499711,524287,1048447,4811647,1073733343,2147483647],1,173208310594372986169419194207336713287242073624955195440863638892346504539740232758755569172480,86643754834197325863622783729621212343908013259101740002644857255851302490957920339834690128385⟩
private def state8 : State := ⟨33554167,[311,499711,524287,1048447,4811647,33554167],1,75117723906480878223480284803065358619658126286189333884276101796882064343040,37576035702987713434389904226682509932537327695333308663378165594656255913185⟩
private def pick8 (s : State) : Option Offer :=
  if s.den=259932821733902424415648119802680833383943319547626997325953996484678784369274165068376675927265 then some ⟨3221219327,91078045373,91078045373,7472324763390560152911388007,[(311,46780160045041641217177619921),(499711,21644109236735608015425419626),(1048447,79237910696394224121581550991),(4811647,14212331047164074113286452382),(33554167,7472324763390560152911388007),(2147483647,7472324763390560152911388007),(3221219327,52818875778115766167059628722)]⟩ else none
private def state9 : State := ⟨4194271,[311,37591,499711,524287,1048447,4194271],1,465266835513719540574854414666949238334971533928471075340943360,232739844446444213422863721507526889449437165082678825189735065⟩
private def pick9 (s : State) : Option Offer :=
  if s.den=3904718961669528267886441039792814501713976565593312780433194907021895 then some ⟨16777183,200452761,200452761,5565162945734322190067319676871,[(311,5565162945734322190067319676871),(37591,3395137739419198755395288443364),(499711,10639974203868356764326386018562),(1048447,3395137739419198755395288443364),(4194271,20282570392060316055143472046468),(16777183,3395137739419198755395288443364)]⟩ else none
private def state10 : State := ⟨1073733343,[311,8191,499711,1048573,4811647,1073733343],1,80666097979679409092414141677050354618720476621346033313154511511613321183901914234880,40351491200707928822645948533420402441889100597550832271799225207900306437200314622845⟩
private def state11 : State := ⟨4811647,[311,8191,499711,1048573,4194271,4811647],1,2238969280263797996151224190019565923245951202515873183990605823344640,1119996556802029931746167642329954536973496551278197704640066638984245⟩
private def state12 : State := ⟨524287,[311,8191,37591,131071,499711,524287],1,105803152992005283331899406749643692299625493954560,52925841361284042903938734771034010856241955114745⟩
private def state13 : State := ⟨1048447,[61,311,37591,131071,524287,786431,1048447],0,174576950790549962437397931868092479849166294902038855680,87328493244635305524690570713436990419317947195440583815⟩
private def pick13 (s : State) : Option Offer :=
  if s.den=768048640056001707862792182180582812638140449183458173458022884251445 then some ⟨4811647,439122349,439122349,1549829416315763347601215384425,[(61,85119641923893259356547862563745),(311,1549829416315763347601215384425),(37591,10393453164440366116656304352634),(524287,40564901414425672137713545389419),(786431,1549829416315763347601215384425),(2096893,1549829416315763347601215384425),(4194271,20282570392060316055143472046468)]⟩ else none
private def state14 : State := ⟨4194271,[61,37591,955391,1048447,1048573,4194271],0,932745158663056220597627023921409552018684823065449350794670495498240,466585938940847984934359834634517565858401307852241333994394805537845⟩
private def state15 : State := ⟨1048573,[61,37591,131071,955391,1048447,1048573],0,222385472058811689036292120282473228254792446237499463743569920,111243631835150371765286466857892006944329850849466172785305195⟩
private def state16 : State := ⟨2096893,[61,37591,131071,524287,955391,2096893],0,444717074853362640948628069423423065504298935278516538200555520,222460422774288455359833636140779653984526259914464392512773995⟩
private def pick16 (s : State) : Option Offer :=
  if s.den=4489551981137518650352296962580767076829271752109268431349360528098923466315 then some ⟨4811647,125752441,125752441,5411940543101480844628290077197,[(61,85119641923893259356547862563745),(524287,40564901414425672137713545389419),(955391,5411940543101480844628290077197),(2096893,5411940543101480844628290077197),(4194271,20282570392060316055143472046468),(4811647,5411940543101480844628290077197)]⟩ else none
private def state17 : State := ⟨1048573,[61,311,37591,131071,1048447,1048573],1,232768823748588735342448042565222681637267683042666741760,116437805919409301286370153013679223421960067500600458645⟩
private def pick17 (s : State) : Option Offer :=
  if s.den=116437805919409301286370153013679223421960067500600458645 then some ⟨4194271,23605081,23605081,66720755604715458556283018316123,[(61,85119641923893259356547862563745),(311,28831281444951488492106814412691),(37591,141441147965140604052490398267773),(131071,28831281444951488492106814412691),(1048447,41465439503266019904988134383353),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=4927430747743396519075288633600486791326378382174912603180575300615426014945 then some ⟨6291437,119611041,119611041,31420763104573997887447501652310,[(61,85119641923893259356547862563745),(311,8341281405290161730745133935161),(1048573,5689815322666382670532473794485),(2096893,22672351647276035362287202211372),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747)]⟩ else none
private def state18 : State := ⟨524287,[61,311,8191,37591,131071,524287],1,211728261462613031770098390172026471847034880,105912900378987140375014227765716605910700295⟩
private def pick18 (s : State) : Option Offer :=
  if s.den=101188231805980903030025218079315753837629865540345 then some ⟨1048573,13412299,13412299,50741840294633822801501011486811,[(61,85119641923893259356547862563745),(8191,50741840294633822801501011486811),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,50741840294633822801501011486811),(955391,178085488039151772737626450876249)]⟩ else 
  if s.den=111044062663647930364762542058282278317255992191865 then some ⟨2096893,14523333,14523333,111789628636548484282815964340143,[(61,85119641923893259356547862563745),(311,46860092916817160835377747991012),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,104556623999374905887558135981417),(1048447,54093097553990739230635576349738)]⟩ else none
private def state19 : State := ⟨131071,[61,311,8191,37591,131071],1,403839610028482497730442791313221877760,202013211044689531449405054418127105785⟩
private def pick19 (s : State) : Option Offer :=
  if s.den=100948223704352850450113649148336714158928135 then some ⟨955391,19168825,19168825,35503727215511484242083133153104,[(311,35503727215511484242083133153104),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,35503727215511484242083133153104)]⟩ else 
  if s.den=193001603713196976140978544345588873723036935 then some ⟨955391,6521921,6521921,104350349205682946317005252725928,[(61,104350349205682946317005252725928),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(955391,178085488039151772737626450876249)]⟩ else none
private def state20 : State := ⟨262111,[61,311,37591,262111],1,807580626402172885476088111241845800960,403978643331740947865927689714656284185⟩
private def state21 : State := ⟨195071,[61,8191,46027,131071,195071],0,96456283176082987617920799819580419059220480,48250439334777284886376792348150634481140795⟩
private def pick21 (s : State) : Option Offer :=
  if s.den=244595392009386183144930671105529994563652995190544086789687021498575768845 then some ⟨4194271,114475601,114475601,5945063645849537203362218774144,[(61,85119641923893259356547862563745),(46027,5945063645849537203362218774144),(195071,54512591158079882059489984883990),(1048573,5945063645849537203362218774144),(2096893,5945063645849537203362218774144),(4194271,20282570392060316055143472046468)]⟩ else none
private def state22 : State := ⟨499711,[127,46027,131071,262111,499711],1,64765283235561881662194891658620540927138028584960,32397591018898300478538609847383344890718256019045⟩
private def state23 : State := ⟨524287,[61,127,46027,131071,524221,524287],1,35621126618557608633410235273511215429147437766153338880,17818753211427260725216585064879561914867638139401266065⟩
private def state24 : State := ⟨131071,[61,127,8191,46027,131071],1,494465034326212822024282315348078755840,247348090360829056530067474653590920645⟩
private def pick24 (s : State) : Option Offer :=
  if s.den=129681388251007983560979486083707223012205115 then some ⟨524287,8666197,8666197,865385010543693560681496401286239,[(61,85119641923893259356547862563745),(127,78530955832399947396389582981271),(8191,649117583396643152748686355676436),(46027,78530955832399947396389582981271),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state25 : State := ⟨46027,[61,127,8191,46027],1,3772468828782751632875689051422720,1887130565577656816001003079655995⟩
private def pick25 (s : State) : Option Offer :=
  if s.den=1887130565577656816001003079655995 then some ⟨262111,3138173,524286,865385010543693560681496401286239,[(61,1361919380924690174154508044392821),(127,216866544273332581386287248938646),(8191,649117583396643152748686355676436),(46027,216866544273332581386287248938646)]⟩ else none
private def state26 : State := ⟨75883,[37,8191,48767,75883],0,303311387847748949447485887114777722880,151725931381359557256964758919626821285⟩
private def state27 : State := ⟨184111,[61,8191,48767,131071,184111],0,96456283176082987617920799819580419059220480,48250483508877329773396252168574334755270495⟩
private def state28 : State := ⟨499711,[37,311,48767,131071,262111,499711],0,68620694638739068499650657782384777525303453941760,34326228544519812706387389715326733879802228936945⟩
private def state29 : State := ⟨736447,[61,48767,131071,524221,524287,736447],0,27794737646941079325346405661097519264778595919676256487997440,13903757398414314655267508394427953578497360914873988402515155⟩
private def pick29 (s : State) : Option Offer :=
  if s.den=90065515250369334329444575029424036759057316891802557124610574476496337881611445 then some ⟨4194271,110880209,110880209,6137837761848707616764586138754,[(61,85119641923893259356547862563745),(48767,6137837761848707616764586138754),(524221,6137837761848707616764586138754),(1048573,6137837761848707616764586138754),(1472893,57757492343033541217338229044812),(4194271,20282570392060316055143472046468)]⟩ else none
private def state30 : State := ⟨131071,[37,61,311,8191,48767,131071],0,523900034631544861920574431973909463040,262072790375791396350007615887015630545⟩
private def pick30 (s : State) : Option Offer :=
  if s.den=137401357047752543818156442910555763891546415 then some ⟨524287,3778015,3778015,180138176752044903719744155294126,[(37,462060174026253742247733856157503),(61,180138176752044903719744155294126),(311,462060174026253742247733856157503),(8191,649117583396643152748686355676436),(48767,218053822881483216715831994012193),(131071,180138176752044903719744155294126),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=55589988101801213115916466964366111497656980689063794637426414128205 then some ⟨1048573,15015153,15015153,45325194744394341298203835476305,[(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(499711,45325194744394341298203835476305),(736447,462060174026253742247733856157503),(1048447,324558791698321576374343177838218),(1048573,45325194744394341298203835476305)]⟩ else none
private def state31 : State := ⟨48767,[37,61,311,8191,48767],0,3997040059139593978275866943160320,1999471968442991938338821065582895⟩
private def state32 : State := ⟨75883,[37,127,8191,75883],1,6219475636641833773119379246940160,3111241851689863170934540958427355⟩
private def pick32 (s : State) : Option Offer :=
  if s.den=3111241851689863170934540958427355 then some ⟨195071,1060903,524286,865444440095649442427159967548951,[(37,641495720006331329939447069961662),(127,641495720006331329939447069961662),(8191,2596544622188165591130079326300622),(75883,1121079451261777095134844900296076)]⟩ else 
  if s.den=407793580742842055677561217962031847205 then some ⟨262111,3410897,524286,946796098876603908639420886179362,[(37,280937703719384031252010824897977),(127,280937703719384031252010824897977),(8191,649117583396643152748686355676436),(75883,1121079451261777095134844900296076),(131071,199526615386473683294086340004854)]⟩ else 
  if s.den=56039560640444105795441440420544129498608160799685 then some ⟨524287,2760533,2760533,865385010543693560681496401286239,[(37,246533815694967938049191665110882),(127,246533815694967938049191665110882),(75883,1121079451261777095134844900296076),(131071,246533815694967938049191665110882),(262111,246533815694967938049191665110882),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=29377114518494249584192107338698064109889868662571670385 then some ⟨524287,6467029,6467029,865385010543693560681496401286239,[(37,105236072676011956483688137916737),(127,105236072676011956483688137916737),(75883,1121079451261777095134844900296076),(131071,162260592151167408613834878265715),(524221,105236072676011956483688137916737),(524287,649039583206376793321535588270083)]⟩ else none
private def state33 : State := ⟨8191,[37,61,127,311,8191],1,81960303049942461824882442240,41000511994647854867816783185⟩
private def pick33 (s : State) : Option Offer :=
  if s.den=2961179977789452022118331531970255 then some ⟨195071,1088443,524286,1143979815001303947861532596716368,[(127,863921844212313101026506920612904),(311,863921844212313101026506920612904),(8191,2596485192636209709384415760037910),(72223,665201897161381871063807929489149)]⟩ else 
  if s.den=5373978107650488985379613588841135 then some ⟨195071,1127075,524286,1131642712022149726703083678186450,[(37,603832694223434045584144102977652),(61,1361919380924690174154508044392821),(127,870090395701890211605731379877863),(311,870090395701890211605731379877863),(8191,2596485192636209709384415760037910),(131071,603832694223434045584144102977652)]⟩ else 
  if s.den=388124820868841265991071832226873293105 then some ⟨262111,1768387,524286,1025529391611316270895723417628775,[(127,384850563729476029244022498957263),(311,384850563729476029244022498957263),(8191,649117583396643152748686355676436),(72223,544994944797098739458249515299799),(131071,384850563729476029244022498957263)]⟩ else 
  if s.den=989408483377639177587226037455130205985 then some ⟨195071,2414201,524286,865444440095649442427159967548951,[(61,1361919380924690174154508044392821),(127,281900609701461032833119203771160),(8191,2596544622188165591130079326300622),(131071,281900609701461032833119203771160),(184111,281900609701461032833119203771160)]⟩ else 
  if s.den=1048307283437488536866986602388829045585 then some ⟨195071,1193365,524286,570290509476880021558156318363231,[(37,570290509476880021558156318363231),(61,1361919380924690174154508044392821),(311,570290509476880021558156318363231),(8191,2596485192636209709384415760037910),(131071,570290509476880021558156318363231),(195071,570290509476880021558156318363231)]⟩ else 
  if s.den=101731784922752853070185829016817985729044655 then some ⟨524221,4481641,524286,865385010543693560681496401286239,[(127,151856146853770064788042865294998),(311,356171162479132567290189982553479),(72223,151856146853770064788042865294998),(131071,162260592151167408613834878265715),(262111,151856146853770064788042865294998)]⟩ else 
  if s.den=183955090631617989437117012650343333400804395 then some ⟨524287,21591517,21591517,31520005465196212333146819413548,[(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(227651,747378913995221762006616738007974),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=193004902260959452011117770352409704411699935 then some ⟨195071,7856485,524286,86624582601745809598917227597779,[(61,1361919380924690174154508044392821),(8191,2596485192636209709384415760037910),(131071,162260592151167408613834878265715),(184111,86624582601745809598917227597779),(195071,86624582601745809598917227597779)]⟩ else 
  if s.den=403795205356517024390892987548992613592953095 then some ⟨524287,7063401,7063401,865385010543693560681496401286239,[(311,350260027406556337503741777189720),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(499711,96350856172809235512290639433262),(524287,649039583206376793321535588270083)]⟩ else none
private def state34 : State := ⟨9397,[61,311,9397],1,94026236335859284207793602560,47037212942706127724682494395⟩
private def state35 : State := ⟨311,[37,61,127,311],1,10004919805901179421982720,5005556341673526415311535⟩
private def state36 : State := ⟨67108351,[61,383,1523,30781,1048573,67108351],0,42995460073233884153574729919515699154210301621525879162142720,21507560127059912783268606073725670519857262222755783533168765⟩
private def state37 : State := ⟨4194271,[61,1523,30781,524287,1568767,4194271],0,4020335111551913239780592613538648937196622892983584754237440,2011086915040351709579022389995105622230161884270723879735135⟩
private def state38 : State := ⟨524287,[61,383,1523,30781,131071,524287],0,611008063532076969745047060588311142787071344640,305644023125289229356702294820122439033799389055⟩
private def pick38 (s : State) : Option Offer :=
  if s.den=305644023125289229356702294820122439033799389055 then some ⟨4194271,65107713,65107713,10452904924519110768439204965832,[(61,85119641923893259356547862563745),(383,72840610064480818661246162501498),(1523,73000836219729071668435420121672),(30781,10452904924519110768439204965832),(131071,10452904924519110768439204965832),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=1281953862517729981303165090797489762488732797331103905 then some ⟨4666471,42978043,42978043,15835172714631909296725055974828,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1523,27274050031274085020687000827704),(30781,15835172714631909296725055974828),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=8044395129102872231186328112333527358743460794983146313813855 then some ⟨16777183,111911947,111911947,6081251842056477910501809202404,[(61,21279906488690295119593243647405),(1523,27274050031274085020687000827704),(30781,6081251842056477910501809202404),(131071,10141282475904666512092000695347),(1568767,13556920039665645979016505735407),(16777183,6081251842056477910501809202404)]⟩ else none
private def state39 : State := ⟨30781,[61,383,1523,30781],0,8891337544367371734479777814533898240,4447748331544979625949126453105209215⟩
private def state40 : State := ⟨131071,[383,1523,15391,31231,131071],0,1182442378163396753354736492965113658081280,591493509901015595945804498249046921873515⟩
private def state41 : State := ⟨31231,[383,1523,15391,31231],0,9021319413478063608968631690712842240,4512771779425010841038860604169090965⟩
private def state42 : State := ⟨524287,[13,1531,9397,499711,524287],1,46448762137085226311268110441603951902064640,23235025604195281949143977968989647768192145⟩
private def state43 : State := ⟨524287,[13,61,1531,9397,524287],1,92951064087084613359831483817887006720,46496926431868183708471452437488163695⟩
private def pick43 (s : State) : Option Offer :=
  if s.den=48755421639443316995743036296734276270157235 then some ⟨1910687,14994389,14994389,54086597546400927143401698345461,[(13,47738506526715870566020608719123),(61,85119641923893259356547862563745),(1531,219402937337260608670663123095413),(9397,141452436770617964044932330615863),(1048573,54086597546400927143401698345461)]⟩ else none
private def state44 : State := ⟨9397,[13,61,1531,9397],1,177290085004967905730879752765440,88686018214962766020274110243985⟩
private def state45 : State := ⟨378246751,[127,1531,31231,33554167,378246751],0,53107065670796536220334958629403388591656758839601463196540250473103360,26565674422266856723071143146617737882909578004049060259721644248393515⟩
private def state46 : State := ⟨33554167,[13,127,1531,31231,909247,33554167],0,140403229875709643159962834603278731106346046930765087433031680,70233714769613068594662279456348160100678770943492017621379765⟩
private def state47 : State := ⟨31231,[13,127,1531,14207,31231],0,8371085003905750120496634615488839680,4187494026436036073453593777906111085⟩
private def state48 : State := ⟨524287,[13,61,127,48991,56827,524287],0,391236544467464842941503356768617879705873285120,195707934414421220550663255022075398799211472065⟩
private def state49 : State := ⟨909247,[127,48991,101503,131071,524287,909247],0,83282255852864644407223872075473699233679198247338335272960,41660173260049285367414603442359796839629176284999107316045⟩
private def state50 : State := ⟨56827,[13,61,127,1531,56827],0,15231557972654840159054263317398814720,7619439756661029808400223291507494945⟩
private def state51 : State := ⟨14207,[13,61,127,1531,14207],0,268029104889400298427786712842240,134081330294772375955095699078035⟩
private def state52 : State := ⟨756470783,[127,1531,4194271,63963007,756470783],0,29256403891436003014803300127202443866896227499924678399104793966105969295360,14634890675428348042730344781489970326756522918927773206672024118212255938735⟩
private def state53 : State := ⟨63963007,[127,1531,246247,4194271,63963007],1,38674862942804679439944239971073944168207595311340772678280717271040,19346273516856166595307018990963422742999081458150344990484614814545⟩
private def pick53 (s : State) : Option Offer :=
  if s.den=41545806007837796614529490227412391115738411167398780734474080919329325245615 then some ⟨2147483647,14898889487,14898889487,106536059246005282636970258626,[(127,159704012702132058033561455671),(1531,211965090699263481226495689638),(246247,45678889989465489813170342826),(4194271,104740703209292388280465069597),(63963007,45678889989465489813170342826),(2147483647,45678889989465489813170342826)]⟩ else none
private def state54 : State := ⟨94558847,[61,127,524287,3135487,67108351,94558847],0,3009382154844545728443485249531335220456660624309172997869893133417924526080,1505379102996786011496183604559417804321417872210646822021600860833457327055⟩
private def state55 : State := ⟨536866807,[61,127,246247,524287,100335583,536866807],1,1714339003059262525643120597434860422757695710098486207991914216574067705203780485120,857561444387371082339210648596631424993108383766618615387189183653442606428383122265⟩
private def pick55 (s : State) : Option Offer :=
  if s.den=857561444387371082339210648596631424993108383766618615387189183653442606428383122265 then some ⟨1512941567,7085964139,2147483646,105637751572628700745406681269,[(61,332498518417543057419157091566),(127,159704012702132058033561455671),(246247,96044055613569755172415954400),(524287,105637751572628700745406681269),(100335583,96044055613569755172415954400),(536866807,96044055613569755172415954400)]⟩ else none
private def state56 : State := ⟨100335583,[61,127,246247,524287,67108351,100335583],1,3193229638177338252662326253246150435803615018975965837679267027016629616640,1597344878107487621858526725040446437943235301873707784260890585573942190895⟩
private def pick56 (s : State) : Option Offer :=
  if s.den=1597344878107487621858526725040446437943235301873707784260890585573942190895 then some ⟨805304831,5184984853,2147483646,224914414785097168427835108757,[(61,433119991507598491798731194010),(127,159704012702132058033561455671),(246247,224914414785097168427835108757),(524287,231878314360885069130437513475),(67108351,131256841270829634750863411031),(100335583,131256841270829634750863411031)]⟩ else 
  if s.den=885209106692133147239236501975143924595565172668406895305909278835664030505931713645128538701248035065 then some ⟨2147483647,14204583161,14204583161,117009463261226674534285989749,[(127,159704012702132058033561455671),(524287,94266039884030726956527372790),(100335583,70655053456593877396865768080),(480674143,176981834811281027381295832889),(536866807,47911630079397929819107151121),(2147483647,47911630079397929819107151121)]⟩ else none
private def state57 : State := ⟨3135487,[61,127,131071,246247,524287,3135487],1,474240450909238089896054190506846815929963908259876679188480,237228655600748023899296522760445505014009266152558015060815⟩
private def pick57 (s : State) : Option Offer :=
  if s.den=15920023887313114250390379702487465866852393750218282822564459366065 then some ⟨180252803,2128958195,2128958195,552490353371325612734828973587,[(61,715178365474928180708157257956),(127,442191933594760942683901613614),(246247,700676315224490276727294335077),(524287,425758375539734273480923314749),(3135487,412344769201817943531974330920),(67108351,1267660295320767004035539524237)]⟩ else none
private def state58 : State := ⟨3145721,[61,127,1531,131071,246247,3145721],0,475788336525322457819642550145170123279323003442869431173120,238002952563681710205948535865245620370352115231442819471145⟩
private def state59 : State := ⟨63463423,[1531,246247,16777183,33554167,63463423],1,22664131685426858941315548142395910080727365988452679568837323053596418935158210560,11337247481152842115279944309818385126028530706787882054060583227415668444013176185⟩
private def state60 : State := ⟨33554167,[61,127,1531,246247,16777183,33554167],1,357121161401988946283697963450505130021465056604142246860763816550402621440,178642231150261814829621533490533360074645370244020434480197880713362537095⟩
private def state61 : State := ⟨4194271,[61,127,1531,246247,524287,4194271],1,634380818716573580184170056375764604534988359523292539781120,317335479482200058538953064010463614985682816977061508590895⟩
private def state62 : State := ⟨524287,[61,127,1531,131071,246247,524287],1,151249327348482306389325741481659893429655577779240960,75659269389650801900724360445584850140985839250029745⟩
private def pick62 (s : State) : Option Offer :=
  if s.den=7501762339934338232352434808392186957185693251390958900771786341545 then some ⟨31981567,524895445,524895445,1296571994146142622606963592271,[(61,4317795259924597133452705525358),(127,8353462570863494311002044181114),(1531,3418145781124939666684834178309),(131071,12088808235612869971200652694330),(5909927,7197262633662841713743171471808),(16777183,1296571994146142622606963592271)]⟩ else 
  if s.den=10148944834149380947329225233256792523460928899956295615258975883985 then some ⟨18665951,216784149,216784149,7477023374944965632008478193242,[(127,8226020622803876653051739518491),(1531,4299727863530377773481029879316),(131071,12216250183672487629150957356952),(246247,3334727257208631521703282240198),(7995391,3426130096798596662679500618523),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=162289554223964072014314175604683286005101076095772032754866541645085542285 then some ⟨49938431,347732753,347732753,4967979399508447218594141388779,[(127,3418145781124939666684834178309),(1531,4075864705055780317587418005201),(131071,10141282475904666512092000695347),(246247,2887000940259436609916058491969),(15990781,1957148781558339219563678014719),(16777183,3380408316876509177339177084637)]⟩ else none
private def state63 : State := ⟨246247,[61,127,1531,131071,246247],1,288485197731937992838527186358756815776168017920,144308879277286680579004172229303511513704973135⟩
private def state64 : State := ⟨11819887,[127,1531,131071,499711,1048573,11819887],0,2810262780441172848919239456422035214209640264561608258195367589020958720,1405773909017736091310584292706479118283097412202484297586237323037148205⟩
private def state65 : State := ⟨524287,[127,1531,30781,131071,499711,524287],1,306930833419823877921537413206536616197979468191498240,153535958472475976838754871663913270207564659538884185⟩
private def pick65 (s : State) : Option Offer :=
  if s.den=118932939800332785864245935067440079442645890963465581150330567715 then some ⟨33292033,620068005,620068005,1097564667672019179455565063164,[(127,3418145781124939666684834178309),(1531,3418145781124939666684834178309),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(738743,3598620927283314684820715858861),(1048573,1097564667672019179455565063164)]⟩ else none
private def state66 : State := ⟨131071,[61,127,1531,30781,131071],1,1171523008235348075267726789085624312791040,586033045183440531576036143503488414127705⟩
private def state67 : State := ⟨195967,[61,127,30781,195967],1,1751564185164372952377821986416104319221760,876190292020838252942001471980438953325785⟩
private def state68 : State := ⟨30781,[61,127,1531,30781],1,8938011232264313318387808144268984320,4471111421927356406650106762773522855⟩
private def state69 : State := ⟨123127,[127,1531,31231,123127],1,1116607867224316134239552095847235673128960,558562732702126150585325036042145011445835⟩
private def state70 : State := ⟨524287,[127,1531,31231,131071,492511,524287],1,306930833419823877921537413206536616197979468191498240,153536025849564873580601476850083816675861781138620435⟩
private def pick70 (s : State) : Option Offer :=
  if s.den=1586963764743358984578156404987929722253516960123025543384264496154798458384305 then some ⟨2001564703,15221370129,2147483646,44711134942133363776818071413,[(127,159704012702132058033561455671),(492511,168679988422063425699818419909),(749543,55418268031378515075243322631),(1048573,316913557049165736464488099147),(3135487,44711134942133363776818071413),(4194271,44711134942133363776818071413)]⟩ else none
private def state71 : State := ⟨131071,[127,1531,15391,31231,131071],1,1188649424767929019776546133348132627415040,594600501417238921466202683400716242539955⟩
private def state72 : State := ⟨31231,[127,1531,15391,31231],1,9068675420897895963871354166779576320,4536476424359613655699603141814102605⟩
private def pick72 (s : State) : Option Offer :=
  if s.den=4536476424359613655699603141814102605 then some ⟨492511,1942227,524286,865385010543693560681496401286239,[(127,350404321349603793442655886703015),(1531,350404321349603793442655886703015),(15391,350404321349603793442655886703015),(31231,350404321349603793442655886703015)]⟩ else none
private def state73 : State := ⟨48767,[61,1531,15391,48767],0,14160513669516796566536827612881223680,7083677941364198365326199814826561485⟩
private def pick73 (s : State) : Option Offer :=
  if s.den=12315992701619382135298142052364196873078692189448472805906173665 then some ⟨1048573,28893213,28893213,23554484364264954781136636304988,[(61,85119641923893259356547862563745),(48767,218053822881483216715831994012193),(123127,172729447872108846745748979296148),(131071,162260592151167408613834878265715),(195967,23554484364264954781136636304988),(1048573,23554484364264954781136636304988)]⟩ else none
private def state74 : State := ⟨524287,[48991,123127,131071,195071,499711,524287],0,11733311905657709268453943544048391299469122048507971493733335040,5869345731465932258164225161536847673685559077995673959742455595⟩
private def pick74 (s : State) : Option Offer :=
  if s.den=76835339131160142961831867141313458705229591476656340860769226259507936992705 then some ⟨12484543,313542625,313542625,2170565274312788977022659087783,[(48991,27132087562401929202023698346338),(123127,10795585354594615025859657142988),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,2170565274312788977022659087783),(12484543,2170565274312788977022659087783)]⟩ else none
private def state75 : State := ⟨48991,[61,127,15391,48991],1,14225555398969957705621970521864273920,7116215187019366418186393567948983405⟩
private def pick75 (s : State) : Option Offer :=
  if s.den=876198227332133528972036080840854479707435 then some ⟨195071,3128149,524286,902731555017378896839050778724782,[(61,1361919380924690174154508044392821),(127,217561482474740470139609467088536),(48991,254908026948425806297163844527079),(123127,217561482474740470139609467088536)]⟩ else 
  if s.den=932729440777815375798108791344641203876755 then some ⟨492511,3479357,524286,913711936325906399339770302722640,[(61,1361919380924690174154508044392821),(127,195600719857685465138170419092820),(15391,195600719857685465138170419092820),(48991,243927645639898303796444320529221),(131071,195600719857685465138170419092820)]⟩ else 
  if s.den=459379509606922628549702358933940583962544481805 then some ⟨492511,11733193,524286,982510611298153049029849379204353,[(61,1361919380924690174154508044392821),(127,58003369913192165758012266129394),(48991,175128970667651654106365244047508),(131071,162260592151167408613834878265715),(492511,58003369913192165758012266129394)]⟩ else none
private def state76 : State := ⟨15493,[13,37,1531,15493],1,292289059062244385123882835640320,146218205832118562727690410770465⟩
private def pick76 (s : State) : Option Offer :=
  if s.den=938910871676349400119556851686214422172865 then some ⟨246271,3400289,524286,912737024613518482362954134879517,[(13,773242402558287205044981023793251),(37,200149085516518427382716355834324),(15493,917574499044811740929274073881305),(48991,246201828469314784918717288899973),(131071,200149085516518427382716355834324)]⟩ else none
private def state77 : State := ⟨16777183,[13,37,127,31231,131071,587863,16777183],0,539105553513281914562178939428095135627192054216796340860359802880,269676042376527254495925902264866481146714113998820247270013693195⟩
private def state78 : State := ⟨131071,[13,37,127,31231,73483,131071],0,104257655643468387873692795186369163077363957760,52152857465343834643229221795205977015951029965⟩
private def state79 : State := ⟨73483,[13,61,37591,73483],0,957400532762843965738488894174819495444480,478927179510905177504472601833959910518315⟩
private def pick79 (s : State) : Option Offer :=
  if s.den=45415548899790513254905235928339080228388252242893630670255 then some ⟨2405791,24563789,24563789,27706016113469991414058686746721,[(13,27706016113469991414058686746721),(61,85119641923893259356547862563745),(73483,27706016113469991414058686746721),(524287,40564901414425672137713545389419),(2405791,141443088100348934638257955778256)]⟩ else none
private def state80 : State := ⟨18371,[13,37,61,127,18371],0,346581553704114743997416771420160,173379891521451630792641872862855⟩
private def state81 : State := ⟨19031,[37,127,1531,19031],0,359032230029213575427761593384960,179608770102049207207814897526155⟩
private def state82 : State := ⟨31231,[13,37,127,1531,31231],1,589181095432555610958377999400960,294748646894913498518588989787155⟩
private def pick82 (s : State) : Option Offer :=
  if s.den=294748646894913498518588989787155 then some ⟨48991,403105,131070,1744411580052998736163298341271176,[(13,1838146892554372821927711570160586),(37,1838146892554372821927711570160586),(127,1894252116095105704462924884296061),(1531,3472871487104277920285912938282848),(31231,1688306356512265853628085027135701)]⟩ else none
private def state83 : State := ⟨1531,[13,37,61,127,1531],1,18864661098634593076280033280,9437694819087236992686401005⟩
private def state84 : State := ⟨3405823,[37,61,127,383,6143,3405823],0,428762675980442473117084291521954447360,214479395812150724329166590615371238985⟩
private def state85 : State := ⟨6143,[37,61,127,383,1663,6143],0,125891025484711621363019431280640,62974322450741193634891358304695⟩
private def pick85 (s : State) : Option Offer :=
  if s.den=425607613055085256039052437598558133545 then some ⟨7995391,188381793,188381793,3612688482277461532212665662778,[(37,3612688482277461532212665662778),(61,21279906488690295119593243647405),(383,27113823876025832013497743207530),(6143,27047617235871534684335614133289),(6758431,3612688482277461532212665662778)]⟩ else 
  if s.den=503504330953754082917667652167133660745 then some ⟨15990781,99950053,99950053,6809048253750069816638808734434,[(37,6809048253750069816638808734434),(127,6815147381262353739886744675243),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(6143,27047617235871534684335614133289),(7995391,6809048253750069816638808734434)]⟩ else 
  if s.den=8051427488833002667792264456588809766701591845 then some ⟨15990781,248424153,248424153,2739527238488267793054523224494,[(37,2739527238488267793054523224494),(127,4803959047575806868734455991989),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(6143,27047617235871534684335614133289),(15990781,2739527238488267793054523224494)]⟩ else none
private def state86 : State := ⟨524287,[127,1663,7103,98047,131071,499711,524287],0,490100198955596882840601875574286523272142382579056640,245162321113915565751125710847482777224317425716404855⟩
private def state87 : State := ⟨98047,[61,127,1663,7103,98047],0,14272013777150787090682786885423595520,7139357223312309674899939920836099465⟩
private def state88 : State := ⟨524287,[127,383,1663,113647,131071,499711,524287],0,568077955806397627091513564328354630352811250564464640,284169452483331078981694326809426858376207354436058855⟩
private def pick88 (s : State) : Option Offer :=
  if s.den=1960609009536400723626033343757657169245305736155326744887625473219370155 then some ⟨6758431,130144871,130144871,5229285861306642863603508545977,[(127,5229285861306642863603508545977),(1663,12488988692968542870679660711749),(113647,5229285861306642863603508545977),(499711,10639974203868356764326386018562),(1048573,5229285861306642863603508545977),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else none
private def state89 : State := ⟨7103,[61,127,383,1663,7103],0,145561498216697812200991217418240,72815662114213690116984098655095⟩
private def pick89 (s : State) : Option Offer :=
  if s.den=568667594836477642040488055715057019709806977305 then some ⟨1048573,8764881,8764881,77646773965542364685470255085442,[(61,85119641923893259356547862563745),(127,140308888424397761957906086328523),(383,433821700522497891289554474576538),(1663,262486043554937613820085477896235),(113647,77646773965542364685470255085442),(131071,162260592151167408613834878265715),(524287,77646773965542364685470255085442)]⟩ else none
private def state90 : State := ⟨25100287,[37,127,1663,8191,131071,749543,25100287],0,12927634555390410682428071939240322979993478674262261760,6466773609193365124930851321765007491512159122634478815⟩
private def pick90 (s : State) : Option Offer :=
  if s.den=6466773609193365124930851321765007491512159122634478815 then some ⟨50200573,303113271,303113271,2245248885331308792899236717563,[(37,2245248885331308792899236717563),(127,2245248885331308792899236717563),(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(131071,10141282475904666512092000695347),(749543,2245248885331308792899236717563),(25100287,2245248885331308792899236717563)]⟩ else none
private def state91 : State := ⟨532610821,[37,1663,31231,131071,50200573,532610821],1,1013827288824336531153552308126118828823750766255098622203402053940579600957440,507145429560419308489380540520320594759006160530731498349344169103182877126315⟩
private def state92 : State := ⟨653918207,[37,127,31231,131071,2096893,50200573,653918207],0,1244736487779267412709212840898857031747443255871659629729637154493160394588160,622652820616264182840467677238083922425569542824234338639219270924009531161105⟩
private def state93 : State := ⟨1743768583,[37,127,31231,2096893,50200573,1743768583],1,3319271976516039205957219162383099161950055643521205634120549956798767620423680,1660394855326265874816627084057861314516231729052580012883558595097281334500745⟩
private def state94 : State := ⟨50200573,[37,127,1663,31231,131071,2096893,50200573],1,1903504861236816046433153977720187647301974585591688601106573185515520,952187619110388499766099458426738563689463906950421306497158399084015⟩
private def pick94 (s : State) : Option Offer :=
  if s.den=952187619110388499766099458426738563689463906950421306497158399084015 then some ⟨2147483647,34697531405,34697531405,186012988546613429213556037166,[(37,51269740512464985417339972324),(127,159704012702132058033561455671),(1663,39013197099049317186943151611),(31231,38752782969529211652680577790),(131071,44375142396081234334618294346),(2096893,98810690299980141611911935785),(50200573,96422671436934072198863190305)]⟩ else 
  if s.den=2044807340915423991064561911946977413067391726372759395463022514001621991602705 then some ⟨2409627503,47826652465,47826652465,112708015340353419450105342231,[(37,50834721313896209096407241050),(127,159704012702132058033561455671),(1663,37211560342964041198688747886),(31231,38297243783690378430240020307),(131071,44830681581920067557058851829),(2096893,98593180700695753451445570148),(50200573,22900188631389674274946129733),(2147483647,14229821632193904519107538899)]⟩ else none
private def state95 : State := ⟨326959097,[37,127,31231,131071,2096893,25100287,326959097],0,675586430698311165990847645736593576816972601989871397850643679725604946575360,337947670684632549624025154018422727553879998547176787771678466109888719783805⟩
private def state96 : State := ⟨54493183,[37,127,31231,131071,2096893,25100287,54493183],1,2066272004146253076557140629671646503064957079095781570362185424568320,1033608404798819681178729075149185182493576554461724573981431280102565⟩
private def pick96 (s : State) : Option Offer :=
  if s.den=1033608404798819681178729075149185182493576554461724573981431280102565 then some ⟨2030764543,20646165029,2147483646,111263602286908884587368484075,[(37,92734994336515265501495300386),(127,159704012702132058033561455671),(31231,39574277149081711325826379258),(131071,46043828853929309322498255370),(2096893,100037593754140288314182428303),(25100287,32963251668575865229113935844),(54493183,76035120122650863403076089386)]⟩ else 
  if s.den=1337136751955199658591495937554496421995177536711330113163972777538144306242651025120285 then some ⟨2147483647,22868345081,22868345081,29760121750450549226026401454,[(37,90594556451321724745310382324),(127,159704012702132058033561455671),(31231,39574277149081711325826379258),(131071,49785831698185508080226940627),(2096893,29760121750450549226026401454),(54493183,78175558007844404159261007449),(602406887,29760121750450549226026401454),(2147483647,29760121750450549226026401454)]⟩ else none
private def state97 : State := ⟨67108351,[37,127,1663,31231,2096893,25100287,67108351],1,2544613817794023761626399762023567900661708784145399750159181503528960,1272888677209207536110530458626667056515637757151899693142743337776805⟩
private def pick97 (s : State) : Option Offer :=
  if s.den=1272888677209207536110530458626667056515637757151899693142743337776805 then some ⟨653918207,10922313369,2147483646,623902858058269101241941189399,[(37,289071187548453399961087357256),(127,227851878085361719022413095135),(1663,62309577728604073612598911221),(31231,228280705692193789977060813767),(2096893,105650598020524586450775456189),(25100287,62309577728604073612598911221),(67108351,232794991415031786695868285322)]⟩ else 
  if s.den=683371679799760920911997686399144347683638988250781802241824410972755779011635 then some ⟨931135487,7323597935,2147483646,207410329911483068367673740130,[(37,92927648388425207415042127769),(127,200951855779897442129292661865),(1663,92927648388425207415042127769),(31231,235935223357149073427671617904),(2096893,105650598020524586450775456189),(25100287,92927648388425207415042127769),(536866807,92927648388425207415042127769)]⟩ else none
private def state98 : State := ⟨36977503,[127,383,1663,131071,2096893,36977503],1,55860419834725546600550278964089207677471967999460688883875840,27942981911045596366412733561010744782751061672943670991476795⟩
private def pick98 (s : State) : Option Offer :=
  if s.den=1875207438073098657961550334681788975652276992370551076124542767215045 then some ⟨163479551,1789160661,1789160661,1074039474163444685867670823600,[(127,651099751984534299811193195124),(383,380382124801187391480853275291),(1663,1007458577668973568470295931839),(2096893,626690161937749379905920352934),(36977503,380382124801187391480853275291),(67108351,1267660295320767004035539524237)]⟩ else none
private def state99 : State := ⟨2096893,[37,127,383,1663,31231,131071,2096893],1,1510659557625240108162797547505889193534316648291368960,755675198269758679119375193100809018465932155368729765⟩
private def pick99 (s : State) : Option Offer :=
  if s.den=755675198269758679119375193100809018465932155368729765 then some ⟨67108351,644476173,644476173,2284397347209214497840648014568,[(37,2412857540136306391070600945872),(127,2007058974847648837302065349853),(383,1994946796006069370898509582159),(1663,2178918774847442587421297327143),(31231,1055996734020261330788949454092),(131071,1694626803079183727549324673565),(2096893,1055996734020261330788949454092)]⟩ else 
  if s.den=18967664355352846266637224607510726295683196822283707926942555 then some ⟨163479551,1799715881,1799715881,1870552943247989422268927263575,[(37,1053037655369848346846042836646),(127,662758037167925772546612633102),(1663,667966764649948301064763047782),(31231,531306266313733353824229733615),(131071,601292808970080092384200114053),(2096893,615031876754357907170500914955),(25100287,481828118163801641797841509812)]⟩ else 
  if s.den=41179146867875243067090391243302723291314420208092623561691995 then some ⟨67108351,915017903,915017903,1658680419391721579205207565269,[(37,2470527326290273067864921696254),(127,1949389188693682160507744599472),(383,1643959397892226831901394762447),(31231,836023704816051713454612313818),(131071,1745294208266140623197254584683),(2096893,743772041629525282552585438171),(54493183,943955808234690449650143770604)]⟩ else 
  if s.den=50712116447481558123639401359301869995177256624671251493767515 then some ⟨67108351,848093057,848093057,2383177191440547061928334684591,[(37,2469524175406833888949412940983),(127,1950392339577121339423253354743),(383,1598255662622843027510087017944),(1663,2575609908230668930809719891359),(31231,886691110003008609102542224936),(2096893,802464692081398476684792875110),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=2763464641889922435956618524282885553889403362686172822488896554350245 then some ⟨153976831,1388227683,1388227683,1745915983352288952457260503864,[(37,1177674615265548816657709596358),(127,638894956961141839858556774029),(383,490239996058252446566972267232),(31231,766362284774811236002309609163),(2096893,638894956961141839858556774029),(54493183,782359075428433792931185832807),(67108351,1267660295320767004035539524237)]⟩ else none
private def state100 : State := ⟨4194271,[37,127,383,31231,1048447,3405823,4194271],1,10291268720197323845179597940933397841975123176780264395243520,5147987223539524333822803844185328554852777544227368416639465⟩
private def pick100 (s : State) : Option Offer :=
  if s.den=5147987223539524333822803844185328554852777544227368416639465 then some ⟨931135487,5774771213,2147483646,323667025160066792871599180346,[(37,117851376052753230853710223839),(127,188489991947733430409958613830),(383,117851376052753230853710223839),(31231,186292500568285312451337359212),(1048447,117851376052753230853710223839),(3405823,196707638200352270462165385587),(4194271,205155617742537044041914041384)]⟩ else none
private def state101 : State := ⟨3405823,[37,127,383,31231,131071,1048447,3405823],1,2453648385273373745236264586782497139426132395986780160,1227385455908672647481005362835479289452869770271727415⟩
private def pick101 (s : State) : Option Offer :=
  if s.den=1227385455908672647481005362835479289452869770271727415 then some ⟨14435327,978206077,978206077,7652643115895654280526850212456,[(37,11955406044650579953050516879197),(127,9125346076527395517688406203284),(383,27113823876025832013497743207530),(31231,6449426543604757763562931343010),(131071,11316924729948968764514290672160),(1048447,3504324610413028627630426922095),(3405823,695727362407171926541557576997)]⟩ else none
private def state102 : State := ⟨4194271,[37,127,383,1663,31231,1048447,4194271],1,3021667802034786250017498831687543995806924602322452480,1511525180122256598132904688289828495154556635570130455⟩
private def pick102 (s : State) : Option Offer :=
  if s.den=1511525180122256598132904688289828495154556635570130455 then some ⟨14435327,798558925,798558925,8005946707093922437822043267841,[(37,11735849920686327033835499840072),(127,7610494158525678733558793734565),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(31231,6668982667569010682777948382136),(1048447,3580395033151542628583596376294),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=18127272562227727071198280453967491063325536827071810218069865 then some ⟨11992703,994670377,994670377,684211322241757006629693984406,[(37,5148799014967984124812852143530),(127,2209958257491977614186333147863),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(1048447,3623052079717763517256212980073),(4194271,20282570392060316055143472046468),(11992703,886691181628397402080071131358)]⟩ else 
  if s.den=21819360243798673971956068635296745101473940574474664550583785 then some ⟨14435327,276736529,276736529,2459251535390461325496892442644,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(31231,2459251535390461325496892442644),(1048447,2459251535390461325496892442644),(4194271,20282570392060316055143472046468),(14435327,2459251535390461325496892442644)]⟩ else none
private def state103 : State := ⟨1048447,[37,127,383,1663,31231,131071,1048447],1,720427240301722503933340239185142021263028387840,360378521111834833307839357134965407613040892105⟩
private def state104 : State := ⟨1689607,[37,8191,31231,131071,1568767,1689607],1,1821326930595809002900090736260643440343463952404971520,911080103803094041544572459126355639988631616176334335⟩
private def state105 : State := ⟨131071,[37,127,383,1663,8191,31231,131071],1,687136834923355763884656405644478334894080,343726026314954245000309369128783245708215⟩
private def pick105 (s : State) : Option Offer :=
  if s.den=343726026314954245000309369128783245708215 then some ⟨3405823,26796149,26796149,43100720770895243441068471723128,[(37,40124456673690116476279202823375),(127,50349321798248774266120179898552),(383,41840424542799546923016393428233),(1663,50349321798248774266120179898552),(8191,25397856006916401566760552602672),(31231,28374120104121528531549821502425),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=257637436942189749660266885464895580337872595745 then some ⟨33292033,453950341,453950341,1499205248624049225963130656319,[(37,2532359776180986189291912625649),(127,1887556738802969039080753670076),(383,2233595930430828886611221594526),(1663,12488988692968542870679660711749),(8191,3273449986731156530312002127636),(131071,10141282475904666512092000695347),(749543,14187077205211028114564588105534)]⟩ else 
  if s.den=270316802600895781849838297473318136705557230665 then some ⟨25100287,180842893,180842893,3763292671069340429799191582628,[(37,9202416294127668858306724111104),(127,7032140500820519099954943881362),(383,3763292671069340429799191582628),(1663,12488988692968542870679660711749),(8191,3763292671069340429799191582628),(31231,9202416294127668858306724111104),(131071,13410130305655845182247752994081),(786431,3763292671069340429799191582628)]⟩ else 
  if s.den=6732021217190559171704517533091566995528672945145361335 then some ⟨36977503,210115973,210115973,3238995703776775347425629630088,[(37,3238995703776775347425629630088),(1663,12488988692968542870679660711749),(8191,3238995703776775347425629630088),(31231,3238995703776775347425629630088),(131071,10141282475904666512092000695347),(780287,3407023336525152363694854536763),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=6785029326204830581520332170171660073614720984616700855 then some ⟨33292033,1323434833,1323434833,514241212995091936594621289422,[(37,10469954676571981721162052403755),(127,1370598537100237566067388421002),(1663,12488988692968542870679660711749),(8191,3961988016556699269539873574688),(31231,7934877911683355995451395818453),(131071,10141282475904666512092000695347),(786431,514241212995091936594621289422),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=7702814231630620308511730700961598746537237714185777696789865 then some ⟨14435327,123733765,123733765,9732749666294368809537774137928,[(37,9827380489881089841411824975922),(127,9107785470540947826432673273110),(8191,8418946108377782040324071133122),(31231,9202416294127668858306724111104),(1568767,13556920039665645979016505735407),(3405823,5500234587073923814786927520258),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=248933334754727553343381312193446017851862490415131434201046505 then some ⟨36977503,443549685,443549685,1534359637391867219851027996703,[(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(131071,10141282475904666512092000695347),(780287,3407023336525152363694854536763),(25100287,13556911938012916006748871603765),(36977503,1534359637391867219851027996703)]⟩ else none
private def state106 : State := ⟨1048447,[37,383,1663,31231,195071,524287,1048447],0,562140730480550449149138188553296097487285894690897920,281199203005042126044951834585516653425643572514894135⟩
private def pick106 (s : State) : Option Offer :=
  if s.den=2008225278056268753974305946311923114851711798880316967799608537765 then some ⟨12484543,98847113,98847113,6885023883721084771861260276399,[(37,9202416294127668858306724111104),(383,27113823876025832013497743207530),(31231,9202416294127668858306724111104),(195071,6885023883721084771861260276399),(524287,40564901414425672137713545389419),(2096893,6885023883721084771861260276399),(3405823,6885023883721084771861260276399)]⟩ else none
private def state107 : State := ⟨195071,[37,383,1663,8191,31231,195071],0,1022652867600775570468961291213071271854080,511562280590553513183353670494013752268215⟩
private def state108 : State := ⟨524287,[37,127,383,1663,31231,196583,524287],0,540320430226291877950005179388856515947271290880,270284320306526894823220949380050728466201074465⟩
private def state109 : State := ⟨524287,[37,127,383,1663,262111,374771,524287],0,269995957702357146244105788119894045592787674967572480,135059805099841480321979681491449983509564301956323755⟩
private def state110 : State := ⟨1048573,[37,127,383,1663,31231,524221,1048573],1,396008450612422522086615059797148118823598430503275352555520,198094868869674680003858387594140929365557671709427470890865⟩
private def pick110 (s : State) : Option Offer :=
  if s.den=674676060578322027674780985211039842474591726134417397191938506895 then some ⟨14435327,163416037,163416037,6955878641575244004106194198272,[(37,9202416294127668858306724111104),(127,6955878641575244004106194198272),(383,27113823876025832013497743207530),(31231,9202416294127668858306724111104),(524221,4164614112150308276823217875878),(1048573,4164614112150308276823217875878),(3405823,4164614112150308276823217875878)]⟩ else none
private def state111 : State := ⟨524287,[37,127,383,1663,31231,524221,524287],1,377663808765449574456943486866113520670547267530260480,188918529153120173801784317919821442441830632401776005⟩
private def pick111 (s : State) : Option Offer :=
  if s.den=147410672357300681055272880076703713858608698664884593613435 then some ⟨16777183,342064761,342064761,1989578616202084981582622639295,[(37,9202416294127668858306724111104),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(31231,9202416294127668858306724111104),(524221,1989578616202084981582622639295),(524287,1989578616202084981582622639295),(780287,3407023336525152363694854536763)]⟩ else 
  if s.den=148571387800417451403111042926003096800971306070361105388155 then some ⟨16777183,362813769,362813769,1875796323049351875415591558940,[(37,9369497261348981727692094905565),(127,2209958257491977614186333147863),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(31231,9035335326906355988921353316642),(524221,1875796323049351875415591558940),(524287,1875796323049351875415591558940),(786431,1875796323049351875415591558940)]⟩ else none
private def state112 : State := ⟨524287,[37,127,383,1663,31231,262111,524287],1,720427240301722503933340239185142021263028387840,360379552046026721176344171484586543541427436905⟩
private def state113 : State := ⟨262111,[37,127,383,1663,31231,262111],1,1374105911830372817866020658846172373319680,687370756944243746605092576174092707889815⟩
private def state114 : State := ⟨524287,[37,127,383,1663,8191,374771,524287],0,1030078583591583545370321801824769738099696599040,515277134877366765690793905984296666334355681205⟩
private def state115 : State := ⟨524287,[37,127,383,1663,8191,31231,524287],1,2748547339693423055538625622577913339576320,1374911972584236148716933556716759478012855⟩
private def pick115 (s : State) : Option Offer :=
  if s.den=1374911972584236148716933556716759478012855 then some ⟨906943,33264961,33264961,147081158601311203893940400222713,[(37,44518332407035272142206199156865),(127,141225390236643322958068523115737),(383,433821700522497891289554474576538),(1663,269256050340025092543029190882729),(8191,649117583396643152748686355676436),(31231,28374120104121528531549821502425),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1081273397511393418671606773942317873053127570505 then some ⟨1048447,13460669,13460669,50559502937177708398204369698381,[(37,50559502937177708398204369698381),(127,126765252910215433814273143634993),(383,433821700522497891289554474576538),(1663,276029679069119941963718420589766),(8191,50559502937177708398204369698381),(31231,50559502937177708398204369698381),(524287,649039583206376793321535588270083),(786431,50559502937177708398204369698381)]⟩ else 
  if s.den=1246966789151464885425781870729367991267412752265 then some ⟨906943,11779717,11779717,108173126317961695085187050160780,[(127,130372644224508245062938049237277),(1663,272422287754827130715053514987482),(8191,649117583396643152748686355676436),(31231,57774285565763330895534180902949),(524287,649039583206376793321535588270083),(906943,57774285565763330895534180902949)]⟩ else 
  if s.den=1080482973983874026801069010517872512872836865928463455 then some ⟨1048573,7306861,7306861,93140506414707618897738606887902,[(37,93140506414707618897738606887902),(127,148055754648980389064040262229753),(383,433821700522497891289554474576538),(1663,254739177330354986713951301995005),(524287,93140506414707618897738606887902),(749543,93140506414707618897738606887902),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1124801136587167264253719579810576830751547622490935095 then some ⟨1048447,43378345,43378345,15689043319699654906768555021257,[(37,15689043319699654906768555021257),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(31231,15689043319699654906768555021257),(524287,649039583206376793321535588270083),(780287,15689043319699654906768555021257),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1133657849800627895625990107319501347048932441913255735 then some ⟨1048573,8016909,8016909,84891163644476559098618833625720,[(37,84891163644476559098618833625720),(127,143931083263864859164480375598662),(383,433821700522497891289554474576538),(1663,258863848715470516613511188626096),(31231,84891163644476559098618833625720),(524287,84891163644476559098618833625720),(786431,84891163644476559098618833625720),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1132965273479192739904877335565757134440609171017206710399715 then some ⟨1048573,18121393,18121393,37555872986247631566003188323522,[(37,37555872986247631566003188323522),(127,126660162340750966748231048735078),(383,433821700522497891289554474576538),(1663,276134769638584409029760515489680),(749543,37555872986247631566003188323522),(1048447,324558791698321576374343177838218),(1048573,37555872986247631566003188323522)]⟩ else 
  if s.den=1188723012538993794400231324802331485979140237414308305816155 then some ⟨1048573,19822669,19822669,34332648839663161753180119935592,[(37,34332648839663161753180119935592),(127,126660162340750966748231048735078),(383,433821700522497891289554474576538),(1663,276134769638584409029760515489680),(31231,34332648839663161753180119935592),(786431,34332648839663161753180119935592),(1048447,324558791698321576374343177838218),(1048573,34332648839663161753180119935592)]⟩ else none
private def state116 : State := ⟨31231,[37,127,383,1663,8191,31231],1,5242438010584684477879763837009264640,2622441473056238565360067208831726665⟩
private def pick116 (s : State) : Option Offer :=
  if s.den=2622441473056238565360067208831726665 then some ⟨524287,7892893,7892893,865385010543693560681496401286239,[(37,205522342235685713355806835143333),(127,150067438835058221653156008455558),(383,544872648669881486009476959039246),(1663,260973882808741659996078448005686),(8191,649117583396643152748686355676436),(31231,86225004423837612764641458444140)]⟩ else 
  if s.den=982815013298759583378557747921075033968715 then some ⟨524287,9916545,9916545,68629218527408177639162552568817,[(37,192601254455238742857445936087429),(127,135800110705330668434752235070211),(383,557793736450328456507837858095150),(1663,266994821274004707343239329154548),(8191,649117583396643152748686355676436),(374771,68629218527408177639162552568817)]⟩ else none
private def state117 : State := ⟨524221,[37,61,127,1663,36767,131071,524221],0,111151566667905112974136287502347447553908506760314880,55601228075884267268495209020225456477703526012162405⟩
private def state118 : State := ⟨3405823,[37,61,127,36767,131071,262111,524287,3405823],0,378610334760839998383620097371567653025238183598759587348480,189391783041024335350332275767988691859805581763632602351305⟩
private def pick118 (s : State) : Option Offer :=
  if s.den=189391783041024335350332275767988691859805581763632602351305 then some ⟨16777183,268781245,268781245,2532039517273152473591485949340,[(37,17543753745367315198626134187014),(61,21279906488690295119593243647405),(127,7831427183055820881391872516920),(36767,8067774627810232785842476582285),(131071,12610843623420543400810824358523),(262111,17543753745367315198626134187014),(524287,2532039517273152473591485949340),(3405823,2532039517273152473591485949340)]⟩ else 
  if s.den=3177460602775561781625893701366011825262568589669926914414074273815 then some ⟨19396213,168042465,168042465,4049956859665662051117550643307,[(37,4049956859665662051117550643307),(61,21279906488690295119593243647405),(127,7831427183055820881391872516920),(36767,8826733299006487574605508929269),(131071,12610843623420543400810824358523),(262111,4049956859665662051117550643307),(3405823,4049956859665662051117550643307),(16777183,4049956859665662051117550643307)]⟩ else none
private def state119 : State := ⟨6758431,[37,61,36767,262111,524287,4194271,6758431],0,3151177034402316773686856331194385234454108116617036634957891502080,1576309273847949193467689863209789852906803872003876533921055540535⟩
private def pick119 (s : State) : Option Offer :=
  if s.den=211446343467191951724808412537845441375511161760640054072206783281208782544120855 then some ⟨49519549,3565407621,2147483646,190879923471694662349730029610,[(37,1341242612636295343486099609038),(36767,190879923471694662349730029610),(262111,851726393543902178847202973654),(4194271,190879923471694662349730029610),(6758431,680396142564087826988626664994),(7995391,2659988498224531496395127078736),(16777183,190879923471694662349730029610)]⟩ else none
private def state120 : State := ⟨4194271,[37,61,127,1663,36767,262111,524287,4194271],0,466258598799590907134503436772669346152200409298641553981440,233235979452619874859666372743879437832065441225023460906985⟩
private def pick120 (s : State) : Option Offer :=
  if s.den=233235979452619874859666372743879437832065441225023460906985 then some ⟨16777183,226735445,226735445,3001580691725887529083726696828,[(37,17543753745367315198626134187014),(61,21279906488690295119593243647405),(127,5361866035539943992673048853744),(1663,12488988692968542870679660711749),(36767,8302545215036600313588596956029),(262111,17543753745367315198626134187014),(524287,3001580691725887529083726696828),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=3913042709460843469957722054470277458445685175407962782929833323255 then some ⟨19396213,136411983,136411983,4989039224229127487478495308316,[(37,4989039224229127487478495308316),(61,21279906488690295119593243647405),(127,5361866035539943992673048853744),(1663,12488988692968542870679660711749),(36767,9296274481288220292785981261773),(262111,4989039224229127487478495308316),(4194271,20282570392060316055143472046468),(16777183,4989039224229127487478495308316)]⟩ else 
  if s.den=75898209870799635102959077963303103753111158593155208033779811192351833315 then some ⟨19396213,297923309,297923309,2284362160605154016085224183864,[(61,21279906488690295119593243647405),(127,5361866035539943992673048853744),(1663,12488988692968542870679660711749),(36767,7943935949476233557089345699547),(4194271,20282570392060316055143472046468),(16777183,2284362160605154016085224183864),(19396213,2284362160605154016085224183864)]⟩ else none
private def state121 : State := ⟨262111,[37,61,127,1663,36767,131071,262111],0,212031480303964948007020475108536931975209943040,106064480583349898742124426568614108320161775305⟩
private def pick121 (s : State) : Option Offer :=
  if s.den=55608228331602768361812189232378985008852656689332535 then some ⟨8971147,67652771,67652771,10059672704934391038125389052631,[(37,17543753745367315198626134187014),(61,30601864475820113345563183238065),(127,10180330517753044404118042616364),(1663,21810946680098361096649600302409),(36767,10059672704934391038125389052631),(131071,10261940288723319878084654259080),(262111,17543753745367315198626134187014),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=444609528328441789735117921478859845328915451619979146346185 then some ⟨7995391,514819909,514819909,1321947193463873843555551412958,[(37,17987759277381367083941525054467),(127,6255473294031837692148514663980),(1663,12488988692968542870679660711749),(36767,1321947193463873843555551412958),(131071,14186797512444526590054182211464),(262111,17099748213353263313310743319562),(524287,40564901414425672137713545389419),(7995391,42559820961946629678273931281873)]⟩ else none
private def state122 : State := ⟨54493183,[37,127,36767,131071,499711,1048573,2096893,54493183],0,26623661266644826195941300370849592037025803930695025430867454599757433761955840,13317917466915006149898139650484024458580244214855094425136903313333973360137615⟩
private def pick122 (s : State) : Option Offer :=
  if s.den=28600009972295639245810685615136738159549103288667669752622365601604824840429169882081905 then some ⟨2147483647,21053752741,21053752741,32325103377724565390190131467,[(37,110121955795243930055597770821),(127,159704012702132058033561455671),(36767,59258449819907339867541784627),(131071,39926307779718119728967442202),(499711,35945857680489130448010528245),(1048573,53244799764098957061642233399),(2096893,32325103377724565390190131467),(54493183,58648158663922198848973618951),(2147483647,32325103377724565390190131467)]⟩ else none
private def state123 : State := ⟨532610821,[37,1663,36767,131071,1048573,63963007,532610821],0,16644258825955301277805827289106823683086636767268459889550564011229842108834087971061760,8325934713037045443199359844023380104392168551062388250068031339753231098001566855529035⟩
private def state124 : State := ⟨63963007,[37,127,1663,36767,131071,1048573,2096893,63963007],0,31250320381126805714446837298974040905024338328725246761040398107475634636718080,15632304836399569589667348955389286212778933665454739700206037195314946667224335⟩
private def pick124 (s : State) : Option Offer :=
  if s.den=15632304836399569589667348955389286212778933665454739700206037195314946667224335 then some ⟨2046816223,7586631105,2147483646,89705789621607933305035689470,[(37,89705789621607933305035689470),(127,159704012702132058033561455671),(1663,89705789621607933305035689470),(36767,89705789621607933305035689470),(131071,89705789621607933305035689470),(1048573,316913557049165736464488099147),(2096893,89705789621607933305035689470),(63963007,89705789621607933305035689470)]⟩ else 
  if s.den=31996455142023999946348583015292894300706151339093615890623873373912052432854551258386705 then some ⟨2046816223,8361433321,2147483646,81393309940368407672284206794,[(37,81393309940368407672284206794),(127,159704012702132058033561455671),(1663,86957896746853975991248770101),(36767,86957896746853975991248770101),(131071,81393309940368407672284206794),(1048573,316913557049165736464488099147),(2096893,81393309940368407672284206794),(2046816223,81393309940368407672284206794)]⟩ else none
private def state125 : State := ⟨67108351,[37,127,1663,36767,499711,1048573,2096893,67108351],0,32787036848695918655368894513939669252527521299986166549996506143310344638955520,16401014416037380673368317829988004797939367763417583641980145123919064600736655⟩
private def pick125 (s : State) : Option Offer :=
  if s.den=8805160241098958154754758728346828984170388550744729537525311670075047538624217817710585 then some ⟨2147477503,9655924025,2147483646,70481575049662523305401547509,[(37,70481575049662523305401547509),(127,159704012702132058033561455671),(1663,86957896746853975991248770101),(36767,86957896746853975991248770101),(499711,70481575049662523305401547509),(1048573,70481575049662523305401547509),(2096893,70481575049662523305401547509),(536866807,70481575049662523305401547509)]⟩ else none
private def state126 : State := ⟨1048447,[37,127,1663,36767,131071,499711,524287,1048447],0,222203058765231412160200369834425754270975626694160768040960,111152491600211185662634334753973675860327300470147203055145⟩
private def pick126 (s : State) : Option Offer :=
  if s.den=488848583061253119524575247512325784236862812015252207720217306241731035 then some ⟨6758431,154212737,154212737,4413155145815724202643191624720,[(37,4413155145815724202643191624720),(127,4413155145815724202643191624720),(1663,12488988692968542870679660711749),(36767,4413155145815724202643191624720),(499711,10639974203868356764326386018562),(1048447,4413155145815724202643191624720),(1048573,4413155145815724202643191624720),(4194271,20282570392060316055143472046468)]⟩ else none
private def state127 : State := ⟨524287,[37,61,127,1663,8191,36767,131071,524287],0,424114732425852973769628063017735208580373544960,212155263730262249054073233219433694155730422185⟩
private def pick127 (s : State) : Option Offer :=
  if s.den=212155263730262249054073233219433694155730422185 then some ⟨1048447,54466045,54466045,12495211169488750779072525182681,[(37,63655887440329046876824366643521),(61,136280318194733555454299704024585),(127,149910788788953686229163592626700),(1663,252884143190381689548827971598059),(8191,12495211169488750779072525182681),(36767,28878986855863661538453410527267),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=222433549792202264233995919149215598336493093948596695 then some ⟨1689607,23170761,23170761,29371704012737299691052409321539,[(37,73353741544349793772848704843560),(61,129101679455505753438344158085766),(127,94331359329861268347916475420573),(1663,199823929096082216547649646653154),(36767,37930757889899290844600523437226),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=233237814606258904814633802930050447594491573000961882266235 then some ⟨2096893,32013397,32013397,21258747824914579572006969921485,[(37,68767950489327447006036126074490),(61,132628844588306126790577018716750),(127,95389985252083241762496193558661),(1663,199823929096082216547649646653154),(36767,35451639347433033133154244081370),(131071,162260592151167408613834878265715),(1048447,21258747824914579572006969921485),(1048573,21258747824914579572006969921485)]⟩ else 
  if s.den=489074740783162053693471918927402273207756217984705964190892307855 then some ⟨2293111,39563633,39563633,17201775525566040078441462007889,[(37,17201775525566040078441462007889),(61,85119641923893259356547862563745),(127,46866539512833239455075660427257),(1663,199823929096082216547649646653154),(36767,32408910122921628512980113146173),(131071,162260592151167408613834878265715),(1048573,17201775525566040078441462007889),(2096893,17201775525566040078441462007889)]⟩ else none
private def state128 : State := ⟨36767,[37,61,127,1663,8191,36767],0,6171681633362502525700664599102095360,3087294855747773793109205310976788905⟩
private def pick128 (s : State) : Option Offer :=
  if s.den=202210466774711329361704542445867303099741563305 then some ⟨524287,16695225,16695225,40764034856785513637986263429426,[(37,40764034856785513637986263429426),(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(8191,649117583396643152748686355676436),(36767,40764034856785513637986263429426),(131071,162260592151167408613834878265715),(499711,40764034856785513637986263429426)]⟩ else none
private def state129 : State := ⟨7995391,[383,1663,75181,1048447,7995391],1,3976760820420795499454317143242173681761926628067246080,1989289908949768933508146837813104268062113505152389405⟩
private def state130 : State := ⟨1568767,[61,1663,8191,75181,1568767],1,744220341883187529490801115243748984503496867840,372280540999741694733883350193581527351183846755⟩
private def pick130 (s : State) : Option Offer :=
  if s.den=895629175012309571515523958945566696267731937868558205 then some ⟨12984703,345717497,345717497,3065937917136789809295033299295,[(61,21762241902484820599921375949692),(1663,12488988692968542870679660711749),(8191,3548493373067858185933272110392),(1568767,13556920039665645979016505735407),(2405791,1968557390781632689324802137115)]⟩ else none
private def state131 : State := ⟨4811581,[61,383,8191,3405823,4811581],1,18702987516646789319226411180414446738738087740008522087137280,9355772708571106891283767477246494715858265870699742722508745⟩
private def pick131 (s : State) : Option Offer :=
  if s.den=90032107053985841563033191120106855336353345654548806877279977042945 then some ⟨9623161,294655561,294655561,6458633316071877751040061455756,[(61,21279906488690295119593243647405),(383,27250837204812971318196554118303),(8191,2446709203971646434794174068924),(3405823,2309695875184507130095363158151),(9623161,8840192317293942727273224845376)]⟩ else none
private def state132 : State := ⟨75181,[61,383,1663,8191,75181],1,474397961893146424130783592757978862714880,237307733398102901663461400063605065220765⟩
private def pick132 (s : State) : Option Offer :=
  if s.den=248804581158040792940351114512486539815515401955 then some ⟨12984703,112502657,112502657,6321619987284738446341250544983,[(61,21279906488690295119593243647405),(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(75181,6049321429287460534614299952610),(1048447,6049321429287460534614299952610)]⟩ else 
  if s.den=2746993225593669104731445961004577958354930914113781815 then some ⟨7995391,52055097,52055097,13073930759208400417095548104801,[(61,30309393442700184572355239541539),(383,27113823876025832013497743207530),(1663,22103417713218289869857543998935),(8191,13073930759208400417095548104801),(4811581,70721544050174467319128977889128)]⟩ else none
private def state133 : State := ⟨16777183,[61,383,8191,37591,79823,16777183],0,4430486439696424431630269824952295044440271604122910720,2216256233228454340016247753987307098056029869174352895⟩
private def state134 : State := ⟨79823,[61,383,8191,37591,79823],0,503688953608024795294294771465415987036160,251960138905265531443881823030781010110495⟩
private def state135 : State := ⟨262111,[61,1663,37591,98047,262111],1,162164050447319546009926629644370938045493411840,81119142359334194058462269497632685320873457105⟩
private def state136 : State := ⟨4811647,[1663,8191,98047,499711,524287,4811647],1,779922095175119995901118422766183865477678082182741135196160,390139443603982839211697036728377969557282529158608421047345⟩
private def state137 : State := ⟨499711,[1663,8191,37591,98047,499711],1,309162960784439266327800543099315903860142243840,154652524112018379416156663218756659638012125105⟩
private def state138 : State := ⟨786431,[61,1663,8191,37591,98047,524287,786431],0,255093136341642639839165730319403231375254436834181120,127605036693759802992409101496887107707307828723040335⟩
private def state139 : State := ⟨2096893,[61,1663,37591,98047,1048573,2096893],1,747756254455184984694180220514676396276896268440018680507615150080,374049100167580013109956322560199746654446750986475070946088227655⟩
private def state140 : State := ⟨3405823,[61,37591,98047,1048447,1048573,3405823],1,1214523098246061052829123291570378484879714452215256556850831687680,607539358698821476818412180483671404191767437244060371966914404205⟩
private def state141 : State := ⟨4811647,[61,1663,98047,1048447,1048573,4811647],1,1715842520526446220568985780720914673222840723587782216949023375360,858313815094063391570519816498894998643530569296487620347119563245⟩
private def state142 : State := ⟨3405823,[61,37591,98047,524287,2096893,3405823],1,2428751998021671284345283838197568528948232510593871469749553070080,1214932130123556359919806033886956064813692319738358212117629431405⟩
private def pick142 (s : State) : Option Offer :=
  if s.den=9713857418800711408095577885085463538006812250005191603941385297190654355 then some ⟨9412511,123391033,123391033,36075560397071434926013301579722,[(37591,23573518128506402274659268283293),(98047,5515512086213565672367368987531),(524287,40564901414425672137713545389419),(2096893,18017554354778598323721402283960),(3405823,5515512086213565672367368987531),(7995391,42559820961946629678273931281873)]⟩ else none
private def state143 : State := ⟨1048447,[61,1663,37591,98047,524287,1048447],1,340082662723697080553809651211951801463982599627079680,170119333935796508743910584955459280489202194599634895⟩
private def pick143 (s : State) : Option Offer :=
  if s.den=170119333935796508743910584955459280489202194599634895 then some ⟨3405823,24339249,24339249,58188358906645050362151331501341,[(61,85119641923893259356547862563745),(1663,27961615982558743982887443029304),(37591,141441147965140604052490398267773),(98047,36152138687867366245918953332509),(524287,40564901414425672137713545389419),(1048447,49997836201336428099119821198136)]⟩ else 
  if s.den=356722040494634148609544898219007877042844657440612213881235 then some ⟨4811647,35921073,35921073,41359211621308504026737064679439,[(61,85119641923893259356547862563745),(1663,25039509191379403728163357739743),(37591,23573518128506402274659268283293),(98047,30945065754426228465100841985579),(524287,40564901414425672137713545389419),(2096893,24732855169437129554391305583403)]⟩ else 
  if s.den=579396340263216272799711780184757193053576086017912316993585 then some ⟨4811647,30367493,30367493,61254324876121375348287862876749,[(61,85119641923893259356547862563745),(37591,23573518128506402274659268283293),(98047,35570860659567263491237323997574),(524287,40564901414425672137713545389419),(1048447,46931870231860103112983289822728),(3405823,22410962071906196765296009613423)]⟩ else 
  if s.den=1716420535979884917254670880880794594549572367440149437085002744045 then some ⟨4811647,271914133,271914133,50796077301587261248494883418596,[(61,85119641923893259356547862563745),(1663,21810946680098361096649600302409),(98047,21508200074147471243343023246422),(524287,40564901414425672137713545389419),(2096893,22302371173429226281677317869267),(4811647,11582282638708534621674632242106)]⟩ else 
  if s.den=2787850662438483789367914787990646393684660213559829746325232284495 then some ⟨4811647,73646033,73646033,68185089322944299408860213174819,[(61,85119641923893259356547862563745),(98047,34879270172073926163915475528376),(524287,40564901414425672137713545389419),(1048447,40001105785037179052410939524658),(3405823,9241023665753685971473157486481),(4811647,11786760697340566135480113094747)]⟩ else none
private def state144 : State := ⟨3145327,[61,1663,37591,131071,1568767,3145327],0,802253641034550518238114751970389451846329096589882456801280,401310582909529780556363001430380869580946140772661526978905⟩
private def state145 : State := ⟨196583,[61,383,1663,37591,131071,196583],0,162587455278774688427707116928037702896787128320,81331047253288463357400616246674017705890377545⟩
private def state146 : State := ⟨374783,[383,1663,37591,131071,262111,374783],0,81246902452267057103586378814343576589959289467043840,40642043529176154626274519172778206189502765282120495⟩
private def pick146 (s : State) : Option Offer :=
  if s.den=195555166821029856879049911354140737477102412061419233405265 then some ⟨23986111,146290077,146290077,4652159242775413447398412503834,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,4652159242775413447398412503834),(374783,4652159242775413447398412503834),(4811647,4652159242775413447398412503834)]⟩ else none
private def state147 : State := ⟨499711,[383,1663,37591,131071,262111,499711],1,108329203269689409471448505085791435453279052622725120,54189427519412954708325260885227372087748420664474415⟩
private def pick147 (s : State) : Option Offer :=
  if s.den=289531007820769032258844245206785339966580142931382714275391284015 then some ⟨14434943,221446987,221446987,3380827263252664881329542180393,[(37591,3073262558509666816675853958960),(131071,10141282475904666512092000695347),(262111,3380827263252664881329542180393),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(3405823,3073262558509666816675853958960)]⟩ else 
  if s.den=356557434048517715013767571358731429862023969734467559936778768655 then some ⟨14434943,330637061,330637061,3392404411742750709383667136968,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(262111,3369250114762579053275417223818),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=409040929369429900426760620242594245412687460562500999903707164335 then some ⟨4811647,144955065,144955065,11786760697340566135480113094747,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,4695004854379368716275966037224),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=3724662127358590910330328864268310887576561680514779269176152166825079665 then some ⟨4811647,101763705,101763705,11786760697340566135480113094747,[(383,27113823876025832013497743207530),(262111,6687696107781029856634536005382),(499711,10639974203868356764326386018562),(3405823,6687696107781029856634536005382),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=5146886236716612450713979107811720742366813867750764363036485129145111665 then some ⟨33554167,431019649,431019649,1578964521503466137634827907495,[(1663,12488988692968542870679660711749),(262111,1578964521503466137634827907495),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(4194271,1578964521503466137634827907495),(14434943,2946689587444405313098395335976)]⟩ else none
private def state148 : State := ⟨1495231,[1663,37591,131071,524221,1495231],1,169921994229982152948231740338055306770158829169439450071040,84999889371160772962410603997972985100329693144751546854515⟩
private def state149 : State := ⟨3405823,[61,37591,131071,524221,1568767,3405823],1,607186262112875788676992439402089838295259723747857778988852183040,303732026012658042067842391035110729406838370793583446952658425165⟩
private def pick149 (s : State) : Option Offer :=
  if s.den=303732026012658042067842391035110729406838370793583446952658425165 then some ⟨14434943,140552977,140552977,4842051362895550244565429694624,[(61,26768580624486745430205772138543),(37591,10330725498692000555177958185762),(131071,10141282475904666512092000695347),(524221,4842051362895550244565429694624),(1568767,13556920039665645979016505735407),(3405823,4842051362895550244565429694624)]⟩ else 
  if s.den=1273934428476137258761931373289224914139949380306774037633573605575229715 then some ⟨191389573,2032659241,2032659241,917688441715117774315423900727,[(61,482190018387830259939487851180),(37591,2210017032696980172907720366413),(524221,373673625370839748555760495033),(1568767,510613451181686745197307644470),(3405823,334814965595050728390509019345),(4194271,334814965595050728390509019345)]⟩ else 
  if s.den=4923447685162413318779929338306381975554644761734188781329513208512999129356167438445715 then some ⟨383729771,2670461717,2147483646,476489174837216041021338069543,[(61,657338944481595173835895870735),(524221,293716299870151422203758208391),(3405823,260187331680209531666882282967),(4811647,502014490366409406223523909656),(50200543,279766707298131454621444443426),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=118094684295089868484242370891705362205120386836865220245981729112757337655287784093332917733485 then some ⟨67108351,2373759377,2147483646,286703336671801561008325072059,[(524221,286703336671801561008325072059),(3405823,286703336671801561008325072059),(7995391,2659988498224531496395127078736),(14434943,2946689587444405313098395335976),(50200543,286703336671801561008325072059),(67108351,1267660295320767004035539524237)]⟩ else none
private def state150 : State := ⟨4811647,[61,1663,524221,1568767,4194271,4811647],1,3597909003624131024931289139928968953318926685226341982094684692687093760,1799777255298916124739914789022500344394510523860150212696746583291391635⟩
private def state151 : State := ⟨7995391,[1663,37591,524221,1568767,4194271,7995391],1,5978553057976050659501158384627254308215089688116257230974498806735831040,2990643924839385826412534428422824461368169753906870198342408194393467155⟩
private def pick151 (s : State) : Option Offer :=
  if s.den=2990643924839385826412534428422824461368169753906870198342408194393467155 then some ⟨15990781,386569985,386569985,3257406160343196937175309197328,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(524221,1760521406859554620948517808137),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(7995391,3835896594002842712614056059506)]⟩ else none
private def state152 : State := ⟨524221,[61,383,1663,37591,131071,524221],1,113642561308199766289265973666999707583946055976222720,56847329523773097910898452478562165378011620374879565⟩
private def pick152 (s : State) : Option Offer :=
  if s.den=374045987849673121228534593045271264578326407539902701236550932205 then some ⟨14434943,231269217,231269217,2942738089703814437728429784339,[(61,26870899862833684075054052217167),(1663,12488988692968542870679660711749),(37591,10228406260345061910329678107137),(524221,2942738089703814437728429784339),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=812060955180812229452768558548990968155213221789325016164652625645 then some ⟨4811647,109897885,109897885,21231302982852572271603787034773,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(37591,25915733274160232277714749531813),(524221,6192700922696346039113939407147),(3405823,6192700922696346039113939407147),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=3430851957115230821637512703618196833506649878340414882405942143778678835 then some ⟨15990781,332034613,332034613,12390623734944257795317757623130,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(524221,2049680085135813617500020140562),(1568767,13556920039665645979016505735407),(4811647,11182897659736874475642468566364),(7995391,3835896594002842712614056059506)]⟩ else 
  if s.den=3907350658812889621409725476436576744951127232982940346053602312226887315 then some ⟨7995391,80478445,80478445,11786760697340566135480113094747,[(61,21279906488690295119593243647405),(383,27113823876025832013497743207530),(524221,8456484638114925393088164350884),(3405823,8456484638114925393088164350884),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=5399332513988724073565986824136687123726060728233265717895642222976039315 then some ⟨14434943,264409089,264409089,2573908243531964693266460347979,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(524221,2573908243531964693266460347979),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(14434943,2946689587444405313098395335976)]⟩ else 
  if s.den=31240796291316648363012726386771717777391538118446704396373857444758044796365165 then some ⟨15990781,111713555,111713555,11786760697340566135480113094747,[(383,27113823876025832013497743207530),(524221,6092051531632637838145507184545),(3405823,6092051531632637838145507184545),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747),(7995391,6092051531632637838145507184545)]⟩ else 
  if s.den=499564731760056725626945007863787835972074837305233310174151548524345492326864949543865 then some ⟨15990781,277225105,277225105,11786760697340566135480113094747,[(383,27113823876025832013497743207530),(524221,2454917399496978915119354774394),(3405823,2454917399496978915119354774394),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747),(15990781,2454917399496978915119354774394)]⟩ else none
private def state153 : State := ⟨200800771,[61,262111,1048573,4811647,54493183,200800771],1,6274746485069089730658266270481973518345155505088264711489882510190250956402196480,3138807806338653830890147581622730490005645980738619299512380481232455770930543065⟩
private def state154 : State := ⟨54493183,[61,383,131071,262111,1048573,4811647,54493183],1,31248617336337181665109665367631024438218571714894924365579045234897059840,15631452960599707213724530876540959546443404745386258001531181776351126515⟩
private def pick154 (s : State) : Option Offer :=
  if s.den=15631452960599707213724530876540959546443404745386258001531181776351126515 then some ⟨602331077,10564326809,2147483646,372806048954389829429360415497,[(61,513856668269692650119112335486),(383,181979798133389615010844039619),(131071,191447899102240236729405171577),(262111,64421022384700151974136946152),(1048573,316913557049165736464488099147),(4811647,64421022384700151974136946152),(54493183,64421022384700151974136946152)]⟩ else none
private def state155 : State := ⟨100650623,[61,383,1663,1048573,4811647,67108351,100650623],0,3873304738710148647005950813408481700943826677528084335443961402201368288538132480,1937537900665157743412342405283040392265586014998189668379924446658379137986541965⟩
private def pick155 (s : State) : Option Offer :=
  if s.den=1937537900665157743412342405283040392265586014998189668379924446658379137986541965 then some ⟨2147483647,33120483149,33120483149,20548152355755265583512614926,[(61,69988760749463894568851827619),(383,41133459432670637521341372856),(1663,20548152355755265583512614926),(1048573,20548152355755265583512614926),(4811647,36229794723278775449719753769),(67108351,33721811305025012764815930846),(100650623,105650850959769181714088778277)]⟩ else 
  if s.den=6700643644350028130451935517856217205404430330604561388447543611836269256319524684312260092302920285 then some ⟨13615448981503,250401750345877,250401750345877,2717891280319809444477024,[(61,20294099004679575481987087),(383,17913376524892799070210051),(1663,18683276329386805605989325),(1048573,7944452844725365437155218),(4811647,9853343713321008657297400),(67108351,2717891280319809444477024),(1610409967,13081862273313589667679781),(2147483647,2717891280319809444477024)]⟩ else 
  if s.den=58939316177144324966750105535562877493550990300692132292523715118006558343806487066047996418708905749170877429155 then some ⟨21424894200967,388728011794573,388728011794573,1750747857608799766845082,[(61,20294099004679575481987087),(383,12686814960487243077531857),(1663,11910427317237990184305836),(4811647,9853343713321008657297400),(67108351,1750747857608799766845082),(1610409967,5825441549809269407180321),(2147483647,1750747857608799766845082),(8796067856383,1750747857608799766845082)]⟩ else none
private def state156 : State := ⟨536866807,[61,262111,1048573,4811647,163053823,536866807],1,3368703116448261863164083151447721744334493078280364433916614147540867503682594388406435840,1685121728646028338585265270581952998961318303669400775788430808939137502010668564060847755⟩
private def state157 : State := ⟨163053823,[61,262111,1048573,4811647,67108351,163053823],1,6274746485069089730658266270481973518345155505088264711489882510190250956402196480,3138807813547743395104822098979110472295073931939697616262632547031609465866397965⟩
private def state158 : State := ⟨401554051,[61,1663,1048573,4811647,67108351,401554051],1,15452872030479030539617491265994255119390475182221419796614971010865875567813591040,7729968973745246330181628942728836075966217637932254219671400033257673486555407705⟩
private def pick158 (s : State) : Option Offer :=
  if s.den=2713736861802049682786785445934976643063551358245658260524081022429677358037613102800289468034752545 then some ⟨653918207,12451188721,2147483646,54658615260890392452894957199,[(61,332498518417543057419157091566),(1048573,316913557049165736464488099147),(4811647,54658615260890392452894957199),(401554051,54658615260890392452894957199),(536866807,54658615260890392452894957199),(653918207,260187255484328270850319723765)]⟩ else none
private def state159 : State := ⟨67108351,[61,383,1663,262111,1048573,4811647,67108351],1,38482669900885548876537027861928423821235590924186265705058732693017067520,19250133212440798736162243181376437106261985233794227665932325591848339955⟩
private def pick159 (s : State) : Option Offer :=
  if s.den=5055365206607600119931284399771976858370134219558585763261803430897713143192012691965290635 then some ⟨587020933,4497335139,2147483646,151326221597353126883957850148,[(61,332498518417543057419157091566),(262111,151326221597353126883957850148),(1048573,316913557049165736464488099147),(4811647,151326221597353126883957850148),(489161471,347822127704698752907374179047),(536866807,151326221597353126883957850148)]⟩ else none
private def state160 : State := ⟨4811647,[61,383,1663,131071,262111,1048573,4811647],1,573440842369151739511305952825788715855153035559363247439882485760,286851530779541859643701320888907508787721296173619698477352328205⟩
private def pick160 (s : State) : Option Offer :=
  if s.den=286851530779541859643701320888907508787721296173619698477352328205 then some ⟨200800771,1542997149,1542997149,1223791366396388473653357871341,[(61,1294995860832712055133983275802),(383,847413609502726876900817231035),(1663,857706685436029780684608884098),(131071,1365012598955779841354311767270),(262111,847413609502726876900817231035),(1048573,595127803587973824241744114096),(4811647,578544411845516965454647141271)]⟩ else 
  if s.den=1204456305525388406540895804356667928483372598965632937108278579416316038674784968233318995 then some ⟨511701181,28250771161,2147483646,24090129432692866621700260456,[(1048573,316913557049165736464488099147),(4811647,24090129432692866621700260456),(100650623,422603404232706373432086183987),(163053823,521733193956868551037044924836),(255850591,83125264063798793298266555678)]⟩ else none
private def state161 : State := ⟨25100287,[61,1663,37591,131071,262111,6291437,25100287],0,18820163787649774871156448524520653967851768601870930280882680454478561280,9414384958215647977725716458789212438140889580334742461955484888993755785⟩
private def pick161 (s : State) : Option Offer :=
  if s.den=631783850225056038181657561842903503312324605409346594631512826305789000028060535 then some ⟨73377631,3588346129,2147483646,189659723275228371071878059304,[(61,332498518417543057419157091566),(1663,189659723275228371071878059304),(37591,2210017032696980172907720366413),(262111,189659723275228371071878059304),(6291437,1690205913068550438734848285489),(25100287,189659723275228371071878059304),(67108351,1267660295320767004035539524237)]⟩ else none
private def state162 : State := ⟨31981567,[383,1663,37591,131071,262111,6291437,31981567],0,23979738716378825423301166788423183123529146417005258425772188150876078080,11995352216688436520588370505475492629531933860082055973096016431797826185⟩
private def pick162 (s : State) : Option Offer :=
  if s.den=804988306926155655664863094399496781280541983191171501044174027406856080659970935 then some ⟨163053823,1257109477,1257109477,541372685747302601018216025162,[(383,847413609502726876900817231035),(1663,541372685747302601018216025162),(37591,2210017032696980172907720366413),(262111,847413609502726876900817231035),(6291437,1690205913068550438734848285489),(31981567,541372685747302601018216025162),(67108351,1267660295320767004035539524237)]⟩ else none
private def state163 : State := ⟨6291437,[61,383,1663,37591,131071,262111,6291437],0,749798718948952891343575361546475242349879356040493650147866050560,375070809278620916873409314355218824316267363012014263500472520055⟩
private def state164 : State := ⟨67108351,[383,262111,1048573,7995391,14434943,54493183,67108351],0,50300047555926411175556936394742716370002257108692557837496996464541461029574988718407680,25161523715006063919162377791590465913789801867466860155829232688709977486391073059976435⟩
private def state165 : State := ⟨54493183,[383,131071,262111,1048573,7995391,14434943,54493183],0,749534835186034834763293492809102455235411787622091477339467320916202219204771840,374938786903079527601004199784173893853982522495104374652705036497022218388156685⟩
private def pick165 (s : State) : Option Offer :=
  if s.den=374938786903079527601004199784173893853982522495104374652705036497022218388156685 then some ⟨230959087,1709946343,1709946343,398003561122196526681743495424,[(383,847413609502726876900817231035),(131071,398003561122196526681743495424),(262111,847413609502726876900817231035),(1048573,398003561122196526681743495424),(7995391,2659988498224531496395127078736),(14434943,736672392076666962635481072880),(54493183,398003561122196526681743495424)]⟩ else none
private def state166 : State := ⟨461918173,[262111,1048573,67108351,163053823,255852511,461918173],0,4108156606960305672807781448052663907526740947155103192988401756429640706844125780573536237382550982467133762437120,2055017541755876255255828393683123803047022983452348255444254529044181231607939475559370460991940573579548171245335⟩
private def state167 : State := ⟨67108351,[383,1663,262111,1048573,7995391,14434943,67108351],0,923052093192543331209219420813118873178749421371534425984302852711661352538603520,461737089481560728782577772922357387598184563149244927678921465987956282281970445⟩
private def pick167 (s : State) : Option Offer :=
  if s.den=461737089481560728782577772922357387598184563149244927678921465987956282281970445 then some ⟨230959087,1469211679,1469211679,463217617698965301327930170139,[(383,847413609502726876900817231035),(1663,463217617698965301327930170139),(262111,847413609502726876900817231035),(1048573,463217617698965301327930170139),(7995391,2659988498224531496395127078736),(14434943,736672392076666962635481072880),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=75287997660861564834665441669816254220176780881069305021406661546100743782942445030261235 then some ⟨230959087,10451828089,2147483646,65114420945952560904845668560,[(262111,65114420945952560904845668560),(1048573,316913557049165736464488099147),(7995391,2659988498224531496395127078736),(14434943,736672392076666962635481072880),(67108351,1267660295320767004035539524237),(163053823,521733193956868551037044924836)]⟩ else 
  if s.den=27284719837413423517916965369639470738501784949325188805968471267235635035176502796960524862058365 then some ⟨401554051,4426774673,2147483646,153738282183823483469800997225,[(383,153738282183823483469800997225),(1663,153738282183823483469800997225),(262111,153738282183823483469800997225),(1048573,316913557049165736464488099147),(67108351,1267660295320767004035539524237),(230959087,1473344793722202656549197667988),(255852511,1329994249112265748197563539368)]⟩ else none
private def state168 : State := ⟨25100287,[1663,37591,131071,262111,1048573,15990781,25100287],1,382457288308427120988960732368824461679462869895635697484685244353804033998192640,191316084155100905776716774469114479436749526706578246021321500562423518778815655⟩
private def state169 : State := ⟨307945471,[383,262111,1048573,15990781,54493183,67108351,307945471],1,17159191361204310381881486900825530102624798569238463944571859117210735643422489541301687424122880,8583518760957870050649555780815761758040494645329851335814697849623470298777420027763289705456295⟩
private def state170 : State := ⟨67108351,[383,37591,262111,1048573,15990781,54493183,67108351],1,55721525144569459303111581068565054603643591061596982807955880959375611937630599554007040,27873502192074356081858257888831759302089215156308797721576810751743351012872730405453145⟩
private def state171 : State := ⟨15990781,[383,1663,37591,131071,262111,1048573,15990781],1,15237167330846049295886992705773912302498794830387432107738574328462049280,7622067594490091120341244483344532253226806797331769394561962600763231065⟩
private def pick171 (s : State) : Option Offer :=
  if s.den=7622067594490091120341244483344532253226806797331769394561962600763231065 then some ⟨100650623,866841899,866841899,2543140522755661574554707393007,[(383,2124895073154114860018632264036),(1663,2048970497699397098301174645267),(37591,2210017032696980172907720366413),(131071,1693473424329539826023138688251),(262111,847413609502726876900817231035),(1048573,785108258642072084389115592189),(15990781,1648394581662256802126440276868)]⟩ else 
  if s.den=415350724264918327107430458078634048124490723312644021331664232842546690096329895 then some ⟨200800771,1439180359,1439180359,1373668127450167195687172821683,[(383,847413609502726876900817231035),(37591,2210017032696980172907720366413),(131071,713212461447573510191688784810),(262111,847413609502726876900817231035),(1048573,472883561525784362741396483208),(15990781,634604045362777357853762634686),(54493183,707829962579653925811001417408)]⟩ else 
  if s.den=511504387476766700925843474565098524380365433164526243981321677460891778204123815 then some ⟨163479551,2560553757,2147483646,2181141815853967900416183570416,[(383,899168498294558320201670046673),(1663,672010037010082054436082930065),(37591,2210017032696980172907720366413),(262111,795658720710895433599964415397),(1048573,316913557049165736464488099147),(15990781,1365509746146975283287787185565),(67108351,1267660295320767004035539524237)]⟩ else none
private def state172 : State := ⟨100650623,[37591,1048573,7995391,50200573,54493183,67108351,100650623],0,441933731790033728010478971599167334526381816362899256285585861193461102184440954536151248523555619471360,221067903680808484185853502618750498990234533656484059414972319924070783100884779486466266764909176877785⟩
private def state173 : State := ⟨511705021,[262111,1048573,50200573,67108351,307945471,326959097,511705021],0,57878503513978470040112399852492353118711438144404580087686959908047125169217058932002112352459347612051599342038374470127462645760,28952484255088462630217561500668443096278888672659075837798918014107153166399670332169479118956885391406598537332909405946866924115⟩
private def state174 : State := ⟨307945471,[262111,1048573,50200573,54493183,67108351,255852511,307945471],1,345942713629438665153614257467954706102159695845562577740466287090981641403102300682832327238439569855804824616960,173050448985900288755402459095011803402537937492021784145334484124009548627249629361014715111956544783440443733895⟩
private def pick174 (s : State) : Option Offer :=
  if s.den=90623761107805903926318717641672202430168029256333737617901177512039190028770988552834332803654366453219462056326919834224305808595 then some ⟨1023410041,14334669377,2147483646,306074786838449961114568145469,[(262111,47476835073283527111707950407),(1048573,316913557049165736464488099147),(50200573,258796533597490388110985775097),(54493183,47476835073283527111707950407),(67108351,47476835073283527111707950407),(307945471,89412997245460070527691132083),(1023410041,47476835073283527111707950407)]⟩ else none
private def state175 : State := ⟨67108351,[37591,262111,1048573,7995391,50200573,54493183,67108351],1,4390769915048253729758088450590900802824449616555772732075519583400308598031552735690453826928640,2196388825937108051341654413989573606417066426468955481924561161673790962037907897365585772528295⟩
private def pick175 (s : State) : Option Offer :=
  if s.den=287553453359245981446790880696747301262773066591558004723978711317694530030958931571428278539848183380160290498645 then some ⟨536866807,4079414487,2147483646,480356749788777595192479829411,[(37591,166829023138162162173727951186),(262111,166829023138162162173727951186),(1048573,316913557049165736464488099147),(50200573,282435660217970174612776960283),(54493183,166829023138162162173727951186),(67108351,364750112708969582753430820314),(511705021,664997124556132874098781769684)]⟩ else 
  if s.den=154377904346801813986919860516380658914812044226608119151453367081105424939086532740884192329194916476057122308199978976515 then some ⟨536866807,10072180593,2147483646,282435660217970174612776960283,[(37591,67568758081527870290316707278),(262111,67568758081527870290316707278),(1048573,316913557049165736464488099147),(50200573,282435660217970174612776960283),(54493183,67568758081527870290316707278),(511705021,664997124556132874098781769684),(536866807,67568758081527870290316707278)]⟩ else none
private def state176 : State := ⟨7995391,[383,1663,37591,131071,262111,1048573,7995391],1,952871931519424709553728686050120144374352350647231142775792599040,476653866655424217262511723682822762267009147166218422637516116365⟩
private def pick176 (s : State) : Option Offer :=
  if s.den=6880471395900649217003972768193296652426827819822974456322454801310142195 then some ⟨67108351,1827215893,1827215893,372459946549883105097723235962,[(383,2866754629429617233336477672221),(1663,1307110941423894724983329237081),(131071,1457149971602761841647777676029),(262111,847413609502726876900817231035),(1048573,372459946549883105097723235962),(7995391,2659988498224531496395127078736),(14434943,2946689587444405313098395335976)]⟩ else 
  if s.den=600607127863378676927048912561638963745519590203194629430877050061124776292840615 then some ⟨67108351,1635313809,1635313809,4387282907532619163273332996103,[(1663,1825979870052078136502710824133),(37591,2210017032696980172907720366413),(131071,658802803614716833929081820508),(262111,2420402967561599589506656546679),(1048573,416167667695562721764278341555),(7995391,2706019846813420486516032260731),(50200573,416167667695562721764278341555)]⟩ else 
  if s.den=651964552870013918767093635408751028226609374738166676428055292107542948172321165 then some ⟨95944691,792244777,792244777,3471685079812889330716386331916,[(37591,2210017032696980172907720366413),(131071,859033411894461661975398816500),(262111,3289969446692440431942698028870),(1048573,859033411894461661975398816500),(7995391,2659988498224531496395127078736),(25100287,859033411894461661975398816500),(54493183,1040749045014910560749087119546)]⟩ else 
  if s.den=32728994129763493240083554042172390831314964459027692126193968939481033620359825223027545 then some ⟨100650623,1308499927,1308499927,1257387577037136055526903610958,[(37591,2210017032696980172907720366413),(131071,736826000443929938594412874801),(262111,520110639518497219546844663190),(1048573,520110639518497219546844663190),(7995391,2659988498224531496395127078736),(50200573,520110639518497219546844663190),(54493183,824110512992685065971270628134)]⟩ else 
  if s.den=40305753949757496297135999818354776714310603336732146513162227313346532942256426778475865 then some ⟨163479551,1175813519,1175813519,1119683551972085298317056114935,[(1663,961814499860332956020910640503),(37591,2210017032696980172907720366413),(262111,578803290525763147758763959971),(1048573,578803290525763147758763959971),(7995391,2659988498224531496395127078736),(50200573,578803290525763147758763959971),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=43752266053558951435507606934876492473842209459819422418237360790160521913522937225548915 then some ⟨100650623,1123968943,1123968943,1106334531770546472735489022326,[(37591,2210017032696980172907720366413),(262111,605501369126243666082105628842),(1048573,605501369126243666082105628842),(7995391,2659988498224531496395127078736),(25100287,605501369126243666082105628842),(54493183,975163558259274648762685216765),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=4056799245527802701226931497445295111321255241347969330677055879155944755528132381007478802713895 then some ⟨100650623,2989581061,2147483646,227645519541199999235193581147,[(1663,227645519541199999235193581147),(37591,2210017032696980172907720366413),(1048573,316913557049165736464488099147),(7995391,2659988498224531496395127078736),(50200573,227645519541199999235193581147),(67108351,1267660295320767004035539524237),(100650623,422603404232706373432086183987)]⟩ else 
  if s.den=4403692835952459829210584959234439395547029585827318333895756925405428800601235756541389811724045 then some ⟨100650623,2806709621,2147483646,242477785642605643431023538315,[(37591,2210017032696980172907720366413),(1048573,316913557049165736464488099147),(7995391,2659988498224531496395127078736),(25100287,242477785642605643431023538315),(54493183,242477785642605643431023538315),(67108351,1267660295320767004035539524237),(100650623,422603404232706373432086183987)]⟩ else 
  if s.den=6589166558422832053539955836240720455960752708028073119237976511345827512806789576609610874536615 then some ⟨163479551,1290228837,1290228837,527475990557074277302600092842,[(37591,2210017032696980172907720366413),(262111,527475990557074277302600092842),(1048573,527475990557074277302600092842),(7995391,2659988498224531496395127078736),(50200573,527475990557074277302600092842),(67108351,1267660295320767004035539524237),(163479551,527475990557074277302600092842)]⟩ else none
private def state177 : State := ⟨1048573,[61,383,1663,37591,131071,262111,1048573],1,119177637759277432495333397793394012998281053717845371781120,59616079645813971732278224252300201737101931245916356390515⟩
private def pick177 (s : State) : Option Offer :=
  if s.den=59616079645813971732278224252300201737101931245916356390515 then some ⟨25100287,171121115,171121115,6101513641436611202321215536131,[(61,21279906488690295119593243647405),(383,6101513641436611202321215536131),(1663,12488988692968542870679660711749),(37591,4637412886201672954868869537375),(131071,10141282475904666512092000695347),(262111,3977093848657291222808764510818),(1048573,3977093848657291222808764510818)]⟩ else 
  if s.den=774097088225239616194028255283515186396352657954643850572989292045 then some ⟨14434943,459362705,459362705,3380827263252664881329542180393,[(383,27113823876025832013497743207530),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(262111,3380827263252664881329542180393),(1048573,1481541114318100610555115080280),(12984703,1481541114318100610555115080280)]⟩ else 
  if s.den=1093621628767227343743406782921465586847504827261106729584658099605 then some ⟨18344407,1205087785,1205087785,4833038194631577457651863825509,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,1928616331873752305007220535278),(1048573,564742869617483449080640390745),(18344407,2431381990227350067830898838259)]⟩ else 
  if s.den=1496380708924789039090070592583095473759157022526768123396210577805 then some ⟨31981567,206278717,206278717,3380827263252664881329542180393,[(61,4637412886201672954868869537375),(1663,12488988692968542870679660711749),(37591,4637412886201672954868869537375),(131071,10141282475904666512092000695347),(262111,3380827263252664881329542180393),(1048573,3299248433089085612873717916636),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=41175325875387648245705266458648523327291431476787315538693525343545418855 then some ⟨27516611,406166837,406166837,1675579273947166018693813780921,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,1675579273947166018693813780921),(1048573,1675579273947166018693813780921),(25100287,13556911938012916006748871603765),(27516611,6183217350133630438664940353606)]⟩ else 
  if s.den=47856599899985638614524711691425970961425222179460344031860176140179320435 then some ⟨31981567,491870637,491870637,3729763568114791201417510525075,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(262111,3031890958390538561241573835712),(1048573,1383625454840633080780443527195),(25100287,13556911938012916006748871603765),(31981567,1383625454840633080780443527195)]⟩ else none
private def state178 : State := ⟨16777183,[37591,131071,262111,3405823,11961847,16777183],1,116156580798950982768705996063833780788224065039097121348941702315155074716794880,58104851299073513955560697177611011158260473578421190451722396498565095034950215⟩
private def state179 : State := ⟨3405823,[37591,131071,262111,524287,1495231,3405823],1,578797267976066220248973232482606829309339987779012529909231779840,289531025903296628361255060716765881902465385503844422646550495215⟩
private def state180 : State := ⟨14434943,[1663,262111,524287,4194271,11961847,14434943],0,123076247100045366854923370030788835437796285227114712724280263169228671276810240,61566269535103062390014578756367706030708956246002707194403319127064052488595655⟩
private def state181 : State := ⟨11961847,[1663,37591,262111,524287,4194271,11961847],1,8526271186091568270366921411734526676223772342110555657457366178159656960,4265085739174935598291907266718525042371761097082455205704887031910278585⟩
private def state182 : State := ⟨1495231,[1663,37591,131071,262111,524287,1495231],1,169943387554984115517705328426426858613169672824847241052160,85010590950644419384464507027160801340077093114893058930705⟩
private def pick182 (s : State) : Option Offer :=
  if s.den=82088832402222069732846293507490110028210665355242942975444911243224102905416135 then some ⟨23923693,429585293,429585293,13196256661931555300610017651486,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,2358426020951829963840180011096),(4811647,10377264732749576970350208538009),(11961847,1584236576371521468559095236214),(16777183,3131777572779827051140534594465)]⟩ else 
  if s.den=1963868025119213314113206742061086592851133297284568108161050594995141768109583650986555 then some ⟨28869881,572319097,572319097,4699554603398322950607476497227,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,2062099923107006812051607863559),(4811647,1189135112578423932840999039499),(16777183,2934226840883278283281486496108),(23923693,3555913905901279218938458062999)]⟩ else none
private def state183 : State := ⟨4811647,[61,1663,131071,262111,1568767,3145721,4811647],0,2698786930205308308269017251007820736583970151865173488879308702262231040,1350010504474761922385115606745290241310711930765051252835641890170231095⟩
private def state184 : State := ⟨7995391,[1663,37591,131071,262111,1568767,3145721,7995391],0,4484504982797594588271551530072424635949591965260466516170283812032348160,2243277995535202645036232262285831210760784067250052612226294997926916535⟩
private def state185 : State := ⟨4194271,[61,37591,262111,524287,1568767,3405823,4194271],1,2547024970227946195657549070427581178943941297544240725872737988923883520,1274094818220690462580699197299779792415205878346914068434483557404645105⟩
private def pick185 (s : State) : Option Offer :=
  if s.den=1274094818220690462580699197299779792415205878346914068434483557404645105 then some ⟨191865251,2228297203,2147483646,909594366638961216509034361212,[(61,408460337144334932806253718788),(37591,2210017032696980172907720366413),(262111,305419193151442880901353990016),(524287,429321155652453293963780030875),(1568767,478480054226029667968738801454),(3405823,305419193151442880901353990016),(4194271,305419193151442880901353990016)]⟩ else none
private def state186 : State := ⟨67108351,[61,262111,524287,3405823,4811647,50200543,67108351],1,9843633994384221784889300632731227649652019904728708429988376173136298520591978033315840,4924067552636666962336825142435419578417533899243511102372675820983239462998920222197105⟩
private def pick186 (s : State) : Option Offer :=
  if s.den=4924067552636666962336825142435419578417533899243511102372675820983239462998920222197105 then some ⟨191865251,5830499161,2147483646,607855121177788714850112120079,[(61,741507209606377026569155433412),(262111,116724951852175890730181208728),(524287,357773682445151634138736449637),(3405823,260187331680209531666882282967),(4811647,417846225241627553490264346979),(50200543,210704639088379064529153687609),(67108351,1267660295320767004035539524237)]⟩ else none
private def state187 : State := ⟨4811647,[61,131071,262111,524287,1568767,3405823,4811647],1,2921934391462298309800426550692165440034231746640692544537909796725063680,1461635290091443924869192656027684796436674721049329916126205842573211985⟩
private def pick187 (s : State) : Option Offer :=
  if s.den=3616693832366295630241226319506042820251204825541203343998152516321542608615974582295821382308603955398105 then some ⟨51539607551,983816988379,983816988379,2227854010438331812212125187,[(262111,1511266464177041993149065750),(524287,964930052809947891828092107),(1568767,3309794799728277742468900450),(3405823,949589825883276138724212317),(4811647,691759485636875465165654787),(31981567,691759485636875465165654787),(536866807,1073344669175849612979616910),(2147483647,1454904612764244006238119096)]⟩ else none
private def state188 : State := ⟨7995391,[37591,131071,262111,524287,1568767,3405823,7995391],1,4855303392522172903710298849789455509198963896202926740496820982220062720,2428762052511233665708190800212452570246034493928029834155793444086250705⟩
private def pick188 (s : State) : Option Offer :=
  if s.den=2045560954052998364681610094532772099472189263668056672945317036134728900221186436560145 then some ⟨67108351,1545164001,1545164001,4988999985025235188457312638357,[(37591,2210017032696980172907720366413),(131071,696994790682529035255729445353),(262111,1772654541480094574201771722430),(3405823,440448219995695412869477804294),(7995391,2659988498224531496395127078736),(16777183,3104022970212182327553335449053),(50200543,440448219995695412869477804294)]⟩ else 
  if s.den=118109552545624425343505849456049126674505508656729806183088855294504047505303805950050141905295 then some ⟨67108351,2646904149,2147483646,257117256814529601965858422501,[(262111,257117256814529601965858422501),(524287,257117256814529601965858422501),(3405823,257117256814529601965858422501),(7995391,2659988498224531496395127078736),(14434943,2946689587444405313098395335976),(50200543,257117256814529601965858422501),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=130839726126045159576927446881546446694890022927237780353287144158110269453153330734575727678765 then some ⟨100650623,1178484583,1178484583,1852916242931414236829569856515,[(37591,2210017032696980172907720366413),(262111,577491418775630200099740477355),(524287,577491418775630200099740477355),(3405823,577491418775630200099740477355),(15990781,1693735319069528946874400899467),(50200543,577491418775630200099740477355),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=137274222496483486859479493469048451054386591844667494695906539467209070325887357021117443270895 then some ⟨100663097,1084799741,1084799741,736672342637515490054909434403,[(37591,2210017032696980172907720366413),(262111,627364395583753118656717318357),(3405823,627364395583753118656717318357),(7995391,2659988498224531496395127078736),(16777183,627364395583753118656717318357),(50200543,627364395583753118656717318357),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=13816736016111678261618924473384157815809017352012502568992188747148680999551375511998894821382739517585 then some ⟨100650623,2672823337,2147483646,254623911884033705938399330455,[(37591,2210017032696980172907720366413),(3405823,254623911884033705938399330455),(7995391,2659988498224531496395127078736),(16777183,254623911884033705938399330455),(50200543,254623911884033705938399330455),(67108351,1267660295320767004035539524237),(100650623,422603404232706373432086183987)]⟩ else 
  if s.den=13818448374763099396634009620585690726187469770359172951321025485321994965494620630890376240370100661815 then some ⟨100663097,2672701185,2147483646,254635549107176725753855350973,[(37591,2210017032696980172907720366413),(262111,254635549107176725753855350973),(3405823,254635549107176725753855350973),(7995391,2659988498224531496395127078736),(50200543,254635549107176725753855350973),(67108351,1267660295320767004035539524237),(100663097,254635549107176725753855350973)]⟩ else none
private def state189 : State := ⟨33554167,[61,1663,262111,1568767,4811647,16777183,33554167],1,2025677909488083977674874006287293617857889883861517632787040750904970704060420697620480,1013302087213112079276278427376171640527484304550899157358444080836617176567797641291545⟩
private def pick189 (s : State) : Option Offer :=
  if s.den=1013302087213112079276278427376171640527484304550899157358444080836617176567797641291545 then some ⟨326959103,2791477037,2147483646,741953838880969198344048576544,[(61,701616319122444710981790757447),(1663,442783697402232610424749865064),(262111,243800942949285284386435457848),(1568767,387789456499394803434294068543),(4811647,457737115725559869077629022944),(16777183,243800942949285284386435457848),(33554167,633830307042730286126058675436)]⟩ else none
private def state190 : State := ⟨50200543,[61,1663,262111,4194271,4811647,16777183,50200543],1,3030625972459951240542233985568694771516736366759116358703982224968237080052055765155840,1516005895814119989911483246580667063368925788335991438489184919808442168951186238864305⟩
private def state191 : State := ⟨31981567,[1663,262111,524287,1568767,4194271,4811647,31981567],1,115081258462562792946613268142429215648973460803766140045317324420496117957918720,57566943704511040189748741562740802952803651181283691801517895795516353951081615⟩
private def state192 : State := ⟨4811647,[61,1663,262111,524287,1568767,4194271,4811647],1,3598361983457558833469743201534997147387315743986227943711744352887767040,1800003849233248645688584976550423653500269426488192145229090738284223345⟩
private def state193 : State := ⟨33554167,[1663,262111,1568767,7995391,14434943,16777183,33554167],0,48588266856293252191289598692632131281616089742921921567133329970378786582437165487167614484480,24305242532711220674979480654291192653301591438682437343846286118650477841617473782193299118055⟩
private def pick193 (s : State) : Option Offer :=
  if s.den=24305242532711220674979480654291192653301591438682437343846286118650477841617473782193299118055 then some ⟨54493183,1294499831,1294499831,525735668359370320324707106790,[(1663,525735668359370320324707106790),(262111,525735668359370320324707106790),(1568767,525735668359370320324707106790),(7995391,2659988498224531496395127078736),(14434943,2946689587444405313098395335976),(16777183,525735668359370320324707106790),(33554167,633830307042730286126058675436)]⟩ else none
private def state194 : State := ⟨14434943,[1663,262111,524287,1568767,4194271,7995391,14434943],0,86310943846922094709959951106821911736730095602824605033987993315372088468439040,43175209710415519759768253612231672071582048860259999849596550359953565690170255⟩
private def pick194 (s : State) : Option Offer :=
  if s.den=1981545679640491075058954752355679328267189776651956680986100935627309314360185454964990609729091294385 then some ⟨54493183,11167693933,2147483646,60940489408546627199793729776,[(262111,60940489408546627199793729776),(4194271,60940489408546627199793729776),(7995391,2659988498224531496395127078736),(14434943,2946689587444405313098395335976),(16777183,60940489408546627199793729776),(50200543,60940489408546627199793729776),(54493183,60940489408546627199793729776)]⟩ else none
private def state195 : State := ⟨50200543,[1663,37591,262111,15990781,16777183,33554167,50200543],1,2702056530186489205839862026802755406759890884026474666925177785708594587141000063156001852899050127360,1351646038990186161974299108548563555475879076785454222123806731808373338502968863829638706189238086955⟩
private def state196 : State := ⟨33554167,[1663,37591,262111,1568767,15990781,16777183,33554167],1,53825244009038810532409011878491902533165594461017686719195269790474672687630637292615830077440,26924928660436724000660692226945902865550260617409142807953426555732142947198177992410136005685⟩
private def pick196 (s : State) : Option Offer :=
  if s.den=26924928660436724000660692226945902865550260617409142807953426555732142947198177992410136005685 then some ⟨163479551,1157733207,1157733207,2360692993193254645564717941784,[(1663,854131340642652232012682659297),(37591,2210017032696980172907720366413),(262111,587842457767454299967012360961),(1568767,587842457767454299967012360961),(15990781,1185958568807688538139252814198),(16777183,587842457767454299967012360961),(33554167,1393445963683037271417956431244)]⟩ else none
private def state197 : State := ⟨15990781,[1663,37591,262111,524287,1568767,4194271,15990781],1,95613774966523776433793079272066999595238634221506286642650265336919375342469120,47828752985607771051096409197158283850548274894865692275676556198489224316343085⟩
private def state198 : State := ⟨4194271,[61,1663,37591,262111,524287,1568767,4194271],1,747843978499166778922677469660082605250283425551126754016865812480,374093080650606465039639228844182387756265043235339613489744933135⟩
private def pick198 (s : State) : Option Offer :=
  if s.den=374093080650606465039639228844182387756265043235339613489744933135 then some ⟨16777183,256767741,256767741,3398702542625145636125944901844,[(61,26875368682676804263753152897530),(1663,12488988692968542870679660711749),(37591,10223937440501941721630577426775),(262111,3380827263252664881329542180393),(524287,2650507151682566412915356118912),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2991020450196133075119746133547716265424951720298445227639385230683180785 then some ⟨16777183,1286907397,1286907397,4323467443667223217296609281788,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(262111,2548033895292391481460103975309),(524287,528837378220366952267000773844),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(7995391,2769835310678816432492755975046)]⟩ else 
  if s.den=5400012295885907238278685008929728648865583791994662906366499194342536305 then some ⟨16777183,297165409,297165409,2290188269664579052425140151032,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(262111,2290188269664579052425140151032),(524287,2290188269664579052425140151032),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(14434943,2946689587444405313098395335976)]⟩ else 
  if s.den=6276228073108983724953129596297726404763818026862204762666719366528658705 then some ⟨18344407,952528825,952528825,4925032052972355001534193134610,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(37591,4764585634387211578572815888537),(262111,1836622473532974761124891226177),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(16777183,2602495294591854178506522067111)]⟩ else 
  if s.den=50180897449682910493636727796072475017110987777611830199582624022668939052028655 then some ⟨33554167,1891419073,1891419073,5366413755677613060028061775106,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(262111,1395240770827716702631022585681),(1568767,13556920039665645979016505735407),(4194271,359816998547247348671919210822),(7995391,2659988498224531496395127078736),(16777183,2429826650355874648609395769028)]⟩ else 
  if s.den=90596994490328012857626103394170691682360641680128394603422622052837296273128815 then some ⟨31981567,394121981,394121981,1726787052361529987658184471735,[(61,1777956674258817316668510066117),(1663,12488988692968542870679660711749),(262111,1726787052361529987658184471735),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(14434943,2946689587444405313098395335976),(16777183,1726787052361529987658184471735)]⟩ else 
  if s.den=115133682197936952806916265238231186343634216758697217083696705414383892448612935 then some ⟨18344407,364652297,364652297,4471074404314112101952237442301,[(1663,12488988692968542870679660711749),(262111,2290580122191217660706846918485),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(16777183,2713983542191945804474694242692),(18344407,2984029103680597242689124272867)]⟩ else 
  if s.den=4606122424784464856878042580839155899619770329988310681280373290902152263067277848403438383669527067065 then some ⟨54493183,1360190717,1360190717,5183961448855810612877364659150,[(37591,2210017032696980172907720366413),(262111,1577693077649519149781719701637),(7995391,2659988498224531496395127078736),(16777183,2654203182010585483019670757454),(33554167,1427672981245121481833087174518),(50200543,500345080536141408563038454308),(54493183,922585413964223520003151629498)]⟩ else none
private def state199 : State := ⟨15990781,[1663,131071,262111,524287,1568767,4811647,15990781],1,109687647603713873547091748530682472302328219026959215118031177736650708043694080,54868909476030679647236643513087033483205795537068497395896038811701027595512845⟩
private def pick199 (s : State) : Option Offer :=
  if s.den=54868909476030679647236643513087033483205795537068497395896038811701027595512845 then some ⟨28869881,517635241,517635241,3878839733909689715440062918029,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,2882814792595640047219021442758),(524287,1314757342500714565774220953522),(1568767,13556920039665645979016505735407),(4811647,1314757342500714565774220953522),(15990781,1773325781000471591851985377991)]⟩ else none
private def state200 : State := ⟨1568767,[61,1663,37591,131071,262111,524287,1568767],1,178301259074081694969395754414611786085948509193282351267840,89191442482044308782059916692121798461822100487865379583185⟩
private def pick200 (s : State) : Option Offer :=
  if s.den=89191442482044308782059916692121798461822100487865379583185 then some ⟨7995391,145458265,145458265,20788358944990004463663648971692,[(61,33387023659336511156558802549666),(1663,19025787496581963285653980990808),(37591,26358677312022800085654887594894),(131071,10141282475904666512092000695347),(262111,4678762900422859621808009430496),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407)]⟩ else 
  if s.den=280571393636058905066210303196658075979121479768788369727796301385 then some ⟨12984703,930657505,930657505,731273030288276595294580700624,[(61,26837726173174889530112945494707),(1663,12488988692968542870679660711749),(37591,10261579950003856455270784829597),(131071,10141282475904666512092000695347),(262111,731273030288276595294580700624),(1568767,13556920039665645979016505735407),(3145721,3380409156411872865108343529792)]⟩ else 
  if s.den=303770266208523593869041651648112340002638331749883130688141886255 then some ⟨16777183,156023695,156023695,4361931909392845278576111242998,[(61,26870899862833684075054052217167),(37591,10228406260345061910329678107137),(131071,10141282475904666512092000695347),(262111,4361931909392845278576111242998),(524287,4361931909392845278576111242998),(1568767,13556920039665645979016505735407),(3405823,4361931909392845278576111242998)]⟩ else 
  if s.den=429157736644401052218272251971897775203430924346135990075293355695 then some ⟨16777183,116905393,116905393,11786760697340566135480113094747,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,5821499901564651743027365853546),(524287,5821499901564651743027365853546),(1568767,13556920039665645979016505735407),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=713120456497954728037302819380940398325466265841774465130981100335 then some ⟨14434943,188273413,188273413,3614768134265866455221424253161,[(1663,12488988692968542870679660711749),(37591,3614768134265866455221424253161),(131071,10141282475904666512092000695347),(262111,3614768134265866455221424253161),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(7995391,42559820961946629678273931281873)]⟩ else 
  if s.den=3431283905147014373296503998965843724781534781638776579824089818483601745 then some ⟨16777183,368519241,368519241,12846261489206868623205233437215,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,3263455707808503209711649891494),(524287,1846754953676562377720595638760),(1568767,13556920039665645979016505735407),(4811647,10727259905474263647754992752280),(7995391,3127546216936872296618528933139)]⟩ else 
  if s.den=5096409346139116494158589824322632332782483774582499512167872355665319665 then some ⟨18344407,406573125,406573125,4234078986822189611223111999310,[(61,21279906488690295119593243647405),(37591,4853443065420754382988474687523),(131071,10141282475904666512092000695347),(262111,2527575539683140151435972361476),(1568767,13556920039665645979016505735407),(3405823,1673904869737459717552037446803),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=7200057883548922378458509515154639831880822845614278848379380407179107185 then some ⟨16777183,283133449,283133449,12529326820109028311815424706625,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,2892467564106602447121274834469),(1568767,13556920039665645979016505735407),(4811647,11044194574572103959144801482869),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=57567278001606102044425760850881770920061444052418794575822862693136168974984335 then some ⟨28869881,508000201,508000201,4586635566921583533755880800087,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(262111,2175018959583746228903203560700),(1568767,13556920039665645979016505735407),(4811647,1339693827880743155309793302353),(7995391,2659988498224531496395127078736),(16777183,3009506198534437894515883627535)]⟩ else 
  if s.den=93490607284179831589258294283432866823921324831837626128508902816373379719863655 then some ⟨18344407,253068357,253068357,3826994163979883788540639442713,[(131071,10141282475904666512092000695347),(262111,2934660362525445974118444918074),(1568767,13556920039665645979016505735407),(3405823,2689252587362697924840714933253),(16777183,3179230244935882615415444711382),(18344407,3091608731243951048688179679763)]⟩ else none
private def state201 : State := ⟨3405823,[61,383,37591,131071,262111,3145721,3405823],0,1217694176831559906752959122618865112777572714492580986503183728640,609125832955271909868906965447483022211354175343167029744654485065⟩
private def pick201 (s : State) : Option Offer :=
  if s.den=2554838816515141268677770286874380063053438688370760521014141711728062615 then some ⟨7995391,213332157,213332157,3190164780651783907696340476526,[(61,26870899862833684075054052217167),(383,27113823876025832013497743207530),(37591,10228406260345061910329678107137),(262111,3190164780651783907696340476526),(3145721,3380409156411872865108343529792),(3405823,3190164780651783907696340476526),(4194271,20282570392060316055143472046468)]⟩ else none
private def state202 : State := ⟨524287,[61,383,1663,37591,131071,262111,524287],1,113656869004264298461847611893289374901800973243514880,56854486665033308822827046140135404723468877461003055⟩
private def pick202 (s : State) : Option Offer :=
  if s.den=56854486665033308822827046140135404723468877461003055 then some ⟨4194271,67372481,67372481,22144049220184237421667755699852,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1663,20381477771776196243658087718968),(37591,141441147965140604052490398267773),(131071,10141282475904666512092000695347),(262111,10101524001199791453824436343135),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=193636318336963738954887278766134384521498942640865807789265 then some ⟨4811647,44752041,44752041,23420532440121065613446474981246,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(37591,23726503816891738935872061585341),(131071,15207456880947104220939313468710),(262111,15207456880947104220939313468710),(524287,40564901414425672137713545389419),(3405823,15207456880947104220939313468710)]⟩ else 
  if s.den=238463124639035921229627617641231864104908532137238744497905 then some ⟨4811647,42149265,42149265,23573518128506402274659268283293,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1663,23639721628367828865620322157392),(37591,23573518128506402274659268283293),(262111,16146538589507478408621104421715),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=812163194547495238350054021597713231101371891649246872502088300815 then some ⟨7995391,61032011,61032011,22406405026729294742977511591316,[(61,23614132692244510182956757031360),(383,27113823876025832013497743207530),(37591,24740631230283509806341024975271),(262111,11150947227380020739063459908990),(524287,40564901414425672137713545389419),(3405823,11150947227380020739063459908990),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=931709610217096563651066510213234212879716822861094041451793569455 then some ⟨4811647,116620597,116620597,12029712476615035463031316976077,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(262111,5835716428735799791238842782323),(524287,40564901414425672137713545389419),(3405823,5835716428735799791238842782323),(4811647,11543808918066096807928909213417)]⟩ else 
  if s.den=1147400378280043273276774037540580375224790823932548393247111099535 then some ⟨4811647,107936077,107936077,11794942057639716265526067851079,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1663,21810946680098361096649600302409),(262111,6305257266686438186249341032319),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(4811647,11778579337041416005434158338415)]⟩ else 
  if s.den=3609401465363476005655486902146192038532504215451920064153695575140339735 then some ⟨7995391,85048569,85048569,8002071543871325182752330787171,[(61,30601864475820113345563183238065),(383,27113823876025832013497743207530),(1663,21810946680098361096649600302409),(262111,8002071543871325182752330787171),(3145721,8002071543871325182752330787171),(4194271,20282570392060316055143472046468),(4811647,8002071543871325182752330787171)]⟩ else 
  if s.den=3907842598554871821121322382858572075289222758338423766334055666351592305 then some ⟨7995391,178745033,178745033,13043840214058642511512577009592,[(61,21279906488690295119593243647405),(383,27113823876025832013497743207530),(262111,3807460953848585694276322715293),(524287,40564901414425672137713545389419),(3405823,3807460953848585694276322715293),(4194271,20282570392060316055143472046468),(4811647,10529681180622489759447649179902)]⟩ else 
  if s.den=6493562296216292501246876773796161988528828910145363601181344281541543665 then some ⟨14434943,150851801,150851801,4511479010064168388196765478880,[(383,27113823876025832013497743207530),(37591,4511479010064168388196765478880),(262111,4511479010064168388196765478880),(524287,40564901414425672137713545389419),(3405823,4511479010064168388196765478880),(4194271,20282570392060316055143472046468),(7995391,42559820961946629678273931281873)]⟩ else 
  if s.den=28858575991553947784333829078037544509154437411686342613653880218216896054161385 then some ⟨15990781,120718053,120718053,5637638422166044435182774318466,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(262111,5637638422166044435182774318466),(3145721,5637638422166044435182774318466),(4194271,20282570392060316055143472046468),(4811647,5637638422166044435182774318466),(7995391,5637638422166044435182774318466)]⟩ else 
  if s.den=31244729541902235164747030888005981443618774039014208335533411668246523951066255 then some ⟨16777183,124033743,124033743,11786760697340566135480113094747,[(383,27113823876025832013497743207530),(262111,5486932163628061493933543671770),(524287,5486932163628061493933543671770),(3405823,5486932163628061493933543671770),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747),(7995391,5486932163628061493933543671770)]⟩ else 
  if s.den=93734201612831297926826095157771491923180299174700445297327437367428134936286095 then some ⟨14434943,156166793,156166793,4357935005054992241063368797383,[(383,27113823876025832013497743207530),(262111,4357935005054992241063368797383),(524287,40564901414425672137713545389419),(3405823,4357935005054992241063368797383),(4194271,20282570392060316055143472046468),(7995391,42559820961946629678273931281873),(14434943,4357935005054992241063368797383)]⟩ else 
  if s.den=461471168652797028704717491678330284023641103828483145425906808369738595301858846191685 then some ⟨15990781,305499589,305499589,2227710800101524610976642639161,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(262111,2227710800101524610976642639161),(3145721,3380409156411872865108343529792),(4194271,20282570392060316055143472046468),(4811647,2227710800101524610976642639161),(15990781,2227710800101524610976642639161)]⟩ else 
  if s.den=499627627508788965929968691330339175954971663146361661381889304169774818512755200195155 then some ⟨16777183,307743349,307743349,12371440060373693452275985860087,[(383,27113823876025832013497743207530),(262111,3380827263252664881329542180393),(524287,2211468537186410247737796649713),(3405823,2211468537186410247737796649713),(4194271,20282570392060316055143472046468),(4811647,11202081334307438818684240329407),(15990781,2211468537186410247737796649713)]⟩ else 
  if s.den=524198545309999967467996085914728855774196354288190512845369450172507221440921605259665 then some ⟨16777183,304311933,304311933,12765093980865306146398908606151,[(383,27113823876025832013497743207530),(262111,2808825613557103808603591009114),(3405823,2236405017485387031887274742078),(4194271,20282570392060316055143472046468),(4811647,10808427413815826124561317583344),(7995391,2900231169811172596064499491948),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=210399243610894513219426302072788979086513187618697865755781795472210173800287181220565954164541080755 then some ⟨28869881,498405237,498405237,4490249329423357361732453539225,[(262111,2271405197081972400926630821561),(3405823,1365484716690240008306231370646),(4194271,20282570392060316055143472046468),(4811647,1365484716690240008306231370646),(15990781,1773325781000471591851985377991),(16777183,3176487784721393385566300080965),(25100287,13556911938012916006748871603765)]⟩ else none
private def state203 : State := ⟨786431,[61,383,1663,37591,131071,262111,786431],0,170485303506396447692771417839934062352701459865272320,85281784218317086044179422192487752837820416623975215⟩
private def pick203 (s : State) : Option Offer :=
  if s.den=9195747611217008101712815195158301780589148717054723976618314030780280722496655 then some ⟨4811647,161469125,161469125,4214828895876390777040187805957,[(61,85119641923893259356547862563745),(262111,4214828895876390777040187805957),(786431,4214828895876390777040187805957),(1568767,13556920039665645979016505735407),(3405823,4214828895876390777040187805957),(4194271,20282570392060316055143472046468),(4811647,4214828895876390777040187805957)]⟩ else none
private def state204 : State := ⟨5996527,[383,1663,37591,1048447,1048573,4194271,5996527],0,4493577780458236025637485355726914284962127897628418927019326019482235825029120,2247816277411615703124387802694388231241788537609058473582755271250750708138205⟩
private def state205 : State := ⟨1048573,[383,1663,37591,131071,374783,1048447,1048573],0,178663487159892133041324128634397527070191065746355839270461112320,89372628440190142585744411431005321228226696403141320104714400365⟩
private def pick205 (s : State) : Option Offer :=
  if s.den=430029539516355579002269340028762460871833299068085723457888730373051155 then some ⟨23986111,328623825,328623825,2070953722974519351805211368542,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(374783,2070953722974519351805211368542),(1048447,2070953722974519351805211368542),(1048573,2070953722974519351805211368542),(4811647,2070953722974519351805211368542)]⟩ else 
  if s.den=10314736268118191233417701641826639579104950284943300720376222912377076412508205 then some ⟨23986111,1217555017,1217555017,558960149101727964812574227078,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(1048447,558960149101727964812574227078),(1048573,558960149101727964812574227078),(4811647,558960149101727964812574227078),(23986111,3546660507695463545120321428431)]⟩ else none
private def state206 : State := ⟨5996527,[1663,37591,131071,524287,1568767,2096893,5996527],0,3361025335759859382034677455723108633423419458845436591030221231287344750919680,1681281245164629678007986020513098996466785814412139962500448089126269773850685⟩
private def state207 : State := ⟨3405823,[37591,131071,374783,524287,1048447,1568767,3405823],0,910369386097907419445681034335522907974805730538048763843153934166261760,455393029771931916614534542713366814520820944993895226416514350743078705⟩
private def state208 : State := ⟨1568767,[1663,37591,131071,374783,524287,1048447,1568767],0,267297836323282535869640073690103454545744504277980530950264586240,133710128145805556135634336462395965533388242722506491504847536335⟩
private def pick208 (s : State) : Option Offer :=
  if s.den=280375831738042650021918690687642863355203072447124804491074265008107155 then some ⟨16777183,135205139,135205139,5033571496434591342913002847204,[(1663,12488988692968542870679660711749),(37591,5033571496434591342913002847204),(131071,10141282475904666512092000695347),(374783,28373284948742289888887744401387),(524287,5033571496434591342913002847204),(1568767,13556920039665645979016505735407),(2096893,5033571496434591342913002847204)]⟩ else 
  if s.den=2698451091789142160420410232508095535976725448866877993103407993196754427534895 then some ⟨16777183,242498909,242498909,2806465136888005244290600972822,[(1663,12488988692968542870679660711749),(374783,28373284948742289888887744401387),(524287,2806465136888005244290600972822),(1048447,2806465136888005244290600972822),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(4811647,2806465136888005244290600972822)]⟩ else 
  if s.den=3362951361580155250748718954302149056251197464343779435887628461360559957345695 then some ⟨5996527,213033901,213033901,3194631139209514484395369612387,[(1663,12488988692968542870679660711749),(37591,3194631139209514484395369612387),(524287,40564901414425672137713545389419),(1048447,3194631139209514484395369612387),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(5996527,3546660951284795919664942381406)]⟩ else 
  if s.den=4703916637846349601222683884786980157154235948607670668785974810631510223044365 then some ⟨16777183,1045208545,1045208545,651128176379266902115452198933,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(374783,28373284948742289888887744401387),(1568767,13556920039665645979016505735407),(2096893,651128176379266902115452198933),(16777183,651128176379266902115452198933)]⟩ else 
  if s.den=45272407783496235438388579405860867788564606596396754728968613825524704036813172300785 then some ⟨16777183,910225597,910225597,747687975469972337996938592866,[(1663,12488988692968542870679660711749),(374783,28373284948742289888887744401387),(1048447,747687975469972337996938592866),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(4811647,747687975469972337996938592866),(16777183,747687975469972337996938592866)]⟩ else none
private def state209 : State := ⟨3405823,[383,37591,131071,374783,524287,2096893,3405823],0,1216845386629753717816230243612791676395057961107602414512615266011054080,608701264354461581882842500431141067985881774547197858576961413946562195⟩
private def pick209 (s : State) : Option Offer :=
  if s.den=2553058060745251933505331697125822478362212336411850109491450526635061364184845 then some ⟨5996527,581160781,581160781,1171043807654799278216864422005,[(383,27113823876025832013497743207530),(37591,2210017032696980172907720366413),(374783,28373284948742289888887744401387),(524287,40564901414425672137713545389419),(2096893,1171043807654799278216864422005),(3405823,1171043807654799278216864422005),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2928855612527352007081833468671998626351064082854700934628260656531734145885165 then some ⟨5996527,178988117,178988117,3802290036057963149177937968159,[(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(374783,28373284948742289888887744401387),(524287,40564901414425672137713545389419),(2096893,3802290036057963149177937968159),(3405823,3802290036057963149177937968159),(4811647,3802290036057963149177937968159)]⟩ else none
private def state210 : State := ⟨1048447,[383,1663,37591,131071,374783,524287,1048447],0,170387103971576763338900381503258260332786303824389923143680,85232624185621928645639751768360735235626605303723555827505⟩
private def pick210 (s : State) : Option Offer :=
  if s.den=3606885665758528622918786074461406934695110081134301266913814796638584303352205 then some ⟨5996527,157392313,157392313,4324002366252009568769404989071,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(374783,28373284948742289888887744401387),(524287,40564901414425672137713545389419),(2096893,4324002366252009568769404989071),(4194271,20282570392060316055143472046468),(4811647,4324002366252009568769404989071)]⟩ else 
  if s.den=5858388653503402047741648593648017495668164232442508675351679581233764959774255 then some ⟨4811647,337111945,337111945,2018809312265327551436212724126,[(383,27113823876025832013497743207530),(374783,113493168184691757682156170900208),(524287,40564901414425672137713545389419),(1048447,2018809312265327551436212724126),(3405823,2018809312265327551436212724126),(4194271,20282570392060316055143472046468),(4811647,2018809312265327551436212724126)]⟩ else 
  if s.den=21628787280633992367605319502731837141886464369494028173182897101042780016827687792035 then some ⟨16777183,123842197,123842197,5495418769435081379626600252122,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(524287,5495418769435081379626600252122),(2096893,5495418769435081379626600252122),(4194271,20282570392060316055143472046468),(4811647,5495418769435081379626600252122),(5996527,5495418769435081379626600252122)]⟩ else 
  if s.den=362870122275268845971917717070801031655626177949980928068645157134364211171061197553837137405 then some ⟨16777183,311569921,311569921,2184308201695364960877430831533,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(2096893,2184308201695364960877430831533),(4194271,20282570392060316055143472046468),(4811647,2184308201695364960877430831533),(5996527,3546660951284795919664942381406),(16777183,2184308201695364960877430831533)]⟩ else none
private def state211 : State := ⟨1568767,[1663,8191,37591,131071,374783,1048573,1568767],0,267329959544822119711203579604831655691888866046555630093855621120,133726197127972867883460492602281207125626292827645841245873654765⟩
private def pick211 (s : State) : Option Offer :=
  if s.den=2698775385566095532324009529076540121194226254731702086860298927509259295265805 then some ⟨5996527,242405337,242405337,2807548473414497994022092074910,[(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(374783,28373284948742289888887744401387),(1048573,2807548473414497994022092074910),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(4811647,2807548473414497994022092074910)]⟩ else none
private def state212 : State := ⟨16777183,[1663,37591,131071,499711,786431,1048447,1568767,16777183],0,4702344296841970542991430417197222735065479344564958937659771518485631504220160,2352247401623887747073625146810303290983028420464450351792069691397623198466735⟩
private def state213 : State := ⟨33554167,[383,1663,37591,499711,524287,786431,2096893,33554167],0,52724950114888277237385251650780425121855710064048039190098154242941183852569501368320,26374530046621542140070071324014906420049661602761056934245752314346669153219524170635⟩
private def state214 : State := ⟨4811647,[383,1663,131071,499711,524287,786431,2096893,4811647],0,1802631518637267578480691914034954265905699974988037370176437561256426245980160,901727965963582468623426679106492757905170196902637099169982667461292328367085⟩
private def pick214 (s : State) : Option Offer :=
  if s.den=901727965963582468623426679106492757905170196902637099169982667461292328367085 then some ⟨54493183,875637105,875637105,777222356105931494219570805949,[(383,2545635008913382095824780388459),(1663,1628230561940129862495026520843),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,777222356105931494219570805949),(786431,777222356105931494219570805949),(2096893,777222356105931494219570805949),(4811647,777222356105931494219570805949)]⟩ else none
private def state215 : State := ⟨1048447,[383,1663,37591,131071,499711,524287,786431,1048447],0,178663827934100076194850806435160533586711731318963488050307399680,89372830110908773297876840697301691795913901317537929466884733135⟩
private def pick215 (s : State) : Option Offer :=
  if s.den=140205146574600023560190357750183883133600463228210024995976362145994545 then some ⟨50200543,577017733,577017733,1179452025336415314166348532072,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,1179452025336415314166348532072),(786431,1179452025336415314166348532072),(1048447,1179452025336415314166348532072),(1568767,1179452025336415314166348532072)]⟩ else 
  if s.den=187405261849753830366904862120287036415009288275436061533604328717649555 then some ⟨16777183,133693849,133693849,5090471543248612185043376340101,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(37591,5090471543248612185043376340101),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,5090471543248612185043376340101),(786431,5090471543248612185043376340101),(2096893,5090471543248612185043376340101)]⟩ else 
  if s.den=786028455023828847846828422950118428511417422544301485244612161414904716699405 then some ⟨54493183,1316424993,1316424993,516979499371960744083768101829,[(383,2086932785426755979159903454651),(1663,2086932785426755979159903454651),(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(524287,516979499371960744083768101829),(786431,516979499371960744083768101829),(2096893,516979499371960744083768101829),(4194271,516979499371960744083768101829)]⟩ else 
  if s.den=1276685930457406190044140888417883600425983214356717542278151877767055842593455 then some ⟨16777183,327799245,327799245,2076163213377373480304230764362,[(383,27113823876025832013497743207530),(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(524287,2076163213377373480304230764362),(786431,2076163213377373480304230764362),(1048447,2076163213377373480304230764362),(3405823,2076163213377373480304230764362),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1464607801266915543155728462308049330226606925353620901498744990059588649337935 then some ⟨4811647,873861037,873861037,778802012020450028288364131360,[(383,27113823876025832013497743207530),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(786431,778802012020450028288364131360),(1048447,778802012020450028288364131360),(3405823,778802012020450028288364131360),(4811647,778802012020450028288364131360)]⟩ else 
  if s.den=1803664496724458999222014876678337180863151389667007619641432525472469046056495 then some ⟨16777183,121271835,121271835,5611894417544493549773937327357,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(524287,5611894417544493549773937327357),(786431,5611894417544493549773937327357),(1048447,5611894417544493549773937327357),(4194271,20282570392060316055143472046468),(4811647,5611894417544493549773937327357)]⟩ else 
  if s.den=3144132373216238517016520015381823622462274776096745209148540472488161914103565 then some ⟨16777183,333908929,333908929,2038174707936237688710472354166,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(786431,2038174707936237688710472354166),(2096893,2038174707936237688710472354166),(16777183,2038174707936237688710472354166)]⟩ else 
  if s.den=7038374489439511190534349142423489283155284799107676172841586194893571434037935 then some ⟨50200543,2021498305,2021498305,336663519409617772064740472223,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,336663519409617772064740472223),(786431,336663519409617772064740472223),(1048447,336663519409617772064740472223),(50200543,336663519409617772064740472223)]⟩ else 
  if s.den=30260409332149149205944601214754895019045188821147695897118707862003774647525244953585 then some ⟨16777183,296041077,296041077,2298886157078387223022936154443,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(786431,2298886157078387223022936154443),(1048447,2298886157078387223022936154443),(4194271,20282570392060316055143472046468),(4811647,2298886157078387223022936154443),(16777183,2298886157078387223022936154443)]⟩ else 
  if s.den=537627903877641639862054663901154197111558350475715233683219366769801445052799258897433895055 then some ⟨25100287,1659671917,1659671917,410059799693457684098868327640,[(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(786431,410059799693457684098868327640),(1048447,410059799693457684098868327640),(3405823,410059799693457684098868327640),(4194271,20282570392060316055143472046468),(16777183,410059799693457684098868327640),(25100287,13556911938012916006748871603765)]⟩ else none
private def state216 : State := ⟨4811647,[383,8191,499711,786431,1048573,3405823,4194271,4811647],0,12281784289079822042621642386703141587108352364471385139176412273114750587126111272960,6143700274573834167477649557705024718690117206878058567550335562745038539623617993715⟩
private def state217 : State := ⟨6291437,[37591,131071,499711,1048447,1568767,3405823,6291437],0,8007655621071705943854436246557079426137480599037145117553408882376362969224351580160,4005658566189832515384795883136397382677186023217376190906404627019833779081460330985⟩
private def pick217 (s : State) : Option Offer :=
  if s.den=672684180289878487319251194810939971930618127638834429212815552552644247670136268313215915398958365059626979493012583641705 then some ⟨68718952447,503835652923,503835652923,1350767318457088249068283007,[(131071,1350767318457088249068283007),(499711,1350767318457088249068283007),(1048447,4952369417443509103303116746),(1568767,3309794799728277742468900450),(3405823,1350767318457088249068283007),(2147483647,1350767318457088249068283007),(6442431487,1350767318457088249068283007),(39417020287,8632879006376815589803728155)]⟩ else none
private def state218 : State := ⟨6290681,[1663,37591,499711,1048573,1568767,4194271,6290681],0,9860242313729415792741019860544160372328116645672639783579749271514579805340927262720,4932375733542625362963295032715106540481399310957030751235149421598394974442551992485⟩
private def state219 : State := ⟨127926013,[1663,37591,1048447,1568767,6291437,33554167,127926013],0,2707534499279132050327479100386463440875801001697853184146199943838630125025102012533101957910242365464903680,1354386264164580056194887848698668775565221238520279439993126775729277277216958260246453608755318569543629965⟩
private def pick219 (s : State) : Option Offer :=
  if s.den=961706755716613178397549863401162511356965571975370777974953325884868491198092513312323408796500729259272760561706534756766661024687315 then some ⟨2147483647,31511984953,31511984953,21597012528945304962133567533,[(1663,21597012528945304962133567533),(1048447,79237910696394224121581550991),(1568767,21597012528945304962133567533),(6291437,105637869074868253387700709320),(127926013,41562398914043197568012638705),(307945471,21597012528945304962133567533),(1073733343,21597012528945304962133567533),(2147483647,21597012528945304962133567533)]⟩ else 
  if s.den=2749888097077022212528190910022797527348945180670676657895711679347999464767859636938840529266865491740146443014879958450341228704715315 then some ⟨20870876167,591401493145,591401493145,1150766005379387596755252043,[(1663,4198087390263948398590982064),(1048447,7999690802328069905138846767),(1568767,3309794799728277742468900450),(33554167,1150766005379387596755252043),(307945471,17265758012753631179607456310),(402651967,3301183415795435864893609179),(16374529663,1150766005379387596755252043)]⟩ else none
private def state220 : State := ⟨6291437,[1663,37591,499711,1048447,1568767,4194271,6291437],0,9861427295451457923997903011053846187831345080393092751266939037337946019422776852480,4932968495447824215802025887299011306999460541192530455519619381681051905639775086345⟩
private def state221 : State := ⟨4811647,[1663,131071,499711,1048447,1048573,1568767,4811647],1,1798154952622340033788969531380826821226465190038466099299809480299818663280640,899488800830610147538879266504749060563097305115888248813550126074647252088045⟩
private def pick221 (s : State) : Option Offer :=
  if s.den=899488800830610147538879266504749060563097305115888248813550126074647252088045 then some ⟨6291437,321666429,321666429,11786760697340566135480113094747,[(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048447,2115746849795994492564063049501),(1048573,2115746849795994492564063049501),(1568767,13556920039665645979016505735407),(4811647,11786760697340566135480113094747)]⟩ else none
private def state222 : State := ⟨1568767,[1663,37591,131071,499711,1048447,1048573,1568767],1,373708748566466215689295960839368719662465997105038876347523651002695680,186939898298983725850811430369839903168935149464598763960354973271033235⟩
private def pick222 (s : State) : Option Offer :=
  if s.den=636684205244339650128388138216499248530532217554968156067748056130870225527405 then some ⟨14434943,245520565,245520565,2771925577158381526723633985054,[(37591,2771925577158381526723633985054),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048447,2771925577158381526723633985054),(1048573,2771925577158381526723633985054),(1568767,13556920039665645979016505735407),(3405823,2771925577158381526723633985054)]⟩ else 
  if s.den=784076594178376770808008708868738780504272798280032122314762014096469837596685 then some ⟨14434943,366781597,366781597,2081498064564885720956380216558,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(1048447,1855504036757539192804019594428),(1048573,1855504036757539192804019594428),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=9190500211702343922243225457031288312081066320069564699653047328609912245885236112915 then some ⟨50200543,768879049,768879049,885138871617084375681498397629,[(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048447,885138871617084375681498397629),(1048573,885138871617084375681498397629),(1568767,885138871617084375681498397629),(3405823,885138871617084375681498397629),(14434943,2946689587444405313098395335976)]⟩ else 
  if s.den=11318100944599000519137669656023838778468689099622761723782617732047738606927404963955 then some ⟨33554167,483750261,483750261,1406851403935215503535923084213,[(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1048447,1406851403935215503535923084213),(1048573,1406851403935215503535923084213),(1568767,13556920039665645979016505735407),(4194271,1406851403935215503535923084213),(14434943,2946689587444405313098395335976)]⟩ else none
private def state223 : State := ⟨127926013,[37591,1048573,2096893,3405823,4194271,50200573,127926013],1,73570710036362993149219446576773368392488952237886830544744626199168023789210659704811782755781929817454726432686080,36802175092563980449725524016183014413590903659882576830014157726816133118745727823006591459201603375746813419078945⟩
private def state224 : State := ⟨25100287,[37591,499711,1048573,2096893,3405823,4194271,25100287],1,179105332895547593668780753202762423764928189582033987830777151908836652005042444019339100160,89593618219199505568579491848515682465563301207878947923392323297319163727103065990304312615⟩
private def pick224 (s : State) : Option Offer :=
  if s.den=88590763339932149352810036484802273919011605785432896486912296233704113358483642288559164608752521940158820044578315 then some ⟨1204813751,37475166745,2147483646,382339898878435082729526826440,[(1048573,316913557049165736464488099147),(2096893,42708748452294937516803395823),(3405823,138034764481983980604237739493),(4194271,123370739281443744090446602322),(50200573,47643199547473731452869524470),(63963007,332499188997475576450043014592),(307945471,72691731658815430263535958075)]⟩ else none
private def state225 : State := ⟨25100287,[131071,499711,1048573,2096893,3405823,4811647,25100287],1,205468748048814141758379421646132013084432576987380568899199484780159717573576169042151997440,102781356837351864810485256249401847898807745509764895052977478617041164528954921168195802055⟩
private def pick225 (s : State) : Option Offer :=
  if s.den=9527893345783200810600338846467506939632360999487391794405926118205496684733506334893829867234492668495782518825005 then some ⟨178418569,12846137045,2147483646,52978162342333700903371392833,[(131071,52978162342333700903371392833),(1048573,316913557049165736464488099147),(2096893,52978162342333700903371392833),(3405823,52978162342333700903371392833),(28869881,368336259432099324915248538290),(50200573,52978162342333700903371392833),(63963007,332499188997475576450043014592)]⟩ else none
private def state226 : State := ⟨3405823,[383,37591,131071,499711,1048573,2096893,3405823],1,1701269912586543166540581081954719225712362008680590792260201386589700027842560,851024182168173541371450437387585128160480997665994912999424659407310875239495⟩
private def pick226 (s : State) : Option Offer :=
  if s.den=851024182168173541371450437387585128160480997665994912999424659407310875239495 then some ⟨12581357,247321013,247321013,23573518128506402274659268283293,[(383,27113823876025832013497743207530),(37591,23573518128506402274659268283293),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,2751746507854862000451005814308),(2096893,2751746507854862000451005814308),(3405823,2751746507854862000451005814308)]⟩ else 
  if s.den=5354165027587587240605374025446436415958592086512754037456361280907553710984142704315 then some ⟨6291437,1312909465,1312909465,518363795817312450349917474975,[(383,27113823876025832013497743207530),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(2096893,518363795817312450349917474975),(3405823,518363795817312450349917474975),(6291437,1690205913068550438734848285489)]⟩ else 
  if s.den=10707039051490825361948487560579355865277764723352048760629702434606786531370547094715 then some ⟨12581357,147550905,147550905,4612406368106498072151771721519,[(383,27113823876025832013497743207530),(37591,4612406368106498072151771721519),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,4612406368106498072151771721519),(3405823,4612406368106498072151771721519),(12581357,4612406368106498072151771721519)]⟩ else none
private def state227 : State := ⟨4811647,[383,1663,499711,1048573,2096893,4194271,4811647],1,10080949978660859145586588271804708783621253068632512024166295552260241771719179632640,5042780594733228580708743745500592553665184091770388271307957253492764423932505090905⟩
private def pick227 (s : State) : Option Offer :=
  if s.den=5042780594733228580708743745500592553665184091770388271307957253492764423932505090905 then some ⟨28869881,468297477,468297477,2081498064564885720956380216558,[(383,1772820952005280852367313808046),(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1048573,1453274397721935467371200923348),(2096893,1453274397721935467371200923348),(4194271,20282570392060316055143472046468),(4811647,1453274397721935467371200923348)]⟩ else 
  if s.den=126575240205834725812392131421519831767059022611271083711263592446400139464095546410676589735 then some ⟨33554167,1832181205,1832181205,2140977451889921053938240998990,[(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1048573,371450559575998339600230324852),(2096893,371450559575998339600230324852),(4194271,371450559575998339600230324852),(4811647,371450559575998339600230324852),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=4247126747931692764308216247203623828923803543555366025118718361966448828401552468220092874958675745 then some ⟨50200573,790600893,790600893,2451212994325486504192328784441,[(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1048573,860819586554498018922360633944),(2096893,860819586554498018922360633944),(4811647,860819586554498018922360633944),(25100287,860819586554498018922360633944),(33554167,1600249446075699585394257769709)]⟩ else 
  if s.den=3417838834940814557280056773977252277754568981225898846876472118031177864111213055878412251177513233953302144896755 then some ⟨164686415,35572265977,2147483646,19131891521386645200467185714,[(1663,19131891521386645200467185714),(1048573,316913557049165736464488099147),(4811647,19131891521386645200467185714),(12581357,19131891521386645200467185714),(25100287,19131891521386645200467185714),(33554167,633830307042730286126058675436),(63963007,332499188997475576450043014592)]⟩ else none
private def state228 : State := ⟨1048573,[383,1663,37591,131071,499711,1048447,1048573],1,238217982879856177388432171512530036093588087661807785693948149760,119163584075253830460999900157155207350062277868286854555427908205⟩
private def pick228 (s : State) : Option Offer :=
  if s.den=1048036274218210226292316070879803226143809820581266304720183598982378471224615 then some ⟨12581357,633813061,633813061,23509258644440355048683598208366,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(37591,23637777612572449500634938358221),(499711,10639974203868356764326386018562),(1048573,1073762558266177678100497860936),(2096893,1073762558266177678100497860936),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1202302043605009924420416264352158588146827921173998597445886842670100340186055 then some ⟨6291437,195478609,195478609,31199172488635704423217218540673,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,3481530471919190538780379877082),(2096893,22893942263214328826517485323008),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=7564207562312172823865810440946951571334714615907178213919157979787848073959133311035 then some ⟨6291437,143824071,143824071,4731925115941662692378866225137,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(2096893,4731925115941662692378866225137),(4811647,4731925115941662692378866225137),(6291437,4731925115941662692378866225137)]⟩ else 
  if s.den=8190603017653313146848788063831614027469030741666694053225835031621779179295784899955 then some ⟨6291437,112958379,112958379,11786760697340566135480113094747,[(383,27113823876025832013497743207530),(499711,10639974203868356764326386018562),(1048447,6024915901474444201494332836200),(1048573,6024915901474444201494332836200),(3405823,6024915901474444201494332836200),(4194271,20282570392060316055143472046468),(4811647,11786760697340566135480113094747)]⟩ else 
  if s.den=13185718514889198758034414844576108477867004692838858891755414964342140255591108502555 then some ⟨12581357,120329745,120329745,5655831264679210671698416836698,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(37591,5655831264679210671698416836698),(499711,10639974203868356764326386018562),(1048573,5655831264679210671698416836698),(4194271,20282570392060316055143472046468),(12581357,5655831264679210671698416836698)]⟩ else 
  if s.den=51524470781694361599931880946172321561932909775018580613440749142557525469391587450233819355 then some ⟨6290681,1106855137,1106855137,614863418971399621309928667625,[(383,27113823876025832013497743207530),(499711,10639974203868356764326386018562),(1048573,614863418971399621309928667625),(3405823,614863418971399621309928667625),(4194271,20282570392060316055143472046468),(4811647,614863418971399621309928667625),(6290681,614863418971399621309928667625)]⟩ else 
  if s.den=51530662877575707504670898629948578262137676362259280634144987873841431534451135063618185335 then some ⟨6291437,1106746813,1106746813,614923599370578830776130922425,[(383,27113823876025832013497743207530),(499711,10639974203868356764326386018562),(1048447,614923599370578830776130922425),(3405823,614923599370578830776130922425),(4194271,20282570392060316055143472046468),(4811647,614923599370578830776130922425),(6291437,1690205913068550438734848285489)]⟩ else 
  if s.den=165502612622014085792440491610089531882336862209631652756559465453347337040637206391771443685 then some ⟨33554167,200139833,200139833,3400446196244587287762697467943,[(1663,12488988692968542870679660711749),(37591,3400446196244587287762697467943),(499711,10639974203868356764326386018562),(2096893,3400446196244587287762697467943),(4194271,3400446196244587287762697467943),(6291437,3400446196244587287762697467943),(25100287,13556911938012916006748871603765)]⟩ else 
  if s.den=5553302302855368511031875593047043037731755424837969485079606649252347256066826609682966447237585395 then some ⟨33554167,479770713,479770713,1418520796291033560705797427163,[(1663,12488988692968542870679660711749),(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(2096893,1418520796291033560705797427163),(6291437,1690205913068550438734848285489),(25100287,13556911938012916006748871603765),(33554167,1418520796291033560705797427163)]⟩ else none
private def state229 : State := ⟨3405823,[37591,131071,499711,1568767,2096893,3145721,3405823],0,8006693394685698450862602908327822910846992170901499167977354826512651599835551498240,4005178505991839580924876321013640091344573232597453844666757547832923236943808243205⟩
private def pick229 (s : State) : Option Offer :=
  if s.den=563669876745796984059641078795536321363933923789096546073768752862845280597027359980345012192788685 then some ⟨50200543,4030999477,2147483646,168832751709602101475725201357,[(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(1568767,168832751709602101475725201357),(2096893,168832751709602101475725201357),(3145721,3380409156411872865108343529792),(3405823,168832751709602101475725201357),(33554167,633830307042730286126058675436)]⟩ else none
private def state230 : State := ⟨4194271,[37591,499711,524287,1568767,2096893,3405823,4194271],1,10675530106574952844814764694883385898666199857022131236730618911304581984976885514240,5340207875239062520460448314333725476469112968651624010687624823341530535587721715955⟩
private def pick230 (s : State) : Option Offer :=
  if s.den=25695195202270409459385954750318927187676178008273680716153077918356805376969054431409727885 then some ⟨28869881,413542833,413542833,1645693455511721870239132435560,[(499711,10639974203868356764326386018562),(524287,1645693455511721870239132435560),(1568767,13556920039665645979016505735407),(2096893,1645693455511721870239132435560),(3405823,1645693455511721870239132435560),(4194271,20282570392060316055143472046468),(4811647,1645693455511721870239132435560)]⟩ else 
  if s.den=67187061732594105915232704622680817359453009731935890308232823384521728594630331725082450935 then some ⟨12581357,223743789,223743789,3041714529299747073322107792068,[(37591,3041714529299747073322107792068),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(3405823,3041714529299747073322107792068),(4194271,20282570392060316055143472046468),(12581357,3041714529299747073322107792068)]⟩ else 
  if s.den=431092992129212674985049230475819949791318583185383055458471244249531183104793811532721952706847955 then some ⟨33554167,298851841,298851841,3380408316876509177339177084637,[(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(2096893,2277264652493396977021631313503),(3405823,2277264652493396977021631313503),(4194271,2277264652493396977021631313503),(4811647,2277264652493396977021631313503),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=14464966250433287674965064382607152057229518890405735001823805694246558989605830052735478365691678325678485 then some ⟨33554167,2306737825,2147483646,4060759028322159049848891361555,[(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(2096893,295033413188981251879696911314),(3405823,295033413188981251879696911314),(4811647,295033413188981251879696911314),(16777183,2700057605430859304829462807719),(33554167,1724693495432829282136012818043)]⟩ else none
private def state231 : State := ⟨2096893,[1663,37591,131071,499711,524287,1568767,2096893],1,747326972265697613026444070240447724288325835404628943288565479065518080,373834691684652267272269582244159161141492230265580837916979190735615635⟩
private def pick231 (s : State) : Option Offer :=
  if s.den=23732858444752200779367878178968198274468137175761832360665183253037896616249426607028210395 then some ⟨33554167,212799927,212799927,3198143643356968477375225861161,[(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(2096893,3198143643356968477375225861161),(3145721,3380409156411872865108343529792),(4194271,3198143643356968477375225861161),(4811647,3198143643356968477375225861161)]⟩ else 
  if s.den=796336295642575618568439938852754812590615710974420875255763789958036840390368174026467945304965965 then some ⟨33554167,516608837,516608837,1317369516545604362022845565191,[(1663,12488988692968542870679660711749),(499711,10639974203868356764326386018562),(1568767,13556920039665645979016505735407),(2096893,1317369516545604362022845565191),(3145721,3380409156411872865108343529792),(4811647,1317369516545604362022845565191),(33554167,1317369516545604362022845565191)]⟩ else none
private def state232 : State := ⟨1048447,[383,1663,37591,131071,499711,524287,1048447],1,227182805295435684451867175337677680443715071765853230858240,113643574720361701532463548229026693754333058230840251041585⟩
private def pick232 (s : State) : Option Offer :=
  if s.den=238298416326103409411512087036608470946604709472841306527342295405 then some ⟨3405823,25465441,25465441,27046557375925016624867351931841,[(383,27113823876025832013497743207530),(1663,26725032322898980109032834533027),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,26725032322898980109032834533027),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841)]⟩ else none
private def state233 : State := ⟨524287,[383,1663,8191,37591,131071,499711,524287],1,216684857327626820263729985023270281829633011618938880,108392293287463936214671364626945085211110393020191055⟩
private def pick233 (s : State) : Option Offer :=
  if s.den=108392293287463936214671364626945085211110393020191055 then some ⟨1568767,13326937,13326937,108173126317961695085187050160780,[(383,51066853084236604924803742590180),(1663,199823929096082216547649646653154),(8191,51066853084236604924803742590180),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,51066853084236604924803742590180),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=113657232149315921988426596820969688835069658140360795114515 then some ⟨1568767,117200893,117200893,62969945568206367550244623589490,[(383,27113823876025832013497743207530),(1663,199823929096082216547649646653154),(8191,5806822084895521460973417795235),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,10639974203868356764326386018562),(1048573,45203249524595486736558773101432)]⟩ else 
  if s.den=170042252763694936823681352671718760491378017927106060779185 then some ⟨1568767,101522893,101522893,99677434675002060153659911607717,[(1663,199823929096082216547649646653154),(8191,6703559303041895456296238670657),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,10639974203868356764326386018562),(524287,116668817960921330016714188713843),(1568767,13556920039665645979016505735407)]⟩ else 
  if s.den=140221996113459307437170867003466617663123494586368095421233426186075155 then some ⟨50200543,576541133,576541133,1180427024001905735538819248242,[(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(786431,1180427024001905735538819248242),(1048573,1180427024001905735538819248242),(1568767,1180427024001905735538819248242)]⟩ else 
  if s.den=1276839359698214388436568509224601205925978611248509827830332433519133581416845 then some ⟨4811647,327645377,327645377,2077138215937278208343984096146,[(383,27113823876025832013497743207530),(8191,2077138215937278208343984096146),(37591,2210017032696980172907720366413),(499711,10639974203868356764326386018562),(786431,2077138215937278208343984096146),(1048573,2077138215937278208343984096146),(3405823,2077138215937278208343984096146),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1803881257062928451501340368452801193335683388971787015223731697961120862600205 then some ⟨4811647,121229711,121229711,5613844396955437161165460625932,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(8191,5613844396955437161165460625932),(499711,10639974203868356764326386018562),(786431,5613844396955437161165460625932),(1048573,5613844396955437161165460625932),(4194271,20282570392060316055143472046468),(4811647,5613844396955437161165460625932)]⟩ else 
  if s.den=7039220345439546841749915907354807089062190504293238788021731724291391819809165 then some ⟨50200543,2019548725,2019548725,336988518978108303342247518621,[(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(37591,2210017032696980172907720366413),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(786431,336988518978108303342247518621),(1048573,336988518978108303342247518621),(50200543,336988518978108303342247518621)]⟩ else 
  if s.den=9191572020872528765676218883847131780872995108859823116597735465018502168842535835985 then some ⟨4811647,226904737,226904737,2999341233858317056319318775895,[(8191,2999341233858317056319318775895),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(786431,2999341233858317056319318775895),(1568767,13556920039665645979016505735407),(3405823,2999341233858317056319318775895),(4194271,20282570392060316055143472046468),(4811647,2999341233858317056319318775895)]⟩ else none
private def state234 : State := ⟨1495231,[1663,37591,131071,786431,1048447,1048573,1495231],0,560563122849699323533943941259053079493698995657558314521285476504043520,280410043241476152501192973726450138703820762641236145874889539166639955⟩
private def state235 : State := ⟨3405823,[61,37591,131071,786431,1048573,1568767,2096893,3405823],0,4200232600490858203731201525680169395854159827358163497955333679482046740897338490880,2101077446133535567131024866649323588599575272019372080429128539450345204837625793465⟩
private def pick235 (s : State) : Option Offer :=
  if s.den=2364202744789467581705551704258178978189970777193145357608774221748255941225211137716446588227857513647455 then some ⟨50200543,3584825985,2147483646,189845960916810562264084128163,[(37591,2210017032696980172907720366413),(786431,189845960916810562264084128163),(1048573,316913557049165736464488099147),(1568767,189845960916810562264084128163),(2096893,189845960916810562264084128163),(3405823,189845960916810562264084128163),(7995391,2659988498224531496395127078736),(33554167,633830307042730286126058675436)]⟩ else none
private def state236 : State := ⟨1568767,[61,1663,37591,131071,786431,1048447,1048573,1568767],0,588131801022635355838892003943924542419618618394815280809217549118996480,294200710328906248820977492985312640484297601070606551667075413558060435⟩
private def pick236 (s : State) : Option Offer :=
  if s.den=2587476859799217503870932458458976023498323070737370601805660889684795373288486681305 then some ⟨4811647,509764621,509764621,1335056819962947030266247556760,[(61,85119641923893259356547862563745),(1663,19069457537831436975949097305065),(37591,10336421349954602624389480682211),(786431,1335056819962947030266247556760),(1048573,1335056819962947030266247556760),(1568767,13556920039665645979016505735407),(2096893,1335056819962947030266247556760),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=12450025270022325504848060550946756606537635708344257044066402802869176603497427074641159335 then some ⟨12984703,304209601,304209601,2237157313920138000268930417037,[(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(786431,2237157313920138000268930417037),(1048573,2237157313920138000268930417037),(1568767,13556920039665645979016505735407),(2096893,2237157313920138000268930417037),(4194271,20282570392060316055143472046468),(4811647,2237157313920138000268930417037)]⟩ else 
  if s.den=20221624286610354804893781480412751354479141311025485114687954127023318627728461858395052685 then some ⟨4811647,179268613,179268613,3796340711588352206009142352564,[(61,85119641923893259356547862563745),(786431,3796340711588352206009142352564),(1048447,3796340711588352206009142352564),(1048573,3796340711588352206009142352564),(1568767,13556920039665645979016505735407),(3405823,3796340711588352206009142352564),(4194271,20282570392060316055143472046468),(4811647,3796340711588352206009142352564)]⟩ else none
private def state237 : State := ⟨1048447,[61,383,1663,37591,131071,524287,786431,1048447],0,357533595219046323071790964465853398731092571959375576432640,178849034964026754059600130269899385436610163309468731860785⟩
private def pick237 (s : State) : Option Offer :=
  if s.den=178849034964026754059600130269899385436610163309468731860785 then some ⟨2096893,14402801,14402801,47252248631490286294086074983855,[(61,85119641923893259356547862563745),(383,47252248631490286294086074983855),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,47252248631490286294086074983855),(786431,47252248631490286294086074983855),(1048447,47252248631490286294086074983855)]⟩ else 
  if s.den=187536269139334425584537087397499208285422628771899556573458909805 then some ⟨3405823,21935077,21935077,31026320711884299605000211071224,[(61,85119641923893259356547862563745),(383,31026320711884299605000211071224),(1663,31026320711884299605000211071224),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(786431,31026320711884299605000211071224),(1048447,31026320711884299605000211071224),(1048573,31026320711884299605000211071224)]⟩ else 
  if s.den=280572464033411358885816717563119249193234616064505334075048102095 then some ⟨2096893,37386741,37386741,18203371453047403273977510231864,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,18203371453047403273977510231864),(1048447,18203371453047403273977510231864),(1568767,18203371453047403273977510231864)]⟩ else 
  if s.den=375027289472822952400297095962040132026329795172481817557757041005 then some ⟨2096893,34777425,34777425,19569152513214446639644804492097,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,19569152513214446639644804492097),(2096893,19569152513214446639644804492097)]⟩ else 
  if s.den=393243490004386381667236726804204307359244712313394776881989973757735865 then some ⟨3405823,178217617,178217617,3818728727821991508991780621012,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(1663,19015449993026666618919196017528),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(786431,3818728727821991508991780621012),(1048573,3818728727821991508991780621012),(2096893,3818728727821991508991780621012)]⟩ else 
  if s.den=588330435824412044568156874341081811798549313783348783484629839946290835 then some ⟨3405823,48108693,48108693,14146398320192920787242114743453,[(61,85119641923893259356547862563745),(1663,22221401165136667535293734334899),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,14146398320192920787242114743453),(1568767,14146398320192920787242114743453),(2096893,14146398320192920787242114743453)]⟩ else 
  if s.den=2003749329930806502867253750238966279505170619517546303813972455375396090532205 then some ⟨3405823,175273717,175273717,3882868153254700058233769384052,[(61,85119641923893259356547862563745),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,3882868153254700058233769384052),(1568767,13556920039665645979016505735407),(2096893,3882868153254700058233769384052),(3405823,3882868153254700058233769384052)]⟩ else 
  if s.den=27029241700790013251106210246522992532318585271809110313127040658859032391204951131452648615 then some ⟨4811647,65919061,65919061,10324248002286879161199659911168,[(61,85119641923893259356547862563745),(383,27113823876025832013497743207530),(786431,10324248002286879161199659911168),(1048573,10324248002286879161199659911168),(2096893,10324248002286879161199659911168),(3405823,10324248002286879161199659911168),(4194271,20282570392060316055143472046468),(4811647,10324248002286879161199659911168)]⟩ else none
private def state238 : State := ⟨131071,[61,383,1663,8191,37591,131071],1,827063521338332155351946836609478405652480,413723705779688291242887819631779033313615⟩
private def pick238 (s : State) : Option Offer :=
  if s.den=413723705779688291242887819631779033313615 then some ⟨786431,5209899,5209899,130629160726892580245173508135866,[(61,130629160726892580245173508135866),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=108441534245619877705964569291505234200864941265 then some ⟨1568767,11632513,11632513,92274587736213566710516830563726,[(61,118888837588601990703738710610749),(383,92274587736213566710516830563726),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(262111,58505392071504835363325982516722)]⟩ else 
  if s.den=206742286738873815705274715236015932516179865265 then some ⟨786431,44002765,44002765,23573518128506402274659268283293,[(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,15466408391424423599897624952967)]⟩ else 
  if s.den=216909960532115435150859926291286534038895267505 then some ⟨1048573,7995865,7995865,116516679480510468538545383805852,[(61,93463195086442032809906196208817),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,85114585331527849322962458078462),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=325365147660026042570435510880839616947859558065 then some ⟨786431,12769657,12769657,53295459215692083736215406166629,[(61,85119641923893259356547862563745),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(786431,53295459215692083736215406166629)]⟩ else 
  if s.den=81294165738107819132144735755227241086699285041326415 then some ⟨1568767,30843185,30843185,22065319578437730309848000939707,[(383,27113823876025832013497743207530),(1663,199823929096082216547649646653154),(8191,22065319578437730309848000939707),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(374783,113493168184691757682156170900208),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=162568639286539488191848647340789939929135388258193615 then some ⟨1568767,19465041,19465041,34963436955610672843008612972536,[(383,34963436955610672843008612972536),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(374783,113493168184691757682156170900208),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=170119500353898358689152919473726791741588291313470255 then some ⟨1568767,14650027,14650027,46454845021232856903727837147573,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(262111,46454845021232856903727837147573),(1568767,46454845021232856903727837147573)]⟩ else 
  if s.den=170584717171232073781125922693182760250742444119224655 then some ⟨1048573,21441825,21441825,31740056354432373500238399243700,[(61,85119641923893259356547862563745),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,31740056354432373500238399243700),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,31740056354432373500238399243700)]⟩ else 
  if s.den=227418597390014831637613637140320492753477626529814735 then some ⟨1568767,9879473,9879473,121925959707203684165449324590826,[(61,98872475313135248436810136993791),(383,82639578040690191522512910153585),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=227445928045041878182442645491033194856766527333520365 then some ⟨1048573,19758385,19758385,97349071984412880104393288131737,[(61,128382116361905212317539452350021),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(8191,34444350276699078741848041470168),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=170465470459707704554713049717619723159097786741875975309105 then some ⟨1568767,80493889,80493889,8454862130488898690517353620019,[(383,27113823876025832013497743207530),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(499711,10639974203868356764326386018562),(786431,8454862130488898690517353620019),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=178870528638390329300896552136158726464401756857427754167315 then some ⟨1568767,14402207,14402207,47254197488056998967363072539059,[(61,85119641923893259356547862563745),(383,47254197488056998967363072539059),(1663,199823929096082216547649646653154),(8191,47254197488056998967363072539059),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(786431,47254197488056998967363072539059),(1048573,47254197488056998967363072539059)]⟩ else 
  if s.den=238465000921040022054747444337137280047992295283247426123155 then some ⟨2096893,12923543,12923543,91756489248497246423220697287494,[(61,122070158856705935753240951417998),(383,89611364955825941948310723032709),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048447,53380222792296908434743544266236),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=255032316547626693272261826942869011692809935631641622822705 then some ⟨2096893,12073173,12073173,56369997666883173704770834880238,[(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(374783,113493168184691757682156170900208),(1048447,56369997666883173704770834880238),(1568767,56369997666883173704770834880238)]⟩ else 
  if s.den=255032445740902602539547597802809627945083140375944429567905 then some ⟨1121423,20271905,20271905,33571819414202904311496586771867,[(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218),(1121423,33571819414202904311496586771867)]⟩ else 
  if s.den=340043336794069266724340676274958550700275104993801416028785 then some ⟨1495231,63905149,63905149,118168202124039491232042324361044,[(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,98178050511883898938331775960516),(1048447,324558791698321576374343177838218),(1495231,56894624278048465673839072569864)]⟩ else 
  if s.den=356766790771741397383644232695709158455394835738297872381745 then some ⟨2096893,11725533,11725533,108173126317961695085187050160780,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780),(1048447,58041262076689983041858243447316),(1568767,58041262076689983041858243447316)]⟩ else 
  if s.den=280606182600461681726379581404985316839380150899956365621796250605 then some ⟨1568767,37384737,37384737,18204347240476158142472667785882,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(8191,18204347240476158142472667785882),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(786431,18204347240476158142472667785882),(1048573,18204347240476158142472667785882),(1568767,18204347240476158142472667785882)]⟩ else 
  if s.den=356560261792167593216942075943662112383439567668665332209551173805 then some ⟨2096893,14837189,14837189,58201973444195073045994128647247,[(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048447,49984221663786405415277024052229),(1048573,54086597546400927143401698345461),(1495231,56894624278048465673839072569864)]⟩ else 
  if s.den=374096024099897192278759984010437839409048729094614214936943499885 then some ⟨2096893,32550953,32550953,71349019895539793701205648247785,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048447,36837175212441684760065504451692),(1048573,52753675791333065785935793767486),(1568767,20907674618370679559727459127343)]⟩ else 
  if s.den=500035591176322374966445532798432802571674708033374545105660857415 then some ⟨2242847,15277485,15277485,54086597546400927143401698345461,[(61,85119641923893259356547862563745),(383,44546908986778709121740208867071),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048573,54086597546400927143401698345461),(2096893,44546908986778709121740208867071)]⟩ else 
  if s.den=534775479342502579735752919083713430535571304356439897405570355565 then some ⟨2096893,29444105,29444105,23113785725253898086790181425571,[(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(374783,113493168184691757682156170900208),(1568767,23113785725253898086790181425571),(2096893,23113785725253898086790181425571)]⟩ else 
  if s.den=748101786201729133983981906030003664401008243295786640512174418285 then some ⟨2096893,27262213,27262213,101413954298711367328763953431991,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,114932298337212022841610146889569),(1568767,24963664315948119359449990903657),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=784439334262905723208985859151599032391958416697392885001772266304357305 then some ⟨3405823,20193959,20193959,54086597546400927143401698345461,[(61,85119641923893259356547862563745),(1663,33701402178833626775549520273045),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048573,54086597546400927143401698345461),(1568767,33701402178833626775549520273045),(2096893,33701402178833626775549520273045)]⟩ else 
  if s.den=2546427312841823158662457318220884268636320118270606890300679258431879320837895 then some ⟨3405823,43482809,43482809,61764742038423210921387328753029,[(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048573,46408453054378643365416067937893),(1495231,56894624278048465673839072569864),(2096893,23085474130383032222946292876311),(3405823,15651351637422433470817150172234)]⟩ else 
  if s.den=2671661526737292358936797845773276471298276990631564727775391025341505109587015 then some ⟨3405823,142249501,142249501,69225334882787687078248019615431,[(61,85119641923893259356547862563745),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(1048573,38947860210014167208555377075490),(1568767,13556920039665645979016505735407),(2096893,19031336942281137718747128451789),(3405823,4784303136795375661294932871952)]⟩ else none
private def state239 : State := ⟨262111,[61,383,1663,37591,262111],1,1653925122871650069455028451823300200366080,827349560510104277116712081936547628391215⟩
private def pick239 (s : State) : Option Offer :=
  if s.den=433768619031161041136689627302266746446344938705 then some ⟨524287,4083109,4083109,865385010543693560681496401286239,[(61,166678071499408153670830050058311),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(37591,166678071499408153670830050058311),(262111,166678071499408153670830050058311),(524287,649039583206376793321535588270083)]⟩ else none
private def state240 : State := ⟨37591,[61,383,1663,8191,37591],1,6309993906695039027038168614269091840,3156485460396947389147010548723814065⟩
private def pick240 (s : State) : Option Offer :=
  if s.den=1654904292575134355813718719558762304696655 then some ⟨524287,2849919,2849919,865385010543693560681496401286239,[(61,238801430441313218700864556102660),(383,433821700522497891289554474576538),(1663,238801430441313218700864556102660),(8191,649117583396643152748686355676436),(37591,238801430441313218700864556102660),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=162258401174114198184467679296577967688592932785 then some ⟨1048573,14797267,14797267,108173126317961695085187050160780,[(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(8191,45992596730320330566904632785469),(37591,141441147965140604052490398267773),(98047,45992596730320330566904632785469),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=826973878947012964078029195069428670042270166705 then some ⟨524287,3386385,3386385,865385010543693560681496401286239,[(383,433821700522497891289554474576538),(1663,200970868298163654435850978215276),(8191,649117583396643152748686355676436),(37591,200970868298163654435850978215276),(499711,200970868298163654435850978215276),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=170139778494344447132881827883050649313130957309165805 then some ⟨3405823,24337363,24337363,58180775470095759267451613304813,[(61,85119641923893259356547862563745),(1663,27963782840477701997819123413804),(8191,27963782840477701997819123413804),(37591,141441147965140604052490398267773),(98047,36152138687867366245918953332509),(1048573,49992419622706095019351783386108)]⟩ else 
  if s.den=579465970810943687967452985686135211595595616415575009482515 then some ⟨3405823,182187337,182187337,74442794635692010071928470298735,[(61,85119641923893259356547862563745),(8191,3735521606761708838890099232658),(37591,141441147965140604052490398267773),(98047,27856361590390857795894263525811),(1048573,33730400457109844214874926392186),(3405823,3735521606761708838890099232658)]⟩ else none
private def state241 : State := ⟨72223,[383,1663,8191,48767,72223],0,591221189081698376677368246482556829040640,295747769758573378698149548074726112425815⟩
private def pick241 (s : State) : Option Offer :=
  if s.den=162568743439457638408363425232057537818451656603640535 then some ⟨1048573,48872209,48872209,13925393342500170739709130292506,[(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(72223,13925393342500170739709130292506),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else none
private def state242 : State := ⟨499711,[37,1663,8191,48767,98047,131071,499711],0,52569869313649327804692937667174314573954461644881920,26296974568281082368102162723030281589256179391425335⟩
private def pick242 (s : State) : Option Offer :=
  if s.den=83807055090814455643549563796493140665440964388101463843032214641438203751026405 then some ⟨54493183,402491289,402491289,1690880653672673464808201637536,[(1663,3122628296164959221420928847827),(8191,3122628296164959221420928847827),(499711,10639974203868356764326386018562),(3121087,1690880653672673464808201637536),(7255477,2931254294619367876181180813586),(33554167,1690880653672673464808201637536)]⟩ else none
private def state243 : State := ⟨3405823,[37,61,8191,98047,131071,524287,3121087,3405823],0,586293732759374551726108294364387764392117370501006240393419816960,293280990816931947617894453986600065220116435410941706642671464695⟩
private def state244 : State := ⟨7255477,[61,1663,8191,524287,3121087,4194271,7255477],0,5238605216053264219079340352978374215913354674104837913338814973754736640,2620500809511616785578373251421656685979122163453551599988886830204657155⟩
private def state245 : State := ⟨4194271,[37,61,8191,48767,98047,524287,3405823,4194271],0,787890436632394671286861404747418014914175732246574414405293834240,394125493661254549093714398034028222267063680591885417760499558935⟩
private def state246 : State := ⟨524287,[37,61,1663,8191,48767,98047,131071,524287],0,55155272722517327532792590339330428405460418774958080,27590270987591595605310226486047690052022778214992695⟩
private def pick246 (s : State) : Option Offer :=
  if s.den=86111636105849290352990878852659126801397616790696905459465 then some ⟨7255477,138083701,138083701,4928639143600857909556966573945,[(37,4928639143600857909556966573945),(61,85119641923893259356547862563745),(1663,21810946680098361096649600302409),(8191,4928639143600857909556966573945),(98047,4928639143600857909556966573945),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(3121087,4928639143600857909556966573945)]⟩ else 
  if s.den=115721073485396789291080128953861731002187630006575625850345 then some ⟨7255477,120966629,120966629,5626053560952557642378785432333,[(37,5626053560952557642378785432333),(61,85119641923893259356547862563745),(1663,21810946680098361096649600302409),(8191,5626053560952557642378785432333),(48767,5626053560952557642378785432333),(98047,5626053560952557642378785432333),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=361175538081316608898129406436221448428424783574333100358375725015 then some ⟨12984703,234646465,234646465,2900383493277330757685819877421,[(37,2900383493277330757685819877421),(61,21279906488690295119593243647405),(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(98047,2900383493277330757685819877421),(524287,40564901414425672137713545389419),(3121087,2900383493277330757685819877421),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=6713022926903958538439413989118999589619674021767754433178807851955694915 then some ⟨7995391,180704473,180704473,3766175361037559523646928290832,[(1663,12488988692968542870679660711749),(8191,3766175361037559523646928290832),(48767,3766175361037559523646928290832),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(7255477,3766175361037559523646928290832),(7995391,42559820961946629678273931281873)]⟩ else none
private def state247 : State := ⟨2096893,[37,61,1663,48767,98047,131071,2096893],0,231281284854922399793773016681654419712113404085111011409920,115693678050546204398288391306803898362387401510541817353435⟩
private def state248 : State := ⟨262111,[37,61,1663,48767,98047,262111],0,210374984364090221850715627646751487194153615360,105236285691725430067011505322844648055200337385⟩
private def state249 : State := ⟨262111,[37,61,383,1663,48767,131071,262111],0,281232355076799461064142040091740891497145303040,140681766927087456467951747775766426971178755305⟩
private def pick249 (s : State) : Option Offer :=
  if s.den=73757621536901901289213017986113252697438396082592535 then some ⟨524287,5491715,5491715,123925719714493000260710764281020,[(37,220249505048781154168220041943531),(61,123925719714493000260710764281020),(383,530145485856786045197063752239049),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(262111,123925719714493000260710764281020),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=36857494815826785995133926430858639618689638344828398257385 then some ⟨906943,45432529,45432529,14979679732155718800658207137524,[(37,17543753745367315198626134187014),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(262111,17543753745367315198626134187014),(499711,14979679732155718800658207137524),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=38665294119696251595732537501698275442303853432812741290235 then some ⟨1048573,7440309,7440309,91469955594838457237024593315081,[(37,91469955594838457237024593315081),(61,91469955594838457237024593315081),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(524221,91469955594838457237024593315081),(524287,91469955594838457237024593315081)]⟩ else 
  if s.den=19321472789847533581155102047511146919549100902764287762884622085 then some ⟨1048573,71111605,71111605,9570375100405579749279308417572,[(37,9570375100405579749279308417572),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(499711,10639974203868356764326386018562),(524221,9570375100405579749279308417572),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=33427646920750392770784748638982227191693236669373702000747524055 then some ⟨906943,51675145,51675145,13170059490725704338647704130556,[(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(262111,13170059490725704338647704130556),(499711,13170059490725704338647704130556),(524287,649039583206376793321535588270083),(906943,13170059490725704338647704130556)]⟩ else 
  if s.den=40543383450972257624492054045768265775362878505604754572925584655 then some ⟨1048573,9044761,9044761,75244081501089628230834315562737,[(37,75244081501089628230834315562737),(61,85119641923893259356547862563745),(383,433821700522497891289554474576538),(1663,199823929096082216547649646653154),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(524221,75244081501089628230834315562737),(1048573,75244081501089628230834315562737)]⟩ else none
private def state250 : State := ⟨48767,[37,61,383,1663,8191,48767],0,8185938041117888467508975499592335360,4094925020541564026669475763603368905⟩
private def pick250 (s : State) : Option Offer :=
  if s.den=52624366020121795133791657023820331330021110985 then some ⟨1048447,12824595,12824595,53067152127757401066212945895254,[(37,53067152127757401066212945895254),(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(8191,53067152127757401066212945895254),(48767,218053822881483216715831994012193),(98047,53067152127757401066212945895254),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=281398421038803794152908569217290585658131082185 then some ⟨524287,3603983,3603983,188836832427310818870885133160600,[(37,252705061405190063473307226383321),(61,188836832427310818870885133160600),(383,497689929500377135891976567799259),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(48767,218053822881483216715831994012193),(131071,188836832427310818870885133160600),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=55173858680698635742638461431653354921966643748890295 then some ⟨3121087,38849253,38849253,17518090601172612686445971428680,[(37,46900074773996697592738864745989),(61,85119641923893259356547862563745),(1663,199823929096082216547649646653154),(48767,17518090601172612686445971428680),(98047,46900074773996697592738864745989),(131071,162260592151167408613834878265715),(1048447,17518090601172612686445971428680)]⟩ else 
  if s.den=105188500167698299635504257902734985188076344306461495 then some ⟨524287,11029401,11029401,61704596092015960515602725375888,[(37,61704596092015960515602725375888),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(48767,218053822881483216715831994012193),(98047,61704596092015960515602725375888),(499711,61704596092015960515602725375888),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=140617886375721682779944094032141495849810341209748535 then some ⟨524287,4396717,4396717,154789297069126106348611751646408,[(37,235681293726097707212170535626225),(383,514713697179469492153113258556355),(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(499711,154789297069126106348611751646408),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=586490939083059182631151614666945544291266837356820976877910322295 then some ⟨3405823,58097189,58097189,11714245483406726045329821634977,[(37,46900074773996697592738864745989),(61,85119641923893259356547862563745),(98047,46900074773996697592738864745989),(131071,162260592151167408613834878265715),(1048447,11714245483406726045329821634977),(3121087,11714245483406726045329821634977),(3405823,11714245483406726045329821634977)]⟩ else none
private def state251 : State := ⟨131071,[127,1663,8191,54167,98047,131071],0,116848993052386494360113591092654829805408092160,58451494539584909406198714007613260753239967985⟩
private def pick251 (s : State) : Option Offer :=
  if s.den=58451494539584909406198714007613260753239967985 then some ⟨524287,6596167,6596167,103175788884950445755352951928528,[(127,153073395884101802492847434750066),(1663,249721536095233573285144129474692),(8191,649117583396643152748686355676436),(54167,103175788884950445755352951928528),(98047,103175788884950445755352951928528),(131071,162260592151167408613834878265715)]⟩ else none
private def state252 : State := ⟨79823,[127,383,8191,72223,79823],0,967717359687858661825259245965051187691520,484087071696815527053589340660054185661735⟩
private def state253 : State := ⟨195071,[1663,8191,72223,98047,131071,195071],0,30391955696953517637088104588835150613067423138447360,15202992155342281853403614966968025645671199425517015⟩
private def state254 : State := ⟨524287,[127,1663,72223,98047,131071,524221,524287],1,11223692914752615181722522542155381502477232406625142727413596160,5614422770572668275548523740770940346876653582577395776220037605⟩
private def state255 : State := ⟨262111,[127,1663,72223,98047,131071,262111],1,40836697689262838412957458117970590333273501136322560,20427800528161135375722044397203870231928496560850615⟩
private def pick255 (s : State) : Option Offer :=
  if s.den=11230248555108808101347985266579185557895416774688399780356707365 then some ⟨1048573,14334557,14334557,54086597546400927143401698345461,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(72223,47477207272040351643008515356529),(98047,47477207272040351643008515356529),(131071,162260592151167408613834878265715),(262111,47477207272040351643008515356529),(1048573,54086597546400927143401698345461)]⟩ else none
private def state256 : State := ⟨98047,[127,1663,8191,72223,98047],1,1188649424767929019776546133348132627415040,594606631154650564135941697050929340435415⟩
private def pick256 (s : State) : Option Offer :=
  if s.den=594606631154650564135941697050929340435415 then some ⟨262111,3743581,524286,1127057116585756342595336405274213,[(127,192383058331924522537569220618996),(1663,210411873647410853240422343605763),(8191,649117583396643152748686355676436),(72223,443467219822658667758636527654361),(98047,181795113780595885844796523666387)]⟩ else 
  if s.den=77935685752071204091862014174162359580210279465 then some ⟨524287,3802839,3802839,865385010543693560681496401286239,[(127,190966640906362915669201804538612),(1663,211828291072972460108789759686147),(8191,649117583396643152748686355676436),(72223,178962278929472672108061691505619),(98047,178962278929472672108061691505619),(131071,178962278929472672108061691505619)]⟩ else 
  if s.den=40860666875896155379710059825329061017229706789866455 then some ⟨786431,5291509,5291509,128614490468007694388642108491838,[(127,165792746675630426809492013031721),(1663,237002185303704948968499551193037),(8191,649117583396643152748686355676436),(72223,128614490468007694388642108491838),(98047,128614490468007694388642108491838),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=8032512476464293913009542690642662801950067449872317323265 then some ⟨1689607,29121377,29121377,23369936587884457761964663101733,[(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(72223,23369936587884457761964663101733),(98047,23369936587884457761964663101733),(131071,162260592151167408613834878265715),(196583,216373353300063944699770139840366),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=31883047174592383392767823450926537033951116221944526572585 then some ⟨780287,11469149,11469149,59338729825715659193785800050513,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(72223,59338729825715659193785800050513),(98047,59338729825715659193785800050513),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(780287,59338729825715659193785800050513)]⟩ else 
  if s.den=32134095111877889371420762058493358784840975540461466072105 then some ⟨786431,12723205,12723205,53490039171881371629770110193426,[(127,128230521027567265430056013882515),(1663,274564410951768110347935550342243),(8191,649117583396643152748686355676436),(72223,53490039171881371629770110193426),(98047,53490039171881371629770110193426),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(786431,53490039171881371629770110193426)]⟩ else 
  if s.den=18564262642640716568289582773798947333929754786302663851755699745 then some ⟨1048573,8376303,8376303,81248819896065952595882600577312,[(127,142109911389659555913112259074458),(1663,260685020589675819864879305150300),(98047,81248819896065952595882600577312),(131071,162260592151167408613834878265715),(433337,81248819896065952595882600577312),(524287,81248819896065952595882600577312),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=19465984571981704094161112677870683602780724765537743143027029348713885 then some ⟨1048573,21530025,21530025,31610029892760316206170183957685,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(98047,31610029892760316206170183957685),(131071,162260592151167408613834878265715),(433337,31610029892760316206170183957685),(1048447,324558791698321576374343177838218),(1048573,31610029892760316206170183957685)]⟩ else none
private def state257 : State := ⟨1048573,[37,127,79823,98047,131071,499711,524221,1048573],0,6499898702726305809930561826563253177244748749219980811043935876666181550080,3251436032408950314383268914031306036004035879030102076586124783572474142815⟩
private def pick257 (s : State) : Option Offer :=
  if s.den=38411824753980954450912005446389785342062587079793457002679390726542845745810275445 then some ⟨33292033,312116109,312116109,2180485768653090978161429068897,[(127,3415949454990184418260913634961),(98047,3415949454990184418260913634961),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524221,2180485768653090978161429068897),(1048573,2180485768653090978161429068897),(11813803,2180485768653090978161429068897)]⟩ else none
private def state258 : State := ⟨131071,[37,61,127,8191,79823,98047,131071],0,172193066412156615082737174999632239225869434880,86136829594278550104879353632833889879555337465⟩
private def pick258 (s : State) : Option Offer :=
  if s.den=45160419977495518198836881678097581623282429213512455 then some ⟨524287,9011509,9011509,75521728252380031682457312628056,[(37,392517437955380718198946220644509),(61,402115351626893945873036770580198),(127,392517437955380718198946220644509),(8191,649117583396643152748686355676436),(79823,75521728252380031682457312628056),(98047,75521728252380031682457312628056),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state259 : State := ⟨8191,[37,61,127,383,1663,8191],1,167854700646282161817359241707520,83969180399482519463355871052215⟩
private def pick259 (s : State) : Option Offer :=
  if s.den=6064506115991826003201951075004123945 then some ⟨195071,1172385,524286,927706702953624824663685351027989,[(127,580495941044858921708098632158836),(383,580495941044858921708098632158836),(1663,580495941044858921708098632158836),(8191,2596485192636209709384415760037910),(72223,642817633454790185690287581900586)]⟩ else 
  if s.den=6702671887027893151123455695000957945 then some ⟨131071,1118371,524286,608532172098415397865957910982614,[(37,608532172098415397865957910982614),(61,1361919380924690174154508044392821),(127,608532172098415397865957910982614),(383,608532172098415397865957910982614),(8191,2596485192636209709384415760037910),(79823,608532172098415397865957910982614)]⟩ else 
  if s.den=8232926230628062585823653089056524105 then some ⟨195071,1163487,524286,865444440095649442427159967548951,[(37,584935400087733620510370304836700),(61,1361919380924690174154508044392821),(127,584935400087733620510370304836700),(1663,584935400087733620510370304836700),(8191,2596544622188165591130079326300622),(98047,584935400087733620510370304836700)]⟩ else 
  if s.den=11005924444140573308581517374684872265 then some ⟨195071,1193635,524286,865444440095649442427159967548951,[(37,570161509876869333528883800209894),(61,1361919380924690174154508044392821),(127,570161509876869333528883800209894),(383,570161509876869333528883800209894),(1663,570161509876869333528883800209894),(8191,2596544622188165591130079326300622),(131071,570161509876869333528883800209894)]⟩ else 
  if s.den=657176870507423839788201460527758923633415 then some ⟨262111,1737793,524286,391625892060721229126109504908546,[(37,395716742512551794090309737289739),(61,1361919380924690174154508044392821),(127,395716742512551794090309737289739),(8191,649117583396643152748686355676436),(79823,391625892060721229126109504908546),(98047,391625892060721229126109504908546)]⟩ else 
  if s.den=794880881129164626065682929351865529595095 then some ⟨262111,1830609,524286,1032069884905180623548753520706527,[(127,371769577141747323937962292801760),(383,433821700522497891289554474576538),(1663,371769577141747323937962292801760),(8191,649117583396643152748686355676436),(72223,538454451503234386805219412222048),(131071,371769577141747323937962292801760)]⟩ else 
  if s.den=878525906904632983210902461399470558809095 then some ⟨262111,1715607,524286,396690345657179602861698054894587,[(37,396690345657179602861698054894587),(61,1361919380924690174154508044392821),(127,396690345657179602861698054894587),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(79823,396690345657179602861698054894587),(131071,396690345657179602861698054894587)]⟩ else 
  if s.den=1079097873974650791186492034035727670966455 then some ⟨262111,1715835,524286,865385010543693560681496401286239,[(37,396637633479837470926254106521628),(61,1361919380924690174154508044392821),(127,396637633479837470926254106521628),(1663,396637633479837470926254106521628),(8191,649117583396643152748686355676436),(98047,396637633479837470926254106521628),(131071,396637633479837470926254106521628)]⟩ else 
  if s.den=1606005152734846796679205831735345213686455 then some ⟨195071,1239575,524286,549030703137669706896919682039035,[(37,549030703137669706896919682039035),(61,1361919380924690174154508044392821),(1663,549030703137669706896919682039035),(8191,2596485192636209709384415760037910),(98047,549030703137669706896919682039035),(195071,549030703137669706896919682039035)]⟩ else 
  if s.den=2146936687242945775878305175797152717605815 then some ⟨195071,1268279,524286,536604906209025716681226461104802,[(37,536604906209025716681226461104802),(61,1361919380924690174154508044392821),(383,536604906209025716681226461104802),(1663,536604906209025716681226461104802),(8191,2596485192636209709384415760037910),(131071,536604906209025716681226461104802),(195071,536604906209025716681226461104802)]⟩ else 
  if s.den=208347022633646469302702218295346825827699945545 then some ⟨524221,2271223,524286,865385010543693560681496401286239,[(127,299646813123095762471033982512302),(383,433821700522497891289554474576538),(1663,299646813123095762471033982512302),(72223,299646813123095762471033982512302),(131071,299646813123095762471033982512302),(262111,299646813123095762471033982512302)]⟩ else 
  if s.den=282843422845369693528682613533138615564688486505 then some ⟨499711,4103153,524286,865385010543693560681496401286239,[(37,389532216224615341191416864936610),(61,389532216224615341191416864936610),(127,408085795088424699888095481995996),(1663,218377507959891575244328263712540),(98047,165863845155634441836984683452832),(131071,165863845155634441836984683452832),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=109219884552032785784331859577005008382222693153545445 then some ⟨524221,5163905,524286,865385010543693560681496401286239,[(127,167381827365697309704778456877221),(383,433821700522497891289554474576538),(1663,235413104613638066073213107347537),(72223,131792651848141460179214996182838),(131071,162260592151167408613834878265715),(524221,131792651848141460179214996182838)]⟩ else 
  if s.den=141339969673482534922911517491258230722446048279900055 then some ⟨499711,4572453,524286,865385010543693560681496401286239,[(37,148840181373515906435068707073323),(127,175905592128384532832705312322464),(1663,226889339850950842945286251902295),(98047,148840181373515906435068707073323),(131071,162260592151167408613834878265715),(262111,1298242596318104854692207880018955),(499711,148840181373515906435068707073323)]⟩ else none
private def state260 : State := ⟨1048573,[61,383,1663,18793,1048573],1,1989606678083359221893583399475622785600601456640,995258943462382024969667628550025358138891546415⟩
private def state261 : State := ⟨524287,[61,383,1663,18793,524287],1,1897440407718825015586485454985172992655360,949155608109670976622197623389144445011355⟩
private def pick261 (s : State) : Option Offer :=
  if s.den=746445394041296655815971499159548255034724924005 then some ⟨9170983,152813057,152813057,4453577117051437083198651113063,[(61,30601864475820113345563183238065),(383,27113823876025832013497743207530),(1663,21810946680098361096649600302409),(18793,4453577117051437083198651113063),(524287,40564901414425672137713545389419),(786431,4453577117051437083198651113063)]⟩ else 
  if s.den=5968122785509236910241116180636759682370344344865260955 then some ⟨15990781,217879473,217879473,3123583532083708165232936903898,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(18793,3123583532083708165232936903898),(524287,40564901414425672137713545389419),(786431,3123583532083708165232936903898),(7995391,3123583532083708165232936903898)]⟩ else none
private def state262 : State := ⟨131071,[1663,9397,31231,98047,131071],1,77290740196109816581950135774828975965035560960,38663309691448600942882125689484960682662152035⟩
private def state263 : State := ⟨31231,[383,1663,9397,31231],1,6014212942318709072645754460475228160,3008556039837562422010566666022675555⟩
private def state264 : State := ⟨131071,[383,1663,15493,56827,131071],0,33597917733134755349821482711110739480721489920,16806691638646085830625965342192632774449919455⟩
private def pick264 (s : State) : Option Offer :=
  if s.den=9239532382885214172721980514564082515966536645806064034205 then some ⟨4931563,315620145,315620145,2156277869531670505147094507747,[(383,27113823876025832013497743207530),(1663,12488988692968542870679660711749),(15493,2156277869531670505147094507747),(56827,2156277869531670505147094507747),(131071,10141282475904666512092000695347),(1048573,2156277869531670505147094507747)]⟩ else 
  if s.den=57978403702821606039618833319870231393093328581554230535106977345 then some ⟨4194271,684276205,684276205,994576062807674171465233421150,[(1663,12488988692968542870679660711749),(15493,994576062807674171465233421150),(56827,994576062807674171465233421150),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else none
private def state265 : State := ⟨1663,[37,61,127,383,1663],1,20490075762485615456220610560,10251395482783850502179937865⟩
private def state266 : State := ⟨249727,[127,6143,15391,98047,131071,249727],0,7295116334246593615890611719096626334411238009733120,3649234605537317946636753963821481430480108100534135⟩
private def pick266 (s : State) : Option Offer :=
  if s.den=134631412795054460600789664269639860961760270291314566755686305917699785 then some ⟨25161727,474175329,474175329,1435259686068308557923200628736,[(127,5142170155826765181337651197222),(6143,8488124606697942298435838153264),(15391,1435259686068308557923200628736),(98047,3415949454990184418260913634961),(249727,5322724481440967050149101218232),(4194271,20282570392060316055143472046468),(16777183,1435259686068308557923200628736)]⟩ else none
private def state267 : State := ⟨98047,[127,1951,6143,15391,98047],0,222871767143986691208102400002774867640320,111488397160762654393675644452519727985655⟩
private def state268 : State := ⟨127860223,[127,1048573,1572607,3940063,50200543,67108351,127860223],0,21087361705558733677293643879474560621844287766435746702778624769232516770933748092365195260060467755745280,10548501964180243801903943697180175149001938704942039976231042620262922659875084676227281746407381782451405⟩
private def pick268 (s : State) : Option Offer :=
  if s.den=26116551433902690714172123431375338488834632363733627963861556557172214134352666193149919813598366185489729116166625164017662515756235 then some ⟨2147483647,72875445237,72875445237,9338738605693534734194507943,[(127,159704012702132058033561455671),(1572607,66313649092226994546508761851),(3940063,9338738605693534734194507943),(50200543,26686849944363815353229686765),(127860223,41583784691110777488741233772),(536866807,9338738605693534734194507943),(2147477503,9338738605693534734194507943),(2147483647,9338738605693534734194507943)]⟩ else none
private def state269 : State := ⟨1572607,[127,123127,131071,249727,1048573,1568767,1572607],0,12425060524299620811221108203850089526200174172668939366296401883767462952960,6215372791985631534816859653015595120149759989998714861772318489362051841165⟩
private def state270 : State := ⟨524287,[127,383,6143,123127,131071,249727,524287],0,4803084480517959940611364707586964559157536290288865116160,2402646411439235507683875184286399405883847087570425678545⟩
private def pick270 (s : State) : Option Offer :=
  if s.den=2402646411439235507683875184286399405883847087570425678545 then some ⟨1572607,14244225,14244225,47778291471938763037423883353678,[(127,96773906663625338939360519407118),(383,72315325378647291926652905733113),(6143,121310940570333867828589541786553),(123127,172729447872108846745748979296148),(131071,162260592151167408613834878265715),(249727,47778291471938763037423883353678),(524287,47778291471938763037423883353678)]⟩ else none
private def state271 : State := ⟨15391,[127,383,1951,6143,15391],0,2273088356151953035330678851203235840,1137091365985319840420162212536025865⟩
private def pick271 (s : State) : Option Offer :=
  if s.den=4582693088783882697232384522764057483561192796255535 then some ⟨524287,14431697,14431697,47157637375693026740150462891754,[(127,96463579615502470790723809176156),(383,433821700522497891289554474576538),(6143,432762391750938840960004740452178),(123127,172729447872108846745748979296148),(131071,162260592151167408613834878265715),(249727,47157637375693026740150462891754)]⟩ else none
private def state272 : State := ⟨524287,[127,6143,15607,98047,131071,246271,524287],0,3824741952649478073688057036981732027615799153646958018560,1913247876444600413540132091512455773363905336759047180145⟩
private def pick272 (s : State) : Option Offer :=
  if s.den=3008787003231913722536106508037128536382491079924634908826288015 then some ⟨4194271,54798551,54798551,12419392874856799168407741563524,[(127,12419392874856799168407741563524),(15607,12419392874856799168407741563524),(98047,12419392874856799168407741563524),(131071,12419392874856799168407741563524),(246271,86358740290086620417648399801481),(524287,40564901414425672137713545389419),(1572607,12419392874856799168407741563524)]⟩ else 
  if s.den=249187511468597046774305325656799833944329433086679255362065152178245021296935 then some ⟨25161727,241898471,241898471,2813431316983714737604725144640,[(127,7721579243199231475724173688659),(6143,8488124606697942298435838153264),(15607,2813431316983714737604725144640),(98047,3415949454990184418260913634961),(131071,12720691563277132806478523186784),(1048573,2813431316983714737604725144640),(15761341,2813431316983714737604725144640)]⟩ else none
private def state273 : State := ⟨524287,[37,127,6143,98047,131071,405781,524287],0,6302021500739062953552523878396736882918050822526190223360,3152460649250485848543792570891480589153326503954679697595⟩
private def state274 : State := ⟨131071,[13,37,127,6143,15607,98047,131071],0,29622191455977917164316738074554258439494696960,14817975651767892241442415461615436323505238385⟩
private def pick274 (s : State) : Option Offer :=
  if s.den=7768872000538432919589119675123972263741590917156495 then some ⟨524287,14943825,14943825,45541535305845519933935870827151,[(13,94491269257445725027479041631458),(37,83602685139935022461320598399815),(127,109042423616979603383975030596835),(6143,438139523063599467919727213515151),(15607,52411527578846773199174834914659),(98047,46900074773996697592738864745989),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3879953361124905783999956915509439599874616560619048202385 then some ⟨1048573,23872881,23872881,28507859350611135996813673844541,[(13,90339106592857321405290319695591),(37,91907010469111829705698042271548),(127,109042423616979603383975030596835),(6143,442291685728187871541915935451017),(98047,49331747297290705163940955854873),(131071,162260592151167408613834878265715),(499423,28507859350611135996813673844541),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=4068414335734825832646186822766479609559326310817997230719446605 then some ⟨1572607,16684677,16684677,40789805750622378061424216654811,[(13,83303277030672900498881259438561),(37,89413546054047220030195907529739),(127,109042423616979603383975030596835),(6143,109042423616979603383975030596835),(98047,46900074773996697592738864745989),(131071,162260592151167408613834878265715),(499423,40789805750622378061424216654811),(1048573,40789805750622378061424216654811)]⟩ else none
private def state275 : State := ⟨15607,[13,37,127,383,6143,15607],0,2304987205224771503082200851713884160,1153049506135591368295592986228949105⟩
private def pick275 (s : State) : Option Offer :=
  if s.den=113053044928076326887278005520789772897935 then some ⟨246271,12894517,524286,52779389397980314185226884796347,[(13,203792641972415011350814304732528),(37,86358411542360060264538583484150),(127,109042423616979603383975030596835),(6143,439517386264811986821336206057318),(15607,1473383990295998727440523895433909),(98047,52779389397980314185226884796347)]⟩ else 
  if s.den=151131351818698096233871668298014588141455 then some ⟨246271,4123777,524286,165034320197691807031939218552201,[(13,239753099043144311803848889463984),(37,240803805290380557553834269079121),(127,165034320197691807031939218552201),(383,509591185615186641811449525103458),(6143,432762391750938840960004740452178),(15607,1437423533225269426987489310702454),(131071,165034320197691807031939218552201)]⟩ else none
private def state276 : State := ⟨1568767,[13,1951,24571,75181,131071,1568767],0,2108821031421116521462911666453141793014545349201163714560,1054892952015636345074515640228034988836185107828311703055⟩
private def state277 : State := ⟨3995647,[13,383,24571,131071,2405791,3995647],0,12921897754667013902930601318159466831430281676681735213647134720,6463904843782107743551413437011941169145296050252431373471194705⟩
private def pick277 (s : State) : Option Offer :=
  if s.den=31101601732149957758824853416671352902577292714769644000397904489878605 then some ⟨67108351,557299015,557299015,1221184167788053468794932671582,[(13,6240741530962723849848572240983),(383,1694626803079183727549324673565),(24571,1221184167788053468794932671582),(131071,1694626803079183727549324673565),(3995647,1221184167788053468794932671582),(4811581,4420095641913672779501261993369)]⟩ else none
private def state278 : State := ⟨25100287,[13,1951,24571,4194271,4811581,25100287],0,1638182438560861001004128441686342002854218275681673262546528259651453352673280,819465770705041774021276358543785362866468324615573177686400221506250629761555⟩
private def pick278 (s : State) : Option Offer :=
  if s.den=819465770705041774021276358543785362866468324615573177686400221506250629761555 then some ⟨109051903,2174539041,2147483646,312969655182142543527113070979,[(13,963621344733585787916157078866),(1951,2661351562862034724447459240961),(24571,312969655182142543527113070979),(4194271,596576291890349484044965968928),(4811581,4420095641913672779501261993369),(25100287,312969655182142543527113070979)]⟩ else none
private def state279 : State := ⟨2405791,[13,383,1951,24571,131071,2405791],0,3233993023075860011425080817469273277183145681672093040640,1617736712923365788707414202759137924132260945537088580015⟩
private def pick279 (s : State) : Option Offer :=
  if s.den=74905446058262383953430004009370325524081232085405783375887083861193115 then some ⟨13631383,314070109,314070109,2166919787460184333959489328110,[(13,6248889211830777093292397920545),(383,27121971556893885256941568887092),(1951,3796406769186419000196448652588),(24571,3301974993784568609708478739737),(131071,10141282475904666512092000695347),(9623161,8840192317293942727273224845376)]⟩ else none
private def state280 : State := ⟨4811581,[13,249727,524287,786271,1568767,4811581],0,19172808420855692427882153721084209528211751038923781382632371203580306490612776960,9590788682347631772941287004564111089914934029795565159878503994085306089986052845⟩
private def state281 : State := ⟨524287,[13,383,24571,75181,249727,524287],0,1342790415242362380344040685786579516374470618894083031040,671703980586317490846128240490805466293500099398869493135⟩
private def pick281 (s : State) : Option Offer :=
  if s.den=1332314475495687691546158466423102066733367490292508035525450024614323459155 then some ⟨436206367,4139434059,2147483646,164410091848712048036697379569,[(13,164410091848712048036697379569),(383,164410091848712048036697379569),(249727,332670275211633387521485957738),(786271,422636723672830542761592812130),(1048573,316913557049165736464488099147),(2405791,552511834129882947011466217159)]⟩ else none
private def state282 : State := ⟨75181,[13,383,1951,24571,75181],0,10255836200451086970551516551675852694602383360,5130306745668404345633049258504410693617241615⟩
private def state283 : State := ⟨786271,[13,1951,37591,98047,131071,524287,786271],0,722684257971520923060611298393243223865365128132358376710471680,361507660458215113858693485218789805781277855801992388757325835⟩
private def state284 : State := ⟨131071,[13,1951,24571,37591,98047,131071],0,1753096678245055765893857295008397782227249665146880,876952675459145614020768082350464684695912831405355⟩
private def pick284 (s : State) : Option Offer :=
  if s.den=459774887358449076538106435591278078145166050639019356885 then some ⟨1048573,16934473,16934473,40188125951240226189899692471301,[(13,40188125951240226189899692471301),(1951,170326583947095645341641680685311),(24571,40188125951240226189899692471301),(37591,141441147965140604052490398267773),(98047,40188125951240226189899692471301),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419)]⟩ else none
private def state285 : State := ⟨24571,[13,37,127,383,1951,24571],0,3628789441746737914770363872905789440,1815312322371859775125970094485263565⟩
private def state286 : State := ⟨4194271,[13,127,383,28411,499423,524287,4194271],0,10900035554091329563372364470815471434057739197321999894194421760,5452510398283842516592343066540617426916878046889279389202586955⟩
private def state287 : State := ⟨1048573,[13,127,383,15607,131071,909151,1048573],0,4960637568866371446642515712294417100473335033727975661145948160,2481453647880513412629038490423496125714583330513086454319927105⟩
private def pick287 (s : State) : Option Offer :=
  if s.den=2481453647880513412629038490423496125714583330513086454319927105 then some ⟨13631383,120037373,120037373,5669607030152825211584305621747,[(13,13388446117887065579664540816011),(127,7985297680362261490847500900922),(383,27113823876025832013497743207530),(15607,12817311617077166941400274196775),(131071,12456973126114102791355195974522),(909151,5669607030152825211584305621747),(1048573,5669607030152825211584305621747)]⟩ else none
private def state288 : State := ⟨131071,[13,127,383,15607,28411,131071],0,9925033859355892506567250543243716361810083840,4964807181801870021284396900017870937582271605⟩
private def pick288 (s : State) : Option Offer :=
  if s.den=1299990009773770582919497349251065900824452699143493443605 then some ⟨13631383,615032065,615032065,1106551629697350701425216285047,[(13,9764892401878322531900536192282),(127,5703769980134524235767956232572),(383,27113823876025832013497743207530),(28411,4630702500612949383477180236346),(131071,14738500826341840046434740642872),(499423,10646109909806177994078685600385),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=15571212416891758092294745520888580322746995631971792585682280484923445 then some ⟨6492511,190617569,190617569,3570314832007310548204238271781,[(13,14438092216959822911354574490994),(127,3570314832007310548204238271781),(15607,11767665518004409609710240521792),(524287,40564901414425672137713545389419),(909151,3570314832007310548204238271781),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else none
private def state289 : State := ⟨15607,[13,127,383,7103,15607],0,2665141456041142050438794734794178560,1333242819808091403060979485786134705⟩
private def state290 : State := ⟨59747,[1951,8191,9397,59747],0,110565290731587147591519550001376594493440,55308294249384202474075307529085371880745⟩
private def state291 : State := ⟨3995647,[13,9397,98047,131071,196583,3995647],0,18680112818496883040210510954024121158783092229639252213760,9344329741518139951958709595437744081836591458232600952395⟩
private def state292 : State := ⟨196583,[13,1951,9397,98047,131071,196583],0,4675114729449862210137257074202762895726323297157120,2338627446698404526715875950862962639551639936719285⟩
private def state293 : State := ⟨2096893,[13,9397,98047,131071,249727,2096893],1,13056738829476401021906393052142485171041771132592390043840020480,6531355683697174800606808186195939008986639639084521493923316215⟩
private def pick293 (s : State) : Option Offer :=
  if s.den=94272222885147128362425342536641268704460278342861414578296916274221065 then some ⟨14433791,567401357,567401357,1199441498413400740116222906502,[(13,6240741530962723849848572240983),(98047,1199441498413400740116222906502),(131071,10141282475904666512092000695347),(249727,5322724481440967050149101218232),(2096893,1199441498413400740116222906502),(14433791,11787699389184651927134961790937)]⟩ else none
private def state294 : State := ⟨4194271,[13,9397,98047,249727,1048447,4194271],1,26116491383820852874276606733385552900297159270731161887037194240,13064222034608457869865519117057583435664767837778405980104488605⟩
private def state295 : State := ⟨249727,[13,8191,9397,98047,131071,249727],1,5938972913136649930885305694392766310706584789975040,2970849037717668706058893971407268538415388850903165⟩
private def pick295 (s : State) : Option Offer :=
  if s.den=2970849037717668706058893971407268538415388850903165 then some ⟨2555591,22321947,22321947,40541799261586828779531490810175,[(13,39202171189380862356779454739989),(8191,30488591960274653771319733662281),(9397,141452436770617964044932330615863),(98047,37593444906329614929868014532523),(131071,162260592151167408613834878265715),(249727,30488591960274653771319733662281)]⟩ else none
private def state296 : State := ⟨786431,[13,1951,9397,98047,131071,262111,786431],0,4902213102547618716856884473839236306149125177639824261120,2452228613941806996186488111304972073011286463739668420195⟩
private def state297 : State := ⟨1048447,[13,9397,98047,131071,524287,749183,1048447],0,9793758989384093815385888367063398434096069858893104264647802880,4899125542601396811556130302079643828920101758232216596658746365⟩
private def state298 : State := ⟨749183,[13,8191,9397,98047,131071,524287,749183],0,9341196692047763756891985455705383990523201779099301314560,4672745062555758003557767156641817687417772913873773873795⟩
private def state299 : State := ⟨103886821,[9397,98047,786431,1048447,1048573,33554167,103886821],0,629755441506639384807964849379863929435403736172811799496304882079481499323964871244466259503349760,315021698589483585907388004087148234479590641654257419811670141104402437982012909086230079434518635⟩
private def state300 : State := ⟨33554167,[13,9397,98047,786431,1048447,1048573,3995647,33554167],0,6061937687406005978390260598980147158947683818577218576349413037964348349437090983921582080,3032354783379920595581493480170581352947460406496194736882651757188743295764271284095121935⟩
private def state301 : State := ⟨1048573,[13,1951,9397,98047,131071,786431,1048447,1048573],0,10780060054801910067960460408827943836417288378029967586947797625077760,5392497466494056915165563108139325665950715837402663079290246515312265⟩
private def state302 : State := ⟨2096893,[13,1951,9397,98047,131071,524287,786431,2096893],0,21557508815356661914224348180012915123701706790518142594862465742274560,10783693829622851710860629753498893270809370815802793312742329705449865⟩
private def pick302 (s : State) : Option Offer :=
  if s.den=217612147149285801089582118471127112973420609176809311569234418361429677307869823145 then some ⟨4811263,71268429,71268429,9549315782474690538313244071419,[(13,33371204397199151139217856062309),(1951,9549315782474690538313244071419),(98047,33371204397199151139217856062309),(524287,40564901414425672137713545389419),(786431,9549315782474690538313244071419),(2096893,9549315782474690538313244071419),(4194271,20282570392060316055143472046468),(4811263,9549315782474690538313244071419)]⟩ else none
private def state303 : State := ⟨786431,[13,1951,8191,9397,98047,131071,524287,786431],0,9805623180581148218408398879182279042845472703021716602880,4905065347573005957817967549670749771062139117452833101315⟩
private def pick303 (s : State) : Option Offer :=
  if s.den=4905065347573005957817967549670749771062139117452833101315 then some ⟨1048573,16405489,16405489,41483965143731889182135882378364,[(13,41483965143731889182135882378364),(1951,170326583947095645341641680685311),(8191,41483965143731889182135882378364),(9397,141452436770617964044932330615863),(98047,41483965143731889182135882378364),(131071,162260592151167408613834878265715),(524287,41483965143731889182135882378364),(786431,41483965143731889182135882378364)]⟩ else none
private def state304 : State := ⟨1048573,[13,1951,9397,98047,131071,1048447,1048573],1,13707555204775377995758642080724008987957367424049336226079047680,6856923832471071098628567678714757767624516120807372902759741815⟩
private def pick304 (s : State) : Option Offer :=
  if s.den=6856923832471071098628567678714757767624516120807372902759741815 then some ⟨3995647,44387513,44387513,78052621276195615053836337808988,[(13,38186610990496050269581391019698),(1951,15332346595806728953855766031847),(9397,141452436770617964044932330615863),(98047,38642337792296896624270959423397),(131071,162260592151167408613834878265715),(1048447,30133573831785863407434814890488),(1048573,44921801052585373686546107740574)]⟩ else 
  if s.den=14378235585841761689216553165523224559627474482108134588186583293680795 then some ⟨4194271,30179259,30179259,59735767305135508562734526209055,[(13,34577412453692059490922163449779),(1951,22550743669414710511174221171685),(9397,141452436770617964044932330615863),(98047,38455194188850859141998029766143),(131071,24963159782400527214582835946625),(1048573,48437427787666345724068870481866),(2096893,26534229413110776254379308056112)]⟩ else 
  if s.den=27397847140441537822021940559753585729935594964555617116793254103879305 then some ⟨4194271,25772585,25772585,69498944473996843424440636026308,[(13,33371204397199151139217856062309),(9397,141452436770617964044932330615863),(98047,39634472106057896177949244706464),(131071,26406537560818091275157273314398),(1048447,38687250633984635036830516673168),(1048573,50954963691971554624036004023383),(3995647,26406537560818091275157273314398)]⟩ else 
  if s.den=57450353883861877568233053006163375642001839532011921642883956977645787499365 then some ⟨4811263,37204403,37204403,62929385710692104990165021051674,[(13,36706491390729790442542493344858),(9397,23575399595043191252150308923143),(98047,36326115251813128190377699871064),(131071,24963159782400527214582835946625),(1048573,45243809382109749296638375639248),(2096893,24405150476073045302758978161033),(3995647,18292585795339248607933561381527)]⟩ else 
  if s.den=114913995723586869282309786653498231773082697827581652760069558683531956461655 then some ⟨4194271,60900561,60900561,80797232868178900107299552337614,[(13,33371204397199151139217856062309),(9397,141452436770617964044932330615863),(98047,40135883691685880779913320715526),(1048447,27388962239802578353971600361863),(1048573,43589908624392845036118085152200),(3995647,11175015840032687497357359562970),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=276408761978330948654569663305592621181464696472306274159306795500139004501557347995 then some ⟨4811263,46120347,46120347,64483935748057871718011219682154,[(13,38455803040558984683519666027550),(98047,36753321410129672226175416268578),(131071,24925476849010838205047067653535),(1048573,43689259344743982568792177008767),(2096893,27008874442535327615331583638751),(3995647,14756279562291171116443447723053),(4811263,14756279562291171116443447723053)]⟩ else 
  if s.den=1159333254511616126344350556282411268835403113937596508824429872469163522549751439532336645 then some ⟨6291437,63605549,63605549,34022784078447926677835563204712,[(13,33371204397199151139217856062309),(98047,38281493297286805814002343460306),(1048573,10699769824200038379147536559484),(2096893,24980619573489761246683628056967),(3995647,10699769824200038379147536559484),(4194271,20282570392060316055143472046468),(4811263,10699769824200038379147536559484)]⟩ else none
private def state305 : State := ⟨524287,[13,1951,8191,9397,98047,131071,524287],1,12468494644904007235728453164650318200232788979875840,6237121053942438634562940104943408602995226685434365⟩
private def pick305 (s : State) : Option Offer :=
  if s.den=6237121053942438634562940104943408602995226685434365 then some ⟨1217423,10782337,10782337,162220449055880829805763589895801,[(13,117165803809497302508019022275081),(1951,170326583947095645341641680685311),(8191,73749901587848813568152712980526),(9397,184868338992266452984798639910418),(98047,63118481071578167787442482540060),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=5313172652374567602554689846617406882773322789934174471995 then some ⟨1048573,28392537,28392537,124224318634424770318732723572228,[(1951,170326583947095645341641680685311),(9397,141452436770617964044932330615863),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(524287,92121934001498619851641376749333),(851863,60484993162340218312343962545092)]⟩ else 
  if s.den=6539290857642787959091610864207601919584536432663603681155 then some ⟨2096893,14513879,14513879,111774366854414445910354072476862,[(13,46890616481085237580301531717575),(1951,170326583947095645341641680685311),(9397,141452436770617964044932330615863),(98047,46890616481085237580301531717575),(131071,162260592151167408613834878265715),(524287,104571885781508944260020027844699),(1048447,54093097553990739230635576349738)]⟩ else 
  if s.den=6540076734895584706359565794660824789068513831225968411145 then some ⟨1465931,14513275,14513275,93564136413435201778555072820464,[(13,86370106798247383111823816870916),(1951,170326583947095645341641680685311),(8191,86370106798247383111823816870916),(9397,141452436770617964044932330615863),(98047,46892567931213108476670442395913),(131071,162260592151167408613834878265715),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=13712193224355158571903485179880871011963377353897281913788151415 then some ⟨3145721,17550879,17550879,38776675164923473458323609596052,[(13,38776675164923473458323609596052),(1951,170326583947095645341641680685311),(9397,141452436770617964044932330615863),(98047,38776675164923473458323609596052),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(2096893,38776675164923473458323609596052)]⟩ else 
  if s.den=43134734181911733777966803303540033440624447373079111559123577457345215 then some ⟨3145721,36712273,36712273,18537798894715043302460439179659,[(13,36583884841041893095279054445792),(1951,170326583947095645341641680685311),(9397,141452436770617964044932330615863),(98047,30158523953356409183156657678826),(131071,162260592151167408613834878265715),(2096893,18537798894715043302460439179659),(3145721,18537798894715043302460439179659)]⟩ else none
private def state306 : State := ⟨131071,[13,1951,8191,9397,98047,131071],1,23781766214187635871369272546101223373857095680,11896387005480659704633035160023820165282043395⟩
private def pick306 (s : State) : Option Offer :=
  if s.den=11896387005480659704633035160023820165282043395 then some ⟨786431,6408989,6408989,177230573588745977316511327809215,[(13,177230573588745977316511327809215),(1951,204560074586101053318820842251281),(8191,649117583396643152748686355676436),(9397,178260425958163446619916919594809),(98047,106189093762195086764347577264299),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=3118173894393541195841069478829003527342241676306845 then some ⟨3995647,19978283,19978283,40079117914252896959408527363734,[(13,37992205644585579582891875263195),(1951,34065226418200048869402301231970),(9397,141452436770617964044932330615863),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(262111,34065226418200048869402301231970)]⟩ else 
  if s.den=9355687529107160692174262473932692916402922669173245 then some ⟨786431,16568665,16568665,41075411558014899023352165962891,[(13,95436064324432469960967023617545),(1951,170326583947095645341641680685311),(8191,703478236163060723686301213331090),(9397,141452436770617964044932330615863),(98047,41075411558014899023352165962891),(131071,162260592151167408613834878265715),(786431,41075411558014899023352165962891)]⟩ else none
private def state307 : State := ⟨524221,[13,9397,98047,249727,524221],1,6225920424104101194448620143471039353751875670627560980480,3114394565788715921184563293672699923887481906394752041065⟩
private def state308 : State := ⟨98047,[13,1951,8191,9397,98047],1,181440477097989165278391056412515437117440,90762922427391716738508405063086572661245⟩
private def pick308 (s : State) : Option Offer :=
  if s.den=47585820310689920993682356165310469920846157315 then some ⟨524287,3174847,3174847,865385010543693560681496401286239,[(13,214361427130780452389280244012873),(1951,214361427130780452389280244012873),(8191,649117583396643152748686355676436),(9397,214361427130780452389280244012873),(98047,214361427130780452389280244012873),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=11883464148727661899989313758094487721923148327803005 then some ⟨786431,4908105,4908105,227103210791090567996592679617561,[(13,144229060908340741173149661554207),(8191,654685239579152452474118575394427),(9397,141452436770617964044932330615863),(98047,138661404725831441447717441836216),(249727,227103210791090567996592679617561),(524287,649039583206376793321535588270083)]⟩ else none
private def state309 : State := ⟨1048573,[13,383,131071,225527,249727,262111,1048573],0,1968470816724626764449139936630272162995865506514966861772502712975360,984686138325519024785718230950408896056362554104401947885310184487665⟩
private def state310 : State := ⟨225527,[13,383,1951,8191,131071,225527],0,54702331212807085741658874212397159606103572480,27363983316012083400887069676121575269162375195⟩
private def pick310 (s : State) : Option Offer :=
  if s.den=14346580720802027170000879099284752333143334203860965 then some ⟨524287,3799545,3799545,179117429545347384206990367231744,[(13,179117429545347384206990367231744),(383,433821700522497891289554474576538),(1951,179117429545347384206990367231744),(8191,649117583396643152748686355676436),(131071,179117429545347384206990367231744),(225527,179117429545347384206990367231744),(524287,649039583206376793321535588270083)]⟩ else none
private def state311 : State := ⟨249727,[8191,9397,131071,238991,249727],0,14476246475770584206532932630082367882347300425564160,7241488086052437726087704153320290424637492191155245⟩
private def state312 : State := ⟨524287,[13,383,9397,131071,249727,524221,524287],1,4363597357869707038125221975935858672893812157964008193114767360,2182805428661093603170704001424266529021238432301451340277131415⟩
private def pick312 (s : State) : Option Offer :=
  if s.den=2288830836747448902757514606885447427135387046673629736228412519220795 then some ⟨1498361,24782313,24782313,76759006715424961777523404078672,[(13,51234761097529502821823219805801),(383,433821700522497891289554474576538),(9397,141452436770617964044932330615863),(131071,162260592151167408613834878265715),(249727,27461711658709052981727299419693),(524221,27461711658709052981727299419693),(1048573,52985957276604511937427483692564)]⟩ else 
  if s.den=2188046748512948485222392966200460520576334548847449798053066830761945733765 then some ⟨1048573,14665103,14665103,46407088572230070728228040052875,[(9397,141452436770617964044932330615863),(131071,162260592151167408613834878265715),(249727,46407088572230070728228040052875),(524221,46407088572230070728228040052875),(955967,177978185909725112471710361938294),(1048573,46407088572230070728228040052875)]⟩ else none
private def state313 : State := ⟨131071,[13,383,1951,8191,9397,131071],1,242552282700183949406099793428741263196160,121333513574924879951788786602586720300285⟩
private def pick313 (s : State) : Option Offer :=
  if s.den=121333513574924879951788786602586720300285 then some ⟨262111,4552313,524286,865385010543693560681496401286239,[(13,181148722811904074792131855959388),(383,433821700522497891289554474576538),(1951,196723776139784858367579785950933),(8191,649117583396643152748686355676436),(9397,154751530619214861766193750693766),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=30300254344525265495720358311904173900429272195 then some ⟨524287,3047793,3047793,865385010543693560681496401286239,[(13,223297557885944657962909296944884),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(9397,223297557885944657962909296944884),(131071,223297557885944657962909296944884),(249727,227103210791090567996592679617561)]⟩ else 
  if s.den=15886029449528117870954739498273303621734361831299965 then some ⟨786431,4038569,4038569,227103210791090567996592679617561,[(13,168516307098350164854617864610841),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(9397,168516307098350164854617864610841),(131071,168516307098350164854617864610841),(249727,227103210791090567996592679617561),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=16673820071699353707343690208235048215036481093209245 then some ⟨524287,3962871,3962871,865385010543693560681496401286239,[(13,186340407254531002650614499289903),(383,433821700522497891289554474576538),(1951,186340407254531002650614499289903),(9397,171735273200131149090331028908975),(131071,171735273200131149090331028908975),(262111,171735273200131149090331028908975),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4163903065045264503273817724631913885596415313963865126115 then some ⟨786431,13137665,13137665,259271618939390680256764739161771,[(13,61428268029442199657502990836512),(383,433821700522497891289554474576538),(9397,143554704888811705384313522083015),(131071,162260592151167408613834878265715),(249727,197037070760984197075801811540504),(262111,51802564142248788268444142460897),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=8740766631806306899817416624651185210334639155163243623145 then some ⟨524287,29317921,29317921,865385010543693560681496401286239,[(13,139175278863531921132317127696165),(383,433821700522497891289554474576538),(1951,209036028992618625768943522069154),(9397,191688289177716163970284959048430),(131071,162260592151167408613834878265715),(524221,23213267197284450248936451355591),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=12493266026021847265372806738366572440544175909351062774915 then some ⟨786431,4633413,4633413,146881949405735453957320276621907,[(13,148339333248292747427951078947053),(383,433821700522497891289554474576538),(8191,650574967239200446219317158001582),(9397,146881949405735453957320276621907),(131071,162260592151167408613834878265715),(249727,146881949405735453957320276621907),(524287,649039583206376793321535588270083),(786431,146881949405735453957320276621907)]⟩ else none
private def state314 : State := ⟨9397,[13,383,1951,8191,9397],1,1850527059174987406967924449376993280,925708307519778440324623956501336835⟩
private def pick314 (s : State) : Option Offer :=
  if s.den=925708307519778440324623956501336835 then some ⟨249727,2729749,524286,865385010543693560681496401286239,[(13,249314033576668377541945876658820),(383,433821700522497891289554474576538),(1951,249314033576668377541945876658820),(8191,2596485192636209709384415760037910),(9397,249314033576668377541945876658820)]⟩ else 
  if s.den=31764302485427559447862385322066967106464062198687895 then some ⟨524221,4665245,524286,865385010543693560681496401286239,[(13,145879741330171711652174583513522),(383,433821700522497891289554474576538),(9397,145879741330171711652174583513522),(249727,227103210791090567996592679617561),(524221,145879741330171711652174583513522)]⟩ else none
private def state315 : State := ⟨786431,[127,383,1951,15391,16381,524287,786431],0,20471660460413746671769796236684995676210214668861440,10240517322613532680676277638463628907428802172653285⟩
private def state316 : State := ⟨1568767,[127,1951,15391,16381,1048573,1568767],1,42820299442821091526028453688592893788121928180518292029440,21419946805339999776375264548687216253138995321391307842385⟩
private def state317 : State := ⟨524287,[127,383,1951,15391,16381,524287],1,26031062393714582661653895361181889440168017920,13021507700756369828600700682531117043235582235⟩
private def state318 : State := ⟨2096893,[1951,30781,48767,131071,524287,1568767,2096893],0,1078322759075751746445937564225381024173902149941810381201966683277880197120,539408065353140012015521286632535792673790800034199889507761188341069500015⟩
private def state319 : State := ⟨1048447,[383,1951,30781,48767,131071,524287,1048447],0,327803489653317245568626971464580985597739250270148163388047360,163976918523749701491356686539217684903958882727174135505654565⟩
private def pick319 (s : State) : Option Offer :=
  if s.den=4501127894818621237655459580838732783570697323433569715366956431168010025980436465 then some ⟨4194271,196048301,196048301,3471413577013742786410320459057,[(383,27113823876025832013497743207530),(1951,3471413577013742786410320459057),(30781,7216024070513697339716645734909),(524287,40564901414425672137713545389419),(2096893,3471413577013742786410320459057),(3121087,3471413577013742786410320459057),(4194271,20282570392060316055143472046468)]⟩ else none
private def state320 : State := ⟨131071,[383,1951,8191,30781,48767,131071],0,596343870007307122471165931134191675360181632368640,298309545360683907881836748474888556413789380690085⟩
private def pick320 (s : State) : Option Offer :=
  if s.den=312761747904772961166988093428251482306368234816377547995 then some ⟨1568767,19333489,19333489,35201340732750148042432962558571,[(383,35201340732750148042432962558571),(1951,170326583947095645341641680685311),(30781,35201340732750148042432962558571),(48767,218053822881483216715831994012193),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218)]⟩ else none
private def state321 : State := ⟨249727,[383,8191,48767,246247,249727],0,279786518382170234119276985036697435738434967667243745280,139957760804066471911273604976967503199981030138152041315⟩
private def state322 : State := ⟨48767,[383,1951,8191,30781,48767],0,4549742660578209857720687340806516077882245120,2275938578027816281876515388414588706989260635⟩
private def pick322 (s : State) : Option Offer :=
  if s.den=297985496427089866511859655275229185940167613607643217115 then some ⟨524287,32097337,32097337,21203152580598101547388470727760,[(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(30781,21203152580598101547388470727760),(48767,218053822881483216715831994012193),(249727,21203152580598101547388470727760),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=323032134387398990547525781437372311733413075333755164650742133031465 then some ⟨1048573,15929285,15929285,42724123138099225855193702345306,[(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(48767,218053822881483216715831994012193),(246247,42724123138099225855193702345306),(1048447,324558791698321576374343177838218),(1048573,42724123138099225855193702345306)]⟩ else none
private def state323 : State := ⟨1048447,[127,1951,98047,492487,524287,1048447],1,152445922855009830829871365169749371765765402637194568947277580206080,76257895336838240918340842987234238612050489110850801036425141950805⟩
private def pick323 (s : State) : Option Offer :=
  if s.den=752642923025883045507257261685300727246936050582035380470740291081604488627776415 then some ⟨2147477503,7316244589,2147483646,93021047282250301887323796641,[(127,159704012702132058033561455671),(1951,166334471459280184596043029987),(492487,168688208577568314958051340770),(1048447,93021047282250301887323796641),(1048573,93021047282250301887323796641),(9412511,93021047282250301887323796641)]⟩ else 
  if s.den=1616283744990244526935960192702567177552334294304591035510960324853417176471969192126491745 then some ⟨2147477503,16375967629,2147483646,41558749336843655953391309361,[(127,159704012702132058033561455671),(1951,166334471459280184596043029987),(492487,168688208577568314958051340770),(1048447,79237910696394224121581550991),(9412511,41558749336843655953391309361),(2147477503,41558749336843655953391309361)]⟩ else none
private def state324 : State := ⟨524287,[127,1951,8191,61561,98047,524287],1,295238686984237462071963847372200111974687687825078353920,147687439973729104822143091486715012696994420439988453245⟩
private def state325 : State := ⟨98047,[127,1951,8191,61561,98047],1,563123105972742962020805067772293304395079970979840,281691974002271856487273366470492330912256875413635⟩
private def pick325 (s : State) : Option Offer :=
  if s.den=342263028103901180114205844589125963726430436782206065255844188386645 then some ⟨1022757121,6962039719,2147483646,97753641362395239004632460481,[(127,159704012702132058033561455671),(1951,175898196205156853999009098853),(262111,97753641362395239004632460481),(492487,178251933323444984361017409636),(9412511,97753641362395239004632460481)]⟩ else none
private def state326 : State := ⟨15759487,[127,383,8191,131071,3995647,15759487],1,5836325723791536332386491777246320771522481844433704293840784227041280,2919497446573394637068896059984484141362676786264294184701628649475795⟩
private def state327 : State := ⟨33554167,[383,8191,123121,7928863,33554167],1,103424690680400267653307435227729260495629978570361284541819300416262431047680,51735991152901387777018298135953873566701097346357665593626486922509569155605⟩
private def state328 : State := ⟨50200573,[127,1951,8191,15759487,33554167,50200573],1,259025638809960568634509118098344929964057091295591342291796508122720756742997128923284766720,129572040376890502676285607419324237031065513544877794402182055552475857815815149453411636895⟩
private def pick328 (s : State) : Option Offer :=
  if s.den=33134352765649833750309192345398107719536745821066574099761560855682844052647097082311269755307272545 then some ⟨799014911,4363279511,2147483646,310098353659168853195687802237,[(127,159704012702132058033561455671),(8191,211300893866569778414758998403),(15759487,155975506984172421248937314496),(33554167,633830307042730286126058675436),(50200573,254772966776771496029866118330),(255721471,155975506984172421248937314496)]⟩ else none
private def state329 : State := ⟨15759487,[127,383,1951,8191,4194271,15759487],1,6126449969111036476664449831300074559874929666130910875016060909649920,3064625947871981308111951768113445027570597634626263890269256692912435⟩
private def state330 : State := ⟨131071,[127,383,1951,8191,123121,131071],1,92685158337939796847524510485068594429635223310009630720,46363787903793353477585626939588614230440062661416323155⟩
private def pick330 (s : State) : Option Offer :=
  if s.den=46363787903793353477585626939588614230440062661416323155 then some ⟨7928863,89197627,89197627,8641304436735402080738291394931,[(127,9976872371742294514817935754298),(383,27113823876025832013497743207530),(1951,7629852460557912901951407461362),(8191,8641304436735402080738291394931),(123121,43184449914285080549375101120909),(131071,11476850410911558946171645054714)]⟩ else 
  if s.den=185253330046428201442654577524286427684015145052900147365306285 then some ⟨25100287,234793937,234793937,10275465664186551105658855460167,[(127,8557513237781104177055663352580),(383,2898561787998286032942789382435),(8191,2898561787998286032942789382435),(123121,4119349756033271758434084256519),(131071,11884757568695260105147033522863),(3995647,5139201339159340829109719443454)]⟩ else none
private def state331 : State := ⟨524287,[383,1951,8191,123121,195071,524287],0,72321116829194368202561205237373203410311209126120794735247360,36177128888310301263338315483408376236259688616236835372205485⟩
private def state332 : State := ⟨1568767,[127,1951,123121,196583,524287,1568767],0,114334442141257373122403523877312028824324051977895926710458185154560,57193383585659949908645848707506169256386713214516318611779162308635⟩
private def state333 : State := ⟨2096893,[127,383,1951,246241,524287,2096893],1,200703843800125510712581491072706679614805206462939316630802020380987883520,100397871197754804406009602054777508592232186257868116238243285031562775385⟩
private def pick333 (s : State) : Option Offer :=
  if s.den=401154452857695390960459048421365587874026758324691965042988067106508708778749095 then some ⟨12581357,93833565,93833565,7252892222968155658657424077020,[(127,7252892222968155658657424077020),(383,27113823876025832013497743207530),(246241,7252892222968155658657424077020),(524287,40564901414425672137713545389419),(2096893,7252892222968155658657424077020),(3995647,7252892222968155658657424077020)]⟩ else none
private def state334 : State := ⟨1048447,[127,383,1951,246241,524287,1048447],1,95714825737555408481583471111418450152847595759699496794211829678080,47879348730600371314134580092917239264107508708297522209403763106445⟩
private def state335 : State := ⟨524287,[127,383,1951,8191,246241,524287],1,91291915037803885821312522043457043318168946633213565951016960,45666923297601472763176946562789763587580019503415549102056435⟩
private def state336 : State := ⟨246241,[127,383,1951,8191,246241],1,174125509334190150873780292593874060283983128801753169920,87102909852049493432369954934586902951208058760594005005⟩
private def state337 : State := ⟨1568767,[127,123121,249727,524287,1048447,1568767],1,152280061690943580133928465124444684449284249879125301256262942198815784960,76174886052585525602363851508520595315227920456399950236948392621814981805⟩
private def state338 : State := ⟨1048447,[127,383,123121,249727,524287,1048447],1,97069841870144967346305167573818872165472682945550458229810234654720,48557170091279027161053140146701578574273885450420585234740654680915⟩
private def pick338 (s : State) : Option Offer :=
  if s.den=101819190064212353100822202201637513201344890483788772234631035615827897095 then some ⟨5909807,52127127,52127127,27046557375925016624867351931841,[(127,13055865017112432206876646297111),(383,27113823876025832013497743207530),(123121,43184449914285080549375101120909),(249727,13055865017112432206876646297111),(524287,40564901414425672137713545389419),(2096893,27046557375925016624867351931841)]⟩ else none
private def state339 : State := ⟨524287,[127,383,8191,123121,249727,524287],1,92584316885668118348554403817660839798895780187048340241776640,46313423655443744091072929911289343738189804015291746015526445⟩
private def state340 : State := ⟨249727,[127,383,8191,123121,249727],1,176590570231758343407734687457391433332244453786942177280,88336013777651828275492106253424829793967433896495137235⟩
private def state341 : State := ⟨3995647,[127,383,123121,524221,524287,3995647],1,203544586579404540288859150223529907217313683196329409256590323324666511360,101818843944684195933793059507309533728335549964098167183167387437365875495⟩
private def state342 : State := ⟨524221,[127,383,1951,123121,524221],1,97163335941657720072015996905690972352581666346351744138608640,48603994098564172544271876794345251181544516070668273435548455⟩
private def pick342 (s : State) : Option Offer :=
  if s.den=25482442253953914330718669468876888706218429697142457074703392826585 then some ⟨7928863,536099173,536099173,10552377241982268621235242527378,[(127,6209434853400687234430650768388),(383,27113823876025832013497743207530),(1951,4244406857875158570728524607412),(123121,43184449914285080549375101120909),(524221,1269475440585835275904723723317),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=202046793537011795042005021761007614417853177143774033628703967357175222855 then some ⟨15759487,231222989,231222989,7197407710109911432046469858343,[(383,27113823876025832013497743207530),(123121,7197407710109911432046469858343),(524221,2943326426084202756010342963189),(524287,40564901414425672137713545389419),(7928863,2943326426084202756010342963189)]⟩ else none
private def state343 : State := ⟨1048573,[383,1951,123121,262111,780287,1048573],0,79508050461597935838565516376283707993104279878804808975041679332181278720,39772205647002993471237402569365262898663496153985706038777192722691420135⟩
private def state344 : State := ⟨524287,[127,383,1951,123121,262111,524287],1,97175568889096304125193377969049197692562190608932977309122560,48610113394835220891033875920416940004727833675382056565271885⟩
private def state345 : State := ⟨524287,[127,383,1951,8191,123121,524287],1,370740633351759187390098041940274377718540893240038522880,185456212806159302322427810814566881987889991932357118035⟩
private def state346 : State := ⟨123121,[127,383,1951,8191,123121],1,707131640151518225460239490395115619122583185653760,353730328629470695101018737475022043247095563941805⟩
private def pick346 (s : State) : Option Offer :=
  if s.den=353730328629470695101018737475022043247095563941805 then some ⟨524287,7967149,7967149,865385010543693560681496401286239,[(127,97163874786863284075970099339511),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(123121,85421363883351111787510088598009)]⟩ else none
private def state347 : State := ⟨1048447,[383,1951,131071,195071,492487,1048447],0,75824930297335176953238890508713460369133966585863094998580624097280,37929816265743789116604153513572770002876514874535727382388226409045⟩
private def state348 : State := ⟨2096893,[383,1951,61561,131071,195071,524287,2096893],0,169263283530060350580085285596959924246781586964338208549780395714223800320,84670344550457494017555482643567130894159319914273958915639298636417906185⟩
private def state349 : State := ⟨524287,[383,1951,8191,61561,131071,195071,524287],0,76990898661783955987119298686449054737547398536239703769743360,38513108734657121830451477398054103537680766454291130262671235⟩
private def state350 : State := ⟨3145327,[127,383,1951,61561,131071,1048573,3145327],0,255892552222795634198043217097422153784125467944557261702118027399780106240,128004812465491560818987212418921738559671331296936112302716994723133451505⟩
private def pick350 (s : State) : Option Offer :=
  if s.den=83408470824569240884976418707917162318115622135431100761009549323872757978487504157096852838146691712917805 then some ⟨2147483647,16457287747,16457287747,41353395790623951039479216008,[(127,159704012702132058033561455671),(1048573,41353395790623951039479216008),(3995647,41353395790623951039479216008),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(1610407423,41353395790623951039479216008)]⟩ else 
  if s.den=111225154639264417043285492767354459757574420897765017375229887239029205960984739663600314429264600246050605 then some ⟨2147483647,15240086763,15240086763,44656224365740307231002160855,[(127,159704012702132058033561455671),(3145327,44656224365740307231002160855),(3995647,44656224365740307231002160855),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(2147477503,44656224365740307231002160855)]⟩ else 
  if s.den=111225472857894949370020798243598865669658497588202875651720876589536593602494027358448167352421324650489645 then some ⟨2147483647,17145086729,17145086729,39694446846438984083995251913,[(127,159704012702132058033561455671),(1048573,39694446846438984083995251913),(3145327,39694446846438984083995251913),(3995647,39694446846438984083995251913),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(2147483647,39694446846438984083995251913)]⟩ else 
  if s.den=179117814655394304466274669860760434065752627888687108090794186741185608593365673143984469262021720667367520725640915 then some ⟨2147483647,129838100077,129838100077,5241641193442221928938409653,[(127,161053302586516736003600123886),(3995647,6590931077826899898977077868),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(1610407423,5241641193442221928938409653),(2147477503,5241641193442221928938409653)]⟩ else 
  if s.den=179118327117039050619690667155876975508797910391069508179477262383856654467590692971210010465085558240641404892634835 then some ⟨2147483647,146067730993,146067730993,4659240813937827326312845965,[(127,161344502776268933304912905730),(1048573,4659240813937827326312845965),(3995647,6299730888074702597664296024),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(1610407423,4659240813937827326312845965),(2147483647,4659240813937827326312845965)]⟩ else 
  if s.den=238854200722866519709443686870230477781910653263445433661977045711469199956609648444133956380903867264385850571956435 then some ⟨2147483647,44061913801,44061913801,15445646253940773690878775247,[(127,159704012702132058033561455671),(3145327,15445646253940773690878775247),(3995647,15445646253940773690878775247),(200800771,105914174697956164147811828989),(504307711,168687866389587254324652722669),(2147477503,15445646253940773690878775247),(2147483647,15445646253940773690878775247)]⟩ else none
private def state351 : State := ⟨1568767,[127,1951,61561,131071,196583,524287,1568767],0,121717028641013680819834592368927098666865402940553068548213765570560,60886396146522813285110745006469579605460180535732071675542812216885⟩
private def state352 : State := ⟨196583,[127,383,1951,61561,131071,196583],0,147986705598557179248824404811461189449126969503215779840,74027440627442993532250512103257352939487161720333696565⟩
private def state353 : State := ⟨1568767,[127,61561,131071,249727,262111,1568767],1,77301407187050029713378023994719000487973437870123384354676125204480,38668379181808444327039065149871992182597143349887866396246306316445⟩
private def state354 : State := ⟨262111,[127,383,61561,131071,249727,262111],1,49275232020955316345933894619675439891668773120132093690511360,24648898900734426672054591376458066865632145085846315224788835⟩
private def state355 : State := ⟨524287,[127,383,8191,131071,249727,492487,524287],1,48540846331353166432726891268753766376483470802707200208680591032320,24281534919501857797179518156677821093748226743959704597329288442965⟩
private def pick355 (s : State) : Option Offer :=
  if s.den=101843337748353976604833934798527241356696468733614614161144911966963253515 then some ⟨16777183,115937835,115937835,9401145407188400404112605774823,[(127,9401145407188400404112605774823),(383,27113823876025832013497743207530),(8191,8457190430836297868069306994513),(249727,5870083168638408047957331744754),(492487,5870083168638408047957331744754),(524287,5870083168638408047957331744754),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1708644314734942614277017608724959658726464931397630633255919677588632458496548245 then some ⟨16777183,280300737,280300737,11264966293002081707630513466508,[(127,10312538512765677500570987180162),(383,27113823876025832013497743207530),(8191,5681976439445339468093017897491),(249727,5322724481440967050149101218232),(492487,2427980536640104970279650798291),(4194271,20282570392060316055143472046468),(16777183,3380408316876509177339177084637)]⟩ else none
private def state356 : State := ⟨1048447,[127,383,131071,249727,492487,1048447],1,97069841870144967346305167573818872165472682945550458229810234654720,48557188032026283890082100591497388820010885421580776189293460414165⟩
private def state357 : State := ⟨25100287,[61561,249727,780287,1048447,4194271,16777183,25100287],0,142418982346299342807664459412168074772159625631597011847893057099198454269255461775614819696640,71242054425737338482745054906136061587152669566360265387265642186443413068846703421198395439805⟩
private def state358 : State := ⟨780287,[383,8191,61561,131071,249727,524287,780287],0,76907132564039935043005312889478198165992946966632274972041879224320,38471200331650066123548062555802827257932742592929531177749419763965⟩
private def state359 : State := ⟨786431,[127,383,8191,61561,131071,249727,524287,786431],0,77512700536985131381926614565773302088559820564794733830089453076480,38774123557126920160925436901835572351305743515014557635393969058045⟩
private def pick359 (s : State) : Option Offer :=
  if s.den=40652613521099048061961791543418800325009452871086467909155900677000106115 then some ⟨4194271,102937975,102937975,6611405886329869291937685920707,[(127,8456197108450783531024191050402),(383,27113823876025832013497743207530),(61561,6611405886329869291937685920707),(131071,11986073698025580751178505825042),(249727,6611405886329869291937685920707),(524287,40564901414425672137713545389419),(786431,6611405886329869291937685920707),(1048447,6611405886329869291937685920707)]⟩ else none
private def state360 : State := ⟨1568767,[127,61561,131071,249727,1048447,1048573,1568767],1,169987267865616156682723048831820195362612203259117977209552583126233721643991040,85032502918295148084661247505455417781554343983026964147555764891681902863761015⟩
private def pick360 (s : State) : Option Offer :=
  if s.den=286463929393265022451963480124057160714365845679004302061798116607026095595106731556160984791895 then some ⟨127860223,1169279507,1169279507,1633937834019777273213947531442,[(127,582037681980752380471463453831),(61561,1964736678096221995416433184077),(249727,755537386264552424809870123372),(1048447,845204384763416830714381079977),(1048573,582037681980752380471463453831),(50200543,582037681980752380471463453831),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=36627341893679120468808057356518016233685656332101076479580866970354359949609664405571880539391303292585 then some ⟨127860223,1515837087,1515837087,1547404165554431095536044640003,[(127,448969575740349283937759476962),(61561,2051270346561568173094336075515),(1048447,844772017410309141731780193312),(1048573,448969575740349283937759476962),(50200543,448969575740349283937759476962),(67108351,1267660295320767004035539524237),(127860223,448969575740349283937759476962)]⟩ else none
private def state361 : State := ⟨504307711,[127,131071,2096893,6291437,50200573,127860223,504307711],0,116145537450397507954475705804080273119568711081155191577627250666414526104240725998828781371131516103980214788250664960,58099322408019197304954606116442097885355490110280999566521802964562858841666151536018576932673227719313604236653084035⟩
private def pick361 (s : State) : Option Offer :=
  if s.den=58099322408019197304954606116442097885355490110280999566521802964562858841666151536018576932673227719313604236653084035 then some ⟨4261412863,33732823865,33732823865,20175148590154265963548593499,[(127,39926307779718119728967442202),(131071,39926307779718119728967442202),(2096893,20175148590154265963548593499),(6291437,105637869074868253387700709320),(50200573,20175148590154265963548593499),(127860223,41583784691110777488741233772),(504307711,20175148590154265963548593499)]⟩ else 
  if s.den=234399490295814033087333013650961504672370443225036097555195821910691872699891287616803149155132115724197126230657748649598867045 then some ⟨4261412863,87875043953,87875043953,7744687265315932341343670166,[(127,38846853475870351880560854276),(131071,41005762083565887577374030127),(2096893,7744687265315932341343670166),(6291437,105637869074868253387700709320),(50200573,7744687265315932341343670166),(127860223,41583784691110777488741233772),(4034461687,7744687265315932341343670166)]⟩ else none
private def state362 : State := ⟨127860223,[127,61561,2096893,6291437,25100287,67108351,127860223],0,307875272553043959423825793453997654646745402067045371076658210408639133729990640422517661892013117673402531840,154008025098662699325222208421298928979724225408817245984496107866370726426454699522058959266720646435461876095⟩
private def state363 : State := ⟨25100287,[127,61561,131071,249727,2096893,6291437,25100287],0,35880854279950890640174242500543986695650248252862286826603196975432887472820452017026713518080,17948630905777638018495905792150420366896534726567325475169667483157486452586629239919795654015⟩
private def pick363 (s : State) : Option Offer :=
  if s.den=131769624941425085874533089147790005231146182128454654475020909517238477124129216033921521953658053153898131728334655321743102095 then some ⟨2147483647,101850090301,101850090301,6682023863018557412744195255,[(61561,6682023863018557412744195255),(131071,9903595873011468038156846017),(6291437,105637869074868253387700709320),(50200573,6682023863018557412744195255),(127860223,41583784691110777488741233772),(532610821,39930934739785051020766772318),(2147483647,6682023863018557412744195255)]⟩ else none
private def state364 : State := ⟨1048573,[127,383,61561,131071,249727,1048447,1048573],1,108357174461498549615190422568423243821018916282788772597065074712279777280,54203398540570491401630227755591122060544583091706393714016016968537649545⟩
private def pick364 (s : State) : Option Offer :=
  if s.den=113658726975932479426638613169104734710901512472917495034164187869207817567363685 then some ⟨12581357,348466057,348466057,7693073278149461608732462483943,[(127,8997030804360579689421579332020),(383,27113823876025832013497743207530),(61561,1953030202427655462944413018866),(131071,11445240002115784592781117543424),(249727,5322724481440967050149101218232),(1048573,1953030202427655462944413018866),(2096893,1953030202427655462944413018866)]⟩ else 
  if s.den=160167085839292340445945004011145607536998823281426698858176206972790051157058215 then some ⟨4194271,195622557,195622557,3478968603001528739483500437343,[(127,6889978466786613254797098308720),(383,27113823876025832013497743207530),(131071,13552292339689751027405598566724),(249727,5322724481440967050149101218232),(1048447,3478968603001528739483500437343),(1048573,3478968603001528739483500437343),(2954927,57578820813468366042839747017696)]⟩ else none
private def state365 : State := ⟨1498361,[127,383,61561,131071,524287,1048447,1498361],0,154837210001850026606148876417370436858199369276094916416088534978018672640,77454081347362312463736973668113969405811175822639228543674835420132924565⟩
private def state366 : State := ⟨2096893,[127,61561,131071,249727,524287,1568767,2096893],1,339933359079858288734092076245597141198131322482557198350185637105154937575178240,170044489169426132422530026298080274199523383701088393399659013259938545377098615⟩
private def pick366 (s : State) : Option Offer :=
  if s.den=713212669633138113861977435931275449747109142079347716872781209204775702657348785034665 then some ⟨12581357,260255149,260255149,6814038144990510584000630525064,[(127,6814038144990510584000630525064),(61561,2614990467842297817234537076781),(249727,5322724481440967050149101218232),(524287,40564901414425672137713545389419),(1568767,13556920039665645979016505735407),(2096893,2614990467842297817234537076781),(4194271,20282570392060316055143472046468)]⟩ else none
private def state367 : State := ⟨1048447,[127,383,61561,131071,249727,524287,1048447],1,103337651383210483585507958969441588119692950886431260547243279646720,51692536943608591296581380367023680812441845338098915110360477495165⟩
private def pick367 (s : State) : Option Offer :=
  if s.den=1343406238301188071510830734471145792137950362212553368967945373769234215614027878783865 then some ⟨4194271,59365207,59365207,11464033703139903595834327923148,[(127,11464033703139903595834327923148),(383,27113823876025832013497743207530),(249727,11464033703139903595834327923148),(524287,40564901414425672137713545389419),(2096893,11464033703139903595834327923148),(2954927,57578820813468366042839747017696),(4194271,20282570392060316055143472046468)]⟩ else none
private def state368 : State := ⟨249727,[127,383,8191,61561,131071,249727],1,187993041222665564132637554250379379393804072763292385280,94039925454232850479585333604686819193517803853506015485⟩
private def state369 : State := ⟨524221,[127,383,1951,131071,492487,524221],1,50941571074179842741117122985690908512790336685396063230942846648320,25482451669124837656191295429389405215459263347264761843494431218335⟩
private def pick369 (s : State) : Option Offer :=
  if s.den=427055982197928976935047940898526649942697496907828502790080132599419649827808895 then some ⟨5909843,126897053,126897053,7822396182858724527924725897743,[(127,6814038144990510584000630525064),(383,27113823876025832013497743207530),(492487,5363124814583967737428458759114),(524221,5363124814583967737428458759114),(3995647,6371482852452181681352554131793),(4194271,20282570392060316055143472046468)]⟩ else none
private def state370 : State := ⟨16777183,[127,1951,131071,262111,492487,1568767,16777183],1,1340925960670834984821260072928713870671164767405761378139065424120204271927951360,670769598466920737783368401597782226127131062206596979390083390456996426797511445⟩
private def state371 : State := ⟨524287,[127,383,1951,131071,262111,492487,524287],1,50947984661726523097189385748636865759838045789976252807445248737280,25485659937794277146950552737849653280195739587974156305527945008245⟩
private def pick371 (s : State) : Option Offer :=
  if s.den=39981062283633714776990177766898187027412829806207453264954157706749483915 then some ⟨49938431,295892201,295892201,3908206646932373924898198318306,[(127,2300042824859303834529755702698),(1951,3188730946541743768016115378874),(131071,10141282475904666512092000695347),(262111,3380827263252664881329542180393),(492487,2300042824859303834529755702698),(524287,2300042824859303834529755702698),(1568767,13556920039665645979016505735407)]⟩ else 
  if s.den=427109749015406840875023091005255115148967787557756522997557790474154850624588565 then some ⟨16777183,140877479,140877479,8088509582002724264530979328697,[(127,6814038144990510584000630525064),(383,27113823876025832013497743207530),(262111,4830898016295968264215951897206),(492487,4830898016295968264215951897206),(524287,4830898016295968264215951897206),(3995647,6105369453308181944746300700839),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=7165698420315550388812142527020819028540304832961604255773735603860552699266386654712395 then some ⟨16777183,1069852813,1069852813,11743515403370205187960528003958,[(127,5145160960905056985176258710557),(383,27113823876025832013497743207530),(262111,1823527010150259273311284370175),(492487,1799340909631139812688235895103),(3995647,2932485550048241676420318025660),(4194271,20282570392060316055143472046468),(16777183,2798802518045480261741021317803)]⟩ else none
private def state372 : State := ⟨3995647,[127,61561,131071,524221,524287,1568767,3995647],1,339932386403054177916028595424698481760483454355730141120211160038682988621332480,170043911127916276266076297080230212469169004492772691352037164910754775461291415⟩
private def pick372 (s : State) : Option Offer :=
  if s.den=51659043766992746400934821230688051824027786503495561596477695926939240673991833772760548733151255 then some ⟨602406527,17196393285,2147483646,39576015886745109814854366124,[(127,219788422745678226262924038685),(131071,39926307779718119728967442202),(524221,99660425930291278044216949138),(524287,39576015886745109814854366124),(3995647,39576015886745109814854366124),(504307711,168687866389587254324652722669),(602406527,39576015886745109814854366124)]⟩ else none
private def state373 : State := ⟨2954927,[127,383,1951,131071,524221,524287,2954927],0,160248326492037608346328885055531490254122920240677587195347379101326376960,80160844468800188793651158912342419176095724160635674868651607920126399545⟩
private def pick373 (s : State) : Option Offer :=
  if s.den=80160844468800188793651158912342419176095724160635674868651607920126399545 then some ⟨7928863,64617187,64617187,10532255665073704414380483862035,[(127,10532255665073704414380483862035),(383,27113823876025832013497743207530),(1951,10532255665073704414380483862035),(131071,10532255665073704414380483862035),(524221,10532255665073704414380483862035),(524287,40564901414425672137713545389419),(2954927,57578820813468366042839747017696)]⟩ else 
  if s.den=320294437719228067952785872154624250153709351955271452381903191231229287962780615 then some ⟨11819707,234638429,234638429,2900482826885432850075676286017,[(127,6600735578728565310093186233057),(383,27113823876025832013497743207530),(131071,13841535227747798972109510642387),(524221,2900482826885432850075676286017),(524287,40564901414425672137713545389419),(2954927,2900482826885432850075676286017),(3995647,2900482826885432850075676286017)]⟩ else 
  if s.den=336216305290999036651736039942429350820142189070953552667014248202756473946006695 then some ⟨11819707,225912825,225912825,3012510395732853709950947737755,[(127,3012510395732853709950947737755),(383,27113823876025832013497743207530),(1951,3012510395732853709950947737755),(524221,3012510395732853709950947737755),(524287,40564901414425672137713545389419),(2954927,3012510395732853709950947737755),(4194271,20282570392060316055143472046468)]⟩ else none
private def state374 : State := ⟨524287,[127,383,1951,61561,131071,524221,524287],1,54230873473748804825812637416387637957379306785369250010608508600320,27127859493246428352934322544124582155869070254742562123751824637335⟩
private def pick374 (s : State) : Option Offer :=
  if s.den=178496810446567609193402744694662529868948370474895857649537176759457565402751095 then some ⟨255721471,2032339579,2032339579,1102843302440267011211501546269,[(127,492287694167902272370023670093),(1951,671391068175654956051884010421),(61561,1349502933123661597255273402153),(524221,445119643568851000424535390654),(524287,422551007077578888311615624399),(1568767,473675448948704170919736297380),(4194271,334867627867949388061762101256)]⟩ else 
  if s.den=454631086178123665254809730591601081284393380051279896204981537543431461032011895 then some ⟨4194271,98315747,98315747,7096939517655453104638640014768,[(127,6922235294025451761321095539899),(383,27113823876025832013497743207530),(61561,6922235294025451761321095539899),(524221,6922235294025451761321095539899),(524287,40564901414425672137713545389419),(3995647,7096939517655453104638640014768),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=713991454958055047303858105602769202765942598608703326448919271023919664584482935 then some ⟨16777183,201513979,201513979,6900430988025610055919710170518,[(127,8514316816263554441096123529854),(1951,3546893728000509088217097006272),(61561,3377258179403409660859057400001),(131071,11927953990212809841106573345590),(524221,3377258179403409660859057400001),(1568767,13556920039665645979016505735407),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=45645466936204435923890073368756547986668914520893337289946249310115501786870217460260745 then some ⟨399456401,15217567777,2147483646,897529440781847701993932861342,[(127,286625264473331733960559314131),(61561,1349502933123661597255273402153),(524221,102233571353046324085234985374),(524287,349382529635267244058089590077),(1568767,232213854598516299784409783744),(4194271,170578818715701174912233313079),(255721471,1330675781431017362223729620481)]⟩ else none
private def state375 : State := ⟨780287,[383,1951,61561,131071,262111,524287,780287],0,80720953720150065086783254469210138541472094900523444937979886305280,40378993020895339637721616903915214836217185541712959938377020361245⟩
private def state376 : State := ⟨524287,[127,383,1951,61561,131071,262111,524287],1,103450205206475128525343532733055152125205174115869326374338560,51748898829399105249378263259435585670679103383387086980017635⟩
private def pick376 (s : State) : Option Offer :=
  if s.den=51748898829399105249378263259435585670679103383387086980017635 then some ⟨2334767,14269755,14269755,146124341028755435367069771904667,[(127,47692811393179275112063887212047),(383,50598901208063182977572448419572),(1951,170326583947095645341641680685311),(61561,84190981196531061461192328352171),(131071,162260592151167408613834878265715),(262111,47692811393179275112063887212047),(524287,106720081410519741152432769557018)]⟩ else 
  if s.den=54262498092239507988656313640736150373460999472028347955898031584855 then some ⟨2954927,43255929,43255929,63313050319820990594461740681095,[(127,42916923881502599422637776698822),(383,36340276649445895464557785543164),(1951,170326583947095645341641680685311),(61561,15733443936480405424346549460620),(131071,162260592151167408613834878265715),(262111,15733443936480405424346549460620),(1048573,54086597546400927143401698345461)]⟩ else none
private def state377 : State := ⟨262111,[127,383,1951,61561,131071,262111],1,197315607464742905665099206415281585932169292670954373120,98703379693563077568923630109912291685048653472977752605⟩
private def state378 : State := ⟨1048573,[383,1951,131071,492487,780287,1048447,1048573],0,166740467041641034339719349799556130785154626756395262751626607894842633030205440,83408471008506433905097678548719968227686570095236705269097573462286329338639615⟩
private def state379 : State := ⟨255721471,[127,492487,786431,1048573,2096893,33554167,50200543,255721471],0,998760012697776849414571182762574766044201810453121863136743551726353029432460863062800887883723251857022132372990234460160,499608347728282507574600917071684793092596479943902272531657591478505917424854736279068627976942196988246355594317248606245⟩
private def state380 : State := ⟨2096893,[127,1951,131071,492487,786431,1048573,1568767,2096893],0,552818363867118276705345467717474558239141011217030171705646275646936504712578263759422750720,276535650724086139318771727611218247871041686278185574186735806356200558013688336794293646845⟩
private def pick380 (s : State) : Option Offer :=
  if s.den=1953720764136706016267992283963065397401051552467810857116716615002210422232612357681411225641440944895262062661595 then some ⟨1073733343,6368153133,2147483646,106870032743899616103460496804,[(127,159704012702132058033561455671),(1951,175898196205156853999009098853),(492487,178251933323444984361017409636),(786431,106870032743899616103460496804),(1048573,316913557049165736464488099147),(2096893,106870032743899616103460496804),(33554167,106870032743899616103460496804),(50200543,106870032743899616103460496804)]⟩ else 
  if s.den=1040572820191598347560134726383233394986465333623205316681648129140668209800068320799442089327504113283681286204345558119495 then some ⟨1073733343,16349841289,2147483646,41625158422776474874853399250,[(1951,175898196205156853999009098853),(492487,178251933323444984361017409636),(786431,41625158422776474874853399250),(1048573,316913557049165736464488099147),(33554167,41625158422776474874853399250),(50200543,41625158422776474874853399250),(532610821,41625158422776474874853399250)]⟩ else 
  if s.den=2097775127365019859855643738957867497679054595146602451503627472209967349053264390436373404265711705099468519402709877062085 then some ⟨1073733343,14953477685,2147483646,45512137589542731639603153283,[(127,159704012702132058033561455671),(1951,175898196205156853999009098853),(492487,178251933323444984361017409636),(786431,45512137589542731639603153283),(1048573,316913557049165736464488099147),(2096893,45512137589542731639603153283),(50200543,45512137589542731639603153283),(1073733343,45512137589542731639603153283)]⟩ else none
private def state381 : State := ⟨786431,[127,383,1951,8191,131071,492487,524287,786431],0,152862613972236727095168641699243024406516886013240921620775782318080,76466508580484951684414122795990403603044571497991704726290187442645⟩
private def state382 : State := ⟨524287,[127,383,1951,8191,131071,492487,524287],1,194374865178727120838379722212782572945298367835033317083709440,97232317368573913902699820831058800585231980298324588840330795⟩
private def pick382 (s : State) : Option Offer :=
  if s.den=97232317368573913902699820831058800585231980298324588840330795 then some ⟨1048573,8718803,8718803,117241206076379857552632350158377,[(127,87125209142104997337638973930078),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,78057129383686834870193673932481),(131071,162260592151167408613834878265715),(492487,78057129383686834870193673932481),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=101942931448129214309543919050861106297184714047837520195878301025365 then some ⟨1568767,22014313,22014313,154203185567371852054205811168369,[(127,73179194240445313095004958133515),(383,64109244552772687078699528716649),(1951,170326583947095645341641680685311),(131071,162260592151167408613834878265715),(492487,45989703128206958161252441981974),(524287,92405337427494251788535470587885),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=101955182720117654622695659228285819706058453277355109094072182705535 then some ⟨1048573,22013617,22013617,119640383418396061534352856601715,[(127,90459646388441999235119615781973),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,30915625262394495503703422062060),(131071,162260592151167408613834878265715),(492487,45993441843032333939920176745528),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=106894605457359194636201395830918582813357867163283132064352697741070054145 then some ⟨2096893,14923557,14923557,109391341614063744582986232347199,[(127,91050141373263053822462032835667),(383,91050141373263053822462032835667),(1951,170326583947095645341641680685311),(131071,162260592151167408613834878265715),(492487,51213269496224431387349671327536),(1048447,49851491897313264344767106644702),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=159924706739087323144740285257662225142515572302683923045127414664658774955 then some ⟨1568767,80091877,80091877,128079088906207025150475307649994,[(127,43367845878588230311766929396720),(1951,170326583947095645341641680685311),(131071,162260592151167408613834878265715),(492487,34781029379154767251248569406612),(524287,88267163729716365019898792671567),(1048447,324558791698321576374343177838218),(1568767,13556920039665645979016505735407)]⟩ else 
  if s.den=167692729519525011691849755133482652404362981196142189239198388577165245630889215 then some ⟨2096893,19580157,19580157,72078716667470826695967103195398,[(127,42916923881502599422637776698822),(1951,170326583947095645341641680685311),(131071,162260592151167408613834878265715),(492487,43079139302600272823571526579060),(1048447,44428738434897158635581676812385),(1048573,54086597546400927143401698345461),(1568767,34757879308213765953293899270754)]⟩ else 
  if s.den=224146549921298293718288253508082359871250418149618256643816721424365609046271485 then some ⟨2334767,18153505,18153505,67715117850199450297124423625986,[(127,42916923881502599422637776698822),(383,39327050873383905926889228917417),(1951,170326583947095645341641680685311),(131071,162260592151167408613834878265715),(492487,49280349138975242508480122164962),(1048573,54086597546400927143401698345461),(2096893,37489439854280312640823312900927)]⟩ else 
  if s.den=351633710680385360341557908591113839448141904729322183620350426618737763406692178708995 then some ⟨3995647,25542955,25542955,71400917755739434551166465904964,[(127,42916923881502599422637776698822),(1951,42916923881502599422637776698822),(131071,162260592151167408613834878265715),(492487,43756938214331664968372163869494),(1048573,53885284422756974121981713138177),(1568767,26643931128637110582027381517274),(2096893,27046557375925016624867351931841)]⟩ else none
private def state383 : State := ⟨524287,[127,383,1951,8191,61561,131071,524287],1,394679393566395771751554803797823648383916700173472890880,197431236496747962692821984805809697687922686889856156285⟩
private def pick383 (s : State) : Option Offer :=
  if s.den=155266044749373997048478686332817726362410726573476466843368835 then some ⟨1048447,14962433,14962433,45484897666166787642541103767251,[(127,45484897666166787642541103767251),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,45484897666166787642541103767251),(61561,45484897666166787642541103767251),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083),(786431,45484897666166787642541103767251)]⟩ else 
  if s.den=206996187611305911241401131503696760111809477301609017488539395 then some ⟨1048573,7061527,7061527,121056011308487586889581646005002,[(127,96376425926273018134285858407614),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,109259310916798909938680454251836),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=161516434242663055564819164697625033857363481615240595429079938906365 then some ⟨1048573,16427385,16427385,41428671321812749072767772525179,[(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,41428671321812749072767772525179),(131071,162260592151167408613834878265715),(524287,41428671321812749072767772525179),(780287,41428671321812749072767772525179),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=162788218819346919083486333249583746751490439043781681232529524949245 then some ⟨1048573,18211049,18211049,37370979224858322380371894824046,[(127,42916923881502599422637776698822),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,37370979224858322380371894824046),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,37370979224858322380371894824046),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=217050613432149873268129708664225822840720399042580072295010219033335 then some ⟨1048573,16982157,16982157,153279404525136425261852219684285,[(127,69242640379869442634671672335937),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,103361634198516914778443776209668),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=169361772003131928162769125984482774626917198007737676870856638778863867145 then some ⟨1048573,62987473,62987473,10804763255733039598631766269835,[(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,10804763255733039598631766269835),(131071,162260592151167408613834878265715),(780287,10804763255733039598631766269835),(1048447,324558791698321576374343177838218),(1048573,10804763255733039598631766269835)]⟩ else none
private def state384 : State := ⟨131071,[127,383,1951,8191,61561,131071],1,752791201718131583693608863444945618408044243189760,376570917258577768841916707463297197313537598471555⟩
private def pick384 (s : State) : Option Offer :=
  if s.den=376570917258577768841916707463297197313537598471555 then some ⟨524287,8445137,8445137,865385010543693560681496401286239,[(127,85640182084425271996528394627288),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(61561,115157661112643248414131050128419),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=144709125388522762451473973409228873369450141260490529905290795 then some ⟨780287,12275693,12275693,55440025572639925658514693619622,[(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(492487,55440025572639925658514693619622),(780287,55440025572639925658514693619622)]⟩ else 
  if s.den=145848568781001534816644553071104955116271377123582512490849835 then some ⟨786431,13783685,13783685,49374658071617055012991751832949,[(127,49374658071617055012991751832949),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(492487,49374658071617055012991751832949),(786431,49374658071617055012991751832949)]⟩ else none
private def state385 : State := ⟨249727,[383,8191,61561,195071,249727],0,279786518382170234119276985036697435738434967667243745280,139958208133627243065996220457613526309394995960260255485⟩
private def state386 : State := ⟨195071,[383,1951,8191,61561,195071],0,1120365030682063021044003816298922971146347096309760,560444838297930312164868918689663217471058379591555⟩
private def pick386 (s : State) : Option Offer :=
  if s.den=144709397055070015174321983881525824087416649211301324241610795 then some ⟨524287,9025693,9025693,75403044823469724366511160402148,[(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(195071,75403044823469724366511160402148),(492487,75403044823469724366511160402148),(524287,649039583206376793321535588270083)]⟩ else none
private def state387 : State := ⟨492487,[127,383,249727,262111,492487],1,185146030178346571629152617595327133494325033084011951884861440,92615927801924114323077946633639050411262432093241023919177995⟩
private def state388 : State := ⟨249727,[127,383,8191,61561,249727],1,1434273080617260468541241106036219630384857732874240,717473166865537384162670107076979798685581126668035⟩
private def pick388 (s : State) : Option Offer :=
  if s.den=376161854236431998530493822429068507713467272157404066045 then some ⟨524287,7028981,7028981,865385010543693560681496401286239,[(127,96822673705033052006649216275238),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(61561,109482434806178926874862133185648),(249727,215098103934053309023217304219585),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=98596159775765427566826266290705575625284620172449337155120995 then some ⟨786431,5600349,5600349,227103210791090567996592679617561,[(127,121521843342598278594199971263137),(383,433821700522497891289554474576538),(61561,121521843342598278594199971263137),(249727,227103210791090567996592679617561),(262111,121521843342598278594199971263137),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=185254823107337685660287311126624662158282356462983456274303915 then some ⟨786431,8766781,8766781,247051235459894026663879414654565,[(127,86982814613122218407212015160456),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(249727,207155186122287109329305944580557),(492487,77629945796738498078912797623614),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=144551930157955200730808605137060577761499665077431972145907778923605 then some ⟨780287,9233541,9233541,73705714182877070338102058014747,[(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(249727,73705714182877070338102058014747),(492487,73705714182877070338102058014747),(524287,649039583206376793321535588270083),(780287,73705714182877070338102058014747)]⟩ else 
  if s.den=145690135791126683471505410376622559685800151875540542501257102177365 then some ⟨786431,10372749,10372749,65610836032172081569384279409782,[(127,65610836032172081569384279409782),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(249727,65610836032172081569384279409782),(492487,65610836032172081569384279409782),(524287,649039583206376793321535588270083),(786431,65610836032172081569384279409782)]⟩ else none
private def state389 : State := ⟨61561,[127,383,1951,8191,61561],1,5743341077561428708599921138343396136535982080,2873030016239883489421128300411969064961262205⟩
private def pick389 (s : State) : Option Offer :=
  if s.den=2873030016239883489421128300411969064961262205 then some ⟨492487,3961637,524286,865385010543693560681496401286239,[(127,171788766573483872178785995502248),(383,433821700522497891289554474576538),(1951,171788766573483872178785995502248),(8191,649117583396643152748686355676436),(61561,171788766573483872178785995502248)]⟩ else 
  if s.den=394815777932564070231998407423729014585065372076104454685 then some ⟨524287,3450755,3450755,865385010543693560681496401286239,[(127,197221980071571852225599677422343),(383,433821700522497891289554474576538),(1951,197221980071571852225599677422343),(61561,197221980071571852225599677422343),(262111,197221980071571852225599677422343),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=741829370101501582369096297663547242221635451765261490645 then some ⟨524287,2946681,2946681,865385010543693560681496401286239,[(127,230959759078731945170430465619976),(383,433821700522497891289554474576538),(1951,230959759078731945170430465619976),(8191,649117583396643152748686355676436),(492487,230959759078731945170430465619976),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=194441638026674681256346199676890031205955089897644454574451595 then some ⟨524287,8569377,8569377,865385010543693560681496401286239,[(127,87578908581215790299885570538795),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(262111,79418227701019213756933463758630),(492487,79418227701019213756933463758630),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=206970721923586669461088437138074647754797554415107553339425385 then some ⟨524287,8445817,8445817,865385010543693560681496401286239,[(127,81039180722638748748765643795778),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(61561,101361145313312564196574594573899),(524221,80580094719300326650074139051739),(524287,649039583206376793321535588270083)]⟩ else none
private def state390 : State := ⟨195071,[1951,8191,30781,98047,131071,195071],0,233881295065905794976211508863380901542860354761921658880,116995223247308070106237408881826042240976220476706665435⟩
private def state391 : State := ⟨249727,[127,8191,98047,131071,246247,249727],1,73729366823199652928307387676564789563214806905181167167733760,36881779610691625512044285314733355404810269125854683319399965⟩
private def pick391 (s : State) : Option Offer :=
  if s.den=36881779610691625512044285314733355404810269125854683319399965 then some ⟨524287,11068249,11068249,865385010543693560681496401286239,[(127,61488021623101985411310245628151),(8191,649117583396643152748686355676436),(98047,61488021623101985411310245628151),(131071,162260592151167408613834878265715),(246247,61488021623101985411310245628151),(249727,227103210791090567996592679617561)]⟩ else 
  if s.den=21258181452905673876801704362233666908380409166273241265856397524152910083224105 then some ⟨1498361,14868257,14868257,63816557445899441730083412249870,[(127,45773000415709583640284749911408),(98047,45773000415709583640284749911408),(131071,162260592151167408613834878265715),(246247,51339661742272614388174111594513),(249727,45773000415709583640284749911408),(1048447,324558791698321576374343177838218),(1048573,54086597546400927143401698345461)]⟩ else none
private def state392 : State := ⟨262111,[127,1951,98047,131071,246247,262111],1,77385602722812449658606587962422115749909339231206937502679040,38710752684082989242602680799953847675702765223011115736509245⟩
private def pick392 (s : State) : Option Offer :=
  if s.den=11156135752545334482747100301377082299271518597044219994704978818222798857178395 then some ⟨1048573,41543501,41543501,81372959278979790160992323182532,[(127,42916923881502599422637776698822),(1951,170326583947095645341641680685311),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(246247,33783259909192265957265200661852),(524221,16381978347031390708422701660690),(1048573,44201517375982939374653572509551)]⟩ else none
private def state393 : State := ⟨262111,[127,30781,98047,131071,249727,262111],1,78479223371408122820670649096357128269035116904628042009149440,39257818919775642564528459912730203894911306334074717253535045⟩
private def state394 : State := ⟨131071,[127,1951,8191,30781,98047,131071],1,1198948568046187023131005520338033657023357297623040,599757130723213958539390318816359388330280874536485⟩
private def pick394 (s : State) : Option Offer :=
  if s.den=599757130723213958539390318816359388330280874536485 then some ⟨262111,4941553,524286,865385010543693560681496401286239,[(127,137722844183170134353865923296490),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(30781,137722844183170134353865923296490),(98047,137722844183170134353865923296490),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=77431105113786976437602510801017137534674911279865510551435165 then some ⟨524287,9300065,9300065,865385010543693560681496401286239,[(127,73178492176331770468996637643236),(1951,170326583947095645341641680685311),(8191,649117583396643152748686355676436),(98047,73178492176331770468996637643236),(131071,162260592151167408613834878265715),(246247,73178492176331770468996637643236),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=78525373250235252672451490636659966233585633811526533738393765 then some ⟨524287,9239281,9239281,865385010543693560681496401286239,[(127,73659923736693031300460416223247),(8191,649117583396643152748686355676436),(30781,73659923736693031300460416223247),(98047,73659923736693031300460416223247),(131071,162260592151167408613834878265715),(249727,209846609500456236104229362648795),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=43206010944174600164392253577488716990245362019245041317514256594545 then some ⟨524287,11526881,11526881,865385010543693560681496401286239,[(127,59041533771527347851231327439187),(1951,170326583947095645341641680685311),(30781,59041533771527347851231327439187),(98047,59041533771527347851231327439187),(131071,162260592151167408613834878265715),(524221,59041533771527347851231327439187),(524287,649039583206376793321535588270083)]⟩ else none
private def state395 : State := ⟨98047,[127,1951,8191,30781,98047],1,9147251648301597771690410769180554634272440320,4575818683943923206043978597983988741447619035⟩
private def pick395 (s : State) : Option Offer :=
  if s.den=4575818683943923206043978597983988741447619035 then some ⟨249727,2882937,524286,865385010543693560681496401286239,[(127,236066460641310207932656598067713),(1951,236066460641310207932656598067713),(8191,2596485192636209709384415760037910),(30781,236066460641310207932656598067713),(98047,236066460641310207932656598067713)]⟩ else 
  if s.den=1126781623465139257718711597817763275615251844511645 then some ⟨262111,1764181,524286,865385010543693560681496401286239,[(127,385768089465807038465298750447679),(1951,385768089465807038465298750447679),(8191,649117583396643152748686355676436),(98047,385768089465807038465298750447679),(246247,385768089465807038465298750447679)]⟩ else 
  if s.den=1142705472485264110475744643338747556435489558753445 then some ⟨262111,1758695,524286,865385010543693560681496401286239,[(127,386971438391464652442151262648462),(8191,649117583396643152748686355676436),(30781,386971438391464652442151262648462),(98047,386971438391464652442151262648462),(249727,386971438391464652442151262648462)]⟩ else 
  if s.den=281387794483078831412320691188236569529569997374359570915 then some ⟨262111,4527949,524286,865385010543693560681496401286239,[(127,150303091718099503092183506232853),(8191,649117583396643152748686355676436),(98047,150303091718099503092183506232853),(246247,150303091718099503092183506232853),(249727,227103210791090567996592679617561)]⟩ else 
  if s.den=154824404199271148490103988919231607162565169167642805063733495 then some ⟨524221,5154613,524286,865385010543693560681496401286239,[(127,132030228814826045510448449740754),(1951,170326583947095645341641680685311),(98047,132030228814826045510448449740754),(246247,132030228814826045510448449740754),(524221,132030228814826045510448449740754)]⟩ else 
  if s.den=157012406191634359399254402452955575344617038992263600288129295 then some ⟨524221,5131229,524286,865385010543693560681496401286239,[(127,132631916026721264423542432985068),(30781,132631916026721264423542432985068),(98047,132631916026721264423542432985068),(249727,227103210791090567996592679617561),(524221,132631916026721264423542432985068)]⟩ else none
private def state396 : State := ⟨195071,[383,1951,8191,30781,131071,195071],0,2385375480029228489884663724536766701440726529474560,1193256532553857538795041244319826636623009581901605⟩
private def state397 : State := ⟨30781,[127,383,1951,8191,30781],1,93293607705425891111398608530317340835840,46669645006414507389761834609768669530405⟩
private def pick397 (s : State) : Option Offer :=
  if s.den=46669645006414507389761834609768669530405 then some ⟨246247,987703,524286,865385010543693560681496401286239,[(127,689037832062752595594778202418679),(383,689037832062752595594778202418679),(1951,2725245804769535118196540267587422),(8191,2596485192636209709384415760037910),(30781,689037832062752595594778202418679)]⟩ else 
  if s.den=6117037040635755898083473424136989284019713755 then some ⟨249727,1453415,524286,865385010543693560681496401286239,[(127,468252174252967615530835456399953),(383,468252174252967615530835456399953),(1951,468252174252967615530835456399953),(8191,2596485192636209709384415760037910),(30781,468252174252967615530835456399953),(131071,468252174252967615530835456399953)]⟩ else 
  if s.den=11492260073894553201206682487151705565853640035 then some ⟨246247,6775453,524286,865385010543693560681496401286239,[(127,100445643094546877814184411708492),(383,433821700522497891289554474576538),(1951,2725245804769535118196540267587422),(8191,2596485192636209709384415760037910),(246247,100445643094546877814184411708492)]⟩ else 
  if s.den=1506302020145432982635361080273461200222002453027485 then some ⟨249727,10430557,524286,865385010543693560681496401286239,[(127,97163874786863284075970099339511),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(8191,2596485192636209709384415760037910),(131071,162260592151167408613834878265715),(246247,65247209122377350215021998812100)]⟩ else 
  if s.den=1527589309046845413160691567789457922930391056894885 then some ⟨249727,10402129,524286,865385010543693560681496401286239,[(127,97163874786863284075970099339511),(383,433821700522497891289554474576538),(8191,2596485192636209709384415760037910),(30781,65425523356024226091288544380054),(131071,162260592151167408613834878265715),(249727,211234035075671039004251902137833)]⟩ else 
  if s.den=376164284584858542454580816493450645147840006587194746595 then some ⟨262111,4310317,524286,865385010543693560681496401286239,[(127,157892037602310207561705836221220),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(246247,157892037602310207561705836221220),(249727,227103210791090567996592679617561)]⟩ else 
  if s.den=51693018802215341161847736098859856794049486946680337335813818286915 then some ⟨524287,3642433,3642433,865385010543693560681496401286239,[(127,186843446081747262592544383071298),(383,433821700522497891289554474576538),(131071,186843446081747262592544383071298),(246247,186843446081747262592544383071298),(249727,227103210791090567996592679617561),(262111,186843446081747262592544383071298),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=27098566009516128359204982065480412988433416096675713118517655636184868215 then some ⟨524287,8816301,8816301,865385010543693560681496401286239,[(127,86837468890622707163782835442177),(383,433821700522497891289554474576538),(131071,162260592151167408613834878265715),(246247,77193908629239964348625258468777),(249727,206791821816038331220732995284860),(524221,77193908629239964348625258468777),(524287,649039583206376793321535588270083)]⟩ else none
private def state398 : State := ⟨48767,[383,1951,8191,15391,48767],0,147805297270424594169342061620639207260160,73939721842299349659741898847165092329335⟩
private def pick398 (s : State) : Option Offer :=
  if s.den=950208115200252594655483826962002478499815061515895 then some ⟨249727,1205199,524286,564690755503345859834557790757823,[(1951,564690755503345859834557790757823),(8191,2596485192636209709384415760037910),(15391,1381829270150609991526566394313895),(48767,564690755503345859834557790757823),(98047,564690755503345859834557790757823),(131071,564690755503345859834557790757823)]⟩ else 
  if s.den=237292621984613479705530009655739992948323315867179910665 then some ⟨249727,2838469,524286,239764723110196703549254621017012,[(8191,2596485192636209709384415760037910),(15391,1381829270150609991526566394313895),(48767,239764723110196703549254621017012),(98047,239764723110196703549254621017012),(131071,239764723110196703549254621017012),(249727,239764723110196703549254621017012)]⟩ else none
private def state399 : State := ⟨15391,[127,383,1951,8191,15391],1,3030784474869270713774238468270981120,1516183522511110990213502959935306505⟩
private def pick399 (s : State) : Option Offer :=
  if s.den=1516183522511110990213502959935306505 then some ⟨123127,493191,131070,1744411580052998736163298341271176,[(127,1744411580052998736163298341271176),(383,1379921235062839603574982541983809),(1951,2725245804769535118196540267587422),(8191,2596485192636209709384415760037910),(15391,1381829270150609991526566394313895)]⟩ else 
  if s.den=7306620995843372116072741866256609109696007785 then some ⟨131071,6387613,524286,106544453122297316216049597065999,[(127,106544453122297316216049597065999),(1951,2725245804769535118196540267587422),(8191,2596485192636209709384415760037910),(15391,1381829270150609991526566394313895),(36767,106544453122297316216049597065999),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=2399086976854461033529759000191737838502403860792495 then some ⟨131071,1849237,524286,1993121492905510761674069757278638,[(127,1495701667200486710652526925263714),(1951,2725245804769535118196540267587422),(8191,2596544622188165591130079326300622),(98047,368024614390625391405617135534027),(123127,368024614390625391405617135534027),(131071,368024614390625391405617135534027)]⟩ else none
private def state400 : State := ⟨3145721,[37,127,383,16381,405781,3145721],0,33694360088438555938694324420713346258705440464009764536320,16854884234552832868473970777645980150798644882016440619095⟩
private def state401 : State := ⟨405781,[37,127,383,16381,405781],1,20429933620382012859871413383064661162847109120,10219660840492816148652751718876984228856903985⟩
private def pick401 (s : State) : Option Offer :=
  if s.den=5358035323079457100128705240434857430394699619583695 then some ⟨16777183,97558883,97558883,15292394049377793677379834580337,[(37,11332247370067651443148887118699),(127,6975938150520613555269479816242),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(405781,19648703268924831565259241882794),(524287,6975938150520613555269479816242)]⟩ else 
  if s.den=89892739135768175309508611371834602688641637747786034831185 then some ⟨19477487,116353039,116353039,6814038144990510584000630525064,[(37,11332247370067651443148887118699),(127,6814038144990510584000630525064),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(405781,11332247370067651443148887118699),(16777183,5849135868654680578878126379351)]⟩ else none
private def state402 : State := ⟨16777183,[127,16381,499423,1568767,15761407,16777183],1,5468727762176615260971335997410510860779952594240484638795372171697848320,2735614354879427259587418228249013874131724686344188900332383200873630995⟩
private def state403 : State := ⟨16777183,[13,37,127,16381,499423,1568767,16777183],1,346969494234056707431933492071933602681940128333743066532848599040,173564095824657485184375876357295631927512860136419857715265090285⟩
private def pick403 (s : State) : Option Offer :=
  if s.den=173564095824657485184375876357295631927512860136419857715265090285 then some ⟨50200543,298436347,298436347,3711311624305103989946314970980,[(13,6240741530962723849848572240983),(37,2632764868674743043041214677852),(127,5442367802133598209712180746786),(16381,5111464494705003397105042860443),(499423,10646109909806177994078685600385),(1568767,2280435143651845218862530892940),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=5822778099621110989663689815911068403750564628047472539130877529962091795 then some ⟨50200543,767576385,767576385,4697575105390503124936649627249,[(13,6240741530962723849848572240983),(37,4136898390563238538468212818031),(127,2951970799159703579294847950337),(499423,10646109909806177994078685600385),(1568767,886641052462650902068527309974),(16777183,3092831193453375186094698214569),(33548287,886641052462650902068527309974)]⟩ else 
  if s.den=8713011855701838545270124109237102734289282218331330933289046921251024755 then some ⟨50200543,2103199969,2103199969,3889186452008498374712935746631,[(13,6240741530962723849848572240983),(37,3530732311315668166141083406826),(127,5566275135261925390474711075490),(16381,4656653854148081403735374645397),(499423,10646109909806177994078685600385),(16777183,2871630181744519979965418422643),(50200543,323585366999345427874884689514)]⟩ else 
  if s.den=292306622369487865944384616142305673578421580884576151241958800070595777524844685 then some ⟨63926143,474473033,474473033,3394126394133777263405743463885,[(13,6240741530962723849848572240983),(37,2696520156223579724348350409256),(127,2196240180234709528119766768615),(499423,1907202966268716736519803173762),(16777183,3366690239619241091272610705390),(33548287,1434359144794382712424352291616),(50200543,1434359144794382712424352291616)]⟩ else 
  if s.den=18686034941438880155125561018513140838885499693913481538683085853421315769249407386099955 then some ⟨63926143,582572325,582572325,3529121125254431399689389900263,[(13,6240741530962723849848572240983),(37,2360589437736792427599080080223),(127,2067000564714733165023722682441),(16777183,3231695508498586954988964269012),(33548287,1168206426286859621982127652329),(50200543,1168206426286859621982127652329),(63926143,1168206426286859621982127652329)]⟩ else none
private def state404 : State := ⟨1568767,[13,37,127,16381,499423,524287,1568767],1,20681032897657718210155738416645701846146536172801291714560,10345246626007327045569919357576038356827416148254439241395⟩
private def pick404 (s : State) : Option Offer :=
  if s.den=10345246626007327045569919357576038356827416148254439241395 then some ⟨33548287,206572431,206572431,5905584604063932988860411036682,[(13,6240741530962723849848572240983),(37,3323179071086763350806423806285),(127,7722491685917088179140850013446),(16381,5111464494705003397105042860443),(499423,10646109909806177994078685600385),(524287,3294557412851848206824603883679),(1568767,13556920039665645979016505735407)]⟩ else 
  if s.den=281990556662515078483585087160178574737749643303044984516477806285 then some ⟨49938431,229372137,229372137,3928814765037815080899903465206,[(37,3928814765037815080899903465206),(127,3928814765037815080899903465206),(499423,10646109909806177994078685600385),(524287,2967076745864197650679555794798),(1568767,13556920039665645979016505735407),(27257983,2967076745864197650679555794798)]⟩ else 
  if s.den=347065302895075471827641733174816559117854566410074476694381740365 then some ⟨33548287,488314313,488314313,6501093612480126999610657028159,[(13,6240741530962723849848572240983),(37,4563663452145806906095465916341),(127,7126982677500894168390604021970),(499423,10646109909806177994078685600385),(524287,1481929548183985222421783387383),(1568767,13556920039665645979016505735407),(33548287,1393702203117435402567749872332)]⟩ else none
private def state405 : State := ⟨524287,[13,37,127,383,16381,499423,524287],1,13182977277492732010186170559729483165226812487761920,6594508060156369330544255047165091028066893393508685⟩
private def pick405 (s : State) : Option Offer :=
  if s.den=6594508060156369330544255047165091028066893393508685 then some ⟨5110871,48130179,48130179,38888799615750152867918749831887,[(13,29642974807146157062467508661135),(37,36299596511162648825324324185225),(127,16125417631303879734295499081791),(383,49877205860472105147120993957626),(16381,22271459778849031170228485302917),(499423,14140083165738422184691006756147),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=19760687399056786484641090386266940373970484528704334423845 then some ⟨11986147,72382011,72382011,9402401569664552797887160317549,[(13,21589594666931266377084291048132),(37,21589594666931266377084291048132),(127,9402401569664552797887160317549),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(2996537,9402401569664552797887160317549)]⟩ else 
  if s.den=81740542321996243497339761853609935566049546320922249560791396635 then some ⟨3940351,123360087,123360087,5516895702593634900133859461882,[(127,5516895702593634900133859461882),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(499423,10646109909806177994078685600385),(3145721,5516895702593634900133859461882),(3940351,5516895702593634900133859461882)]⟩ else 
  if s.den=236854503986142304152521351610082328562645201222275871941366475215 then some ⟨15761407,86970901,86970901,7825200452296992150590106165091,[(13,7825200452296992150590106165091),(37,7825200452296992150590106165091),(127,7825200452296992150590106165091),(383,27113823876025832013497743207530),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(11986147,7825200452296992150590106165091)]⟩ else none
private def state406 : State := ⟨524287,[13,37,127,383,15607,16381,524287],1,26396363165351949466157354391718225726490542080,13204253829231672010588729488159518140067424595⟩
private def state407 : State := ⟨16381,[13,37,127,383,15607,16381],1,50347067194656275684656819137035800412160,25185163525381464752299274039141764224685⟩
private def pick407 (s : State) : Option Offer :=
  if s.den=4944972281010315929477862434139365237069205739230965 then some ⟨15761407,328491961,328491961,2071785049990544295014724012877,[(13,10305853921366744301879360890801),(37,6431056933071468989843873591634),(127,5022679251203162501251232287694),(383,27113823876025832013497743207530),(393143,2076788672319960647221520430063),(499423,10646109909806177994078685600385)]⟩ else 
  if s.den=5191159963185627229258884877163497440140527507552085 then some ⟨16777183,124228783,124228783,5478317644324640344635342800256,[(13,14244459691806053222114890381529),(37,6999055406334430762587079109801),(127,6999055406334430762587079109801),(383,27113823876025832013497743207530),(15607,11961298043158179298949924631257),(393143,5478317644324640344635342800256),(524287,5478317644324640344635342800256)]⟩ else 
  if s.den=87093040684638530995059265960104517473269175710735212076555 then some ⟨16777183,312794369,312794369,2175757626384498395259632103108,[(13,16862144686587189602391192230324),(37,5663505991123898843314962457849),(127,5541930442361773835228768943185),(383,27113823876025832013497743207530),(15607,9343613048377042918673622782463),(393143,2175757626384498395259632103108),(16777183,2175757626384498395259632103108)]⟩ else none
private def state408 : State := ⟨16777183,[127,383,8191,92347,131071,499423,16777183],0,3773022402160041182145639917353502848845755775914601218122831752069120,1887373887123703717074081033418908956012575884926965539046822431944645⟩
private def state409 : State := ⟨499423,[127,383,8191,92347,131071,499423],0,428943803699768035898287971427274633931640501939061391360,214570400135154316985306908745389026499640658685914942245⟩
private def pick409 (s : State) : Option Offer :=
  if s.den=112496471375659651389275603265393776536417102020462287324804315 then some ⟨33292033,692425773,692425773,982870309539845691051059728338,[(127,3626794553461098011803676195962),(383,2050699008174296808321802400059),(8191,1338942514634958771823537454832),(92347,3626794553461098011803676195962),(131071,10141282475904666512092000695347),(499423,10646109909806177994078685600385),(524287,982870309539845691051059728338)]⟩ else 
  if s.den=1394007740078566163617569659007468209846993842493361800197316100339613611185 then some ⟨4194271,132096075,132096075,5152043570120285004128617862897,[(127,7726515950345991387119657021497),(383,27113823876025832013497743207530),(131071,12715754856130372895083039853947),(499423,10646109909806177994078685600385),(2096893,5152043570120285004128617862897),(2955103,5152043570120285004128617862897)]⟩ else none
private def state410 : State := ⟨1568767,[127,15607,92347,131071,524287,1048447,1568767],0,740638911305281879913217527305853186878409459608049455383435521556480,370488974072862698833341003032691766185396887446183625065860134307845⟩
private def state411 : State := ⟨1048447,[127,383,15607,92347,131071,524287,1048447],0,472115004452718234890829955293487110189913014294050780856975360,236165711079378071334583786523232427878325390224414221529303035⟩
private def state412 : State := ⟨131071,[127,383,8191,15607,92347,131071],0,858877033742407325035016281610965099658087120240640,429636600907756184607651046798783849561675490888315⟩
private def state413 : State := ⟨92347,[127,383,8191,15607,92347],0,6552711744250544166832094433677407071366021120,3277892141722853908245539034559771799724389765⟩
private def pick413 (s : State) : Option Offer :=
  if s.den=858286511704798554899829888117079876833297236005388585765 then some ⟨524287,4137911,4137911,164470606990309102087200332453631,[(127,164470606990309102087200332453631),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(92347,230301605102591019506856012030562),(499423,164470606990309102087200332453631),(524287,649039583206376793321535588270083)]⟩ else none
private def state414 : State := ⟨98047,[127,8191,15607,23087,98047],0,6957165083166688552752124518486620268260229120,3480215825305647797348591353498023169649011265⟩
private def state415 : State := ⟨29873,[37,127,8191,15607,29873],0,91812250358513098510770224325467433861120,45928599596710853827326549866997248195105⟩
private def pick415 (s : State) : Option Offer :=
  if s.den=6019907477740488322001518217617196318180607455 then some ⟨131071,2593093,524286,262452883040398831405872915033721,[(37,262452883040398831405872915033721),(127,262452883040398831405872915033721),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(29873,262452883040398831405872915033721),(131071,262452883040398831405872915033721)]⟩ else none
private def state416 : State := ⟨499423,[13,8191,36767,37591,131071,499423],0,278068650765971086413980897917163711433593006451421347840,139098225869818933490140677261574628499471830868062431385⟩
private def state417 : State := ⟨1048573,[13,15607,36767,37591,131071,1048447,1048573],0,320921282454201149636701328393910498426057886131843059724962664284160,160534098326751217189288848040174938120640412878453938680662853793515⟩
private def state418 : State := ⟨524287,[13,8191,15607,36767,37591,131071,524287],0,291912396626492617402874545490793249703850055596853166080,146023293974466052189717704750160039189429777543933395065⟩
private def pick418 (s : State) : Option Offer :=
  if s.den=153097684497647009020152958392191042608040081976604336255714055 then some ⟨2096893,48162081,48162081,14130716939782500821066041869403,[(13,57827749000155786395933231953270),(15607,46995306157537760002416437876048),(36767,14130716939782500821066041869403),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,14130716939782500821066041869403)]⟩ else none
private def state419 : State := ⟨37591,[13,8191,15607,36767,37591],0,4247884449818122337497691412729811413793505280,2124938860248549693191250624294886459566260345⟩
private def pick419 (s : State) : Option Offer :=
  if s.den=278517861351637656836270410576955063141809309679495 then some ⟨524287,7346047,7346047,92643667246054500730358683365835,[(13,121220192168452270814470282319017),(8191,677694108319040922832797954629618),(15607,92643667246054500730358683365835),(36767,92643667246054500730358683365835),(37591,141441147965140604052490398267773),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=452071611967962471664943732413918340916953441734287805715 then some ⟨524287,7355109,7355109,92529523878147411129698990846164,[(8191,649117583396643152748686355676436),(36767,92529523878147411129698990846164),(37591,141441147965140604052490398267773),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083)]⟩ else none
private def state420 : State := ⟨75181,[8191,15607,59747,75181],0,518967229147617369563846083161760607781712885186560,259604636901088728391336810280169655633942079365745⟩
private def pick420 (s : State) : Option Offer :=
  if s.den=136107336266961106142108802251359308243352590964428348815 then some ⟨524287,23211385,23211385,29320298372625197803868628040229,[(8191,649117583396643152748686355676436),(15607,29320298372625197803868628040229),(59747,711925031478505075502640530219715),(75181,282886176200697869276515911556511),(524287,649039583206376793321535588270083)]⟩ else none
private def state421 : State := ⟨4811581,[13,98047,131071,499423,3145327,4811581],0,399020044961071431018747286590305320140703791896368203021393141229494904179864203427840,199601252526969310523463730123596336826067897884395243628740954314411240139047800356935⟩
private def state422 : State := ⟨2405791,[13,98047,131071,196583,499423,2405791],0,26365795581932941073208854282763381799149855058454472258118902600475607040,13188932875406341114427249925750731251109869316675620930948193720643831005⟩
private def state423 : State := ⟨9623167,[13,15607,98047,131071,196583,1048573,9623167],0,116091511520549356755172831878171566026615307944988261979392035510631878707118080,58072297140124449982696664332337322329833312855861100353723401370696699050218345⟩
private def state424 : State := ⟨4811581,[13,15607,98047,131071,524287,3145327,4811581],0,418885398644338715051653459569139640237412118051521537662747819946437144235464542126080,209538491186043011448041497238433057038880187692829383301092878611196772793365451943015⟩
private def pick424 (s : State) : Option Offer :=
  if s.den=536852433968430510403057174529267629370070650478234309489374783566331125363045977495350017701362452059346912543499530505 then some ⟨68718952447,511361382199,511361382199,1330888012925915888490953651,[(13,2656307753185794853393562337),(15607,1737303662131590215464058568),(98047,3513040584768267828135944594),(131071,1330888012925915888490953651),(524287,3106624935562593501162839677),(76985287,2656307753185794853393562337),(1610407423,3301594309150952605051244772),(2147483647,1330888012925915888490953651)]⟩ else 
  if s.den=36891936880932783743611624779898921832418305595244141322324226603655625674079152138577590030040534590177577704953012055739920895735 then some ⟨68718952447,628234023221,628234023221,1083298116126493268994433628,[(13,2656307753185794853393562337),(15607,1737303662131590215464058568),(98047,3636835533167979137884204605),(524287,2982829987162882191414579665),(76985287,2656307753185794853393562337),(1610407423,3301594309150952605051244772),(2147483647,1083298116126493268994433628),(68718952447,1083298116126493268994433628)]⟩ else none
private def state425 : State := ⟨9623161,[13,15607,98047,196583,524287,4194271,9623161],0,5375311901565828311035090884662566951650065270523075612754556139224284501797857291968488407040,2688885126256743042203763003675933695282442908655776990343038078061749706994910729541734923295⟩
private def state426 : State := ⟨4811581,[13,15607,98047,196583,524287,4194271,4811581],0,558580630936674277231859017302479886720192933520507668140114043515456198471755675729920,279418075438698681462750441739043303471950943006749756170871304975750661034862736843095⟩
private def state427 : State := ⟨2405791,[13,15607,98047,131071,196583,524287,2405791],0,27678426014890068978243984658729752508314937225457683954444806830665236480,13845549865441047696761501936879305990013755983268514407674527687381622845⟩
private def state428 : State := ⟨524287,[13,15607,75181,98047,131071,196583,524287],0,11504912317810545956692841550196256579253292564551583825386736189440,5755092551863835094886256510594355864667278239576303347911155909795⟩
private def pick428 (s : State) : Option Offer :=
  if s.den=18101647990876220847493304531698213548746336263451815480375352284287777965 then some ⟨6492511,97091897,97091897,7009490543189993773906273711632,[(13,43088438114698780296666238882567),(15607,13102878867482116260532407506393),(75181,70721499955615119486325936273316),(98047,23653970679699521981769473242051),(131071,23482361586611802340362632541102),(524287,40564901414425672137713545389419),(3145327,7009490543189993773906273711632)]⟩ else 
  if s.den=75923217220340397690236589891470397839313844546044309566689409200771982773038515 then some ⟨9623167,143099837,143099837,4755873578261846146804130984884,[(13,37915924029984505621843104637088),(15607,12360444891131677409010186878344),(75181,4755873578261846146804130984884),(98047,28826484764413796656592607487529),(524287,40564901414425672137713545389419),(3145327,4755873578261846146804130984884),(4194271,20282570392060316055143472046468)]⟩ else none
private def state429 : State := ⟨524221,[13,75181,98047,131071,499423,524221],1,7660141354171959579370503634461491563423568520444616079913590401290731520,3831823226259589783441694297184883822472686213372589904544614341789641135⟩
private def state430 : State := ⟨1744827031,[75181,98047,262111,499423,33554167,1744827031],1,31562105912116464021846367525504504847683814649561633125338778673191553225269283564596143697591890083840,15788268809159525169331428433318368304423942981724157063273604386501833772309920175052257347360657881045⟩
private def state431 : State := ⟨16777183,[13,75181,98047,262111,499423,4194271,16777183],1,539097250953172576615816367986704503314882146974570524674377326083901766327080939683840,269671884207197051822377742087874773779549541275805330172691667046851625791876700618085⟩
private def pick431 (s : State) : Option Offer :=
  if s.den=9715800103650208741154512596883412326510639659506780685245946170568054462914055703680811144699575331885 then some ⟨39416496127,255393818207,255393818207,13204693752889799156546918931,[(13,3047261088768159480693899865),(75181,2664765884389066883593135250),(98047,6620486314434034176785209341),(262111,6620486314434034176785209341),(499423,3465530461246002703871026166),(16777183,2664765884389066883593135250),(1073733343,3047261088768159480693899865)]⟩ else 
  if s.den=382962797156234651408458391283627734238450687563241619610235243274646200127376941777996952129269247647789842109395 then some ⟨39416496127,609520217193,609520217193,13204693752889799156546918931,[(13,3047261088768159480693899865),(98047,6559717414472929223119368847),(262111,6681255214395139130451049836),(499423,3465530461246002703871026166),(16777183,1116558097081759659154947441),(1073733343,3047261088768159480693899865),(39416496127,1116558097081759659154947441)]⟩ else none
private def state432 : State := ⟨9623167,[13,131071,262111,499423,524287,9412511,9623167],0,693929050439129961900704095462435514311643165897595682000099569908392606484057586401280,347123215060230468039139151762747265166464102358303532367758166672921762114232398437765⟩
private def state433 : State := ⟨10196887,[131071,262111,499423,524287,9623167,10196887],1,751756471309057458725762770084305140504280096389061988833441200734091990357729051934720,376050152721826118083921868224173620881980445101637026639849076286970519144116682425005⟩
private def state434 : State := ⟨524287,[13,75181,98047,131071,262111,499423,524287],1,7661105772546952138500487597820286994449328514344813600546593779566510080,3832305657014811594330054648684755445952636839711638876130453033002999845⟩
private def pick434 (s : State) : Option Offer :=
  if s.den=16073728480353170840562312641393657909051212070334175300626551373186525162887995 then some ⟨33554167,884024165,884024165,3687611649592548581147519324793,[(13,6240741530962723849848572240983),(75181,2408147655205520776164396021208),(98047,769848563858972030393251993133),(262111,3074042876912781181511565035994),(499423,10646109909806177994078685600385),(524287,1383417336538739430029206281932),(4194271,780098818311967635980561523897)]⟩ else 
  if s.den=605180155619646067086676217048751564889946699272286341085040097715867296875648510840485 then some ⟨16777183,441529937,441529937,1541378458878716817171899297202,[(13,6240741530962723849848572240983),(75181,2720057168771902278776027930990),(131071,10141282475904666512092000695347),(262111,1541378458878716817171899297202),(499423,10646109909806177994078685600385),(9412511,18076068383718587270812319807334),(16777183,1541378458878716817171899297202)]⟩ else 
  if s.den=618724344929195045240137165479900469752151546829107549736760154863681917362215444223045 then some ⟨30590663,241845233,241845233,3664006099339668232132579069689,[(13,6240741530962723849848572240983),(98047,2814050644702502475733103306046),(131071,10141282475904666512092000695347),(262111,3097648427165661530526505291098),(499423,10646109909806177994078685600385),(9623167,2814050644702502475733103306046),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=13370399053564682329369320405172878996855984584383267172148155905363123003872200668268949189385 then some ⟨20393773,294581635,294581635,3915893672112815378536081414048,[(75181,2310275499156208182926098617328),(131071,10141282475904666512092000695347),(262111,2845760854392514384123002946739),(499423,10646109909806177994078685600385),(16777183,3380408316876509177339177084637),(20393773,2310275499156208182926098617328)]⟩ else none
private def state435 : State := ⟨2405791,[13,98047,131071,262111,499423,786431,2405791],0,27646540468120915618781047588402895833425358417773956702529286413196310127575040,13829598480976079656832942628746641155223816671788925157927747693406016950640635⟩
private def state436 : State := ⟨2405791,[13,15607,98047,131071,524221,524287,2405791],1,19346186456503602319884024167691504425885164029605170663955954035179988797358080,9677516301829438893339233034649466168856415402452754688625103104234092326091665⟩
private def state437 : State := ⟨9623167,[13,15607,98047,524221,524287,4194271,9623167],1,324572672645169108437698423255487126605464874819120553484207468972169767892290675671040,162360554522688273674673025117873557748694262915682722042760210581937193433596210993455⟩
private def state438 : State := ⟨4194271,[13,15607,75181,98047,524221,524287,4194271],1,33728255876356840952760922728927430821686254965009501391247400956958224972513280,16871842141229417890666661517759543999256613016866767670431180356938333651862865⟩
private def state439 : State := ⟨524287,[13,15607,75181,98047,131071,524221,524287],1,8041504193423040030012579710835976021985759379699147168149180824934154240,4022592279142053026775490071518875151189947673115725633949542210538692815⟩
private def pick439 (s : State) : Option Offer :=
  if s.den=4022592279142053026775490071518875151189947673115725633949542210538692815 then some ⟨10196887,188842401,188842401,14074831791923895280664221042442,[(13,31800333597086860091367335448063),(15607,10764841150102005091675905025451),(75181,4599008248833035287015548783420),(98047,10455391367993951409888127333196),(131071,20693263953036548704243933209297),(524221,3603876725978912579737583482979),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=37862694075939644677107594828562199068202045562626171802532039501659762046808465 then some ⟨13631383,226848717,226848717,3000081917332937470070633967322,[(13,14723208674297009450421376643224),(15607,11482549060667223070643438369563),(75181,3000081917332937470070633967322),(131071,10141282475904666512092000695347),(524221,3000081917332937470070633967322),(524287,40564901414425672137713545389419),(9412511,18076068383718587270812319807334)]⟩ else none
private def state440 : State := ⟨4194271,[13,15607,98047,524221,786431,2405791,4194271],0,121714752241938415664136908720807672477049328057170207556577800864563662959609003376640,60885227675020170653988062974980577276565858604595853214061696024111150527795122377295⟩
private def state441 : State := ⟨4811581,[13,15607,98047,262111,524287,786431,4194271,4811581],0,585714243665054166922673800926965149697513025459199848627688223293262998768719679434176593920,292991087918114269145560804637586005036680976855734373058139134687611708700328889561909430065⟩
private def state442 : State := ⟨2405791,[13,15607,98047,131071,262111,524287,786431,2405791],0,29022933236989368968931164457512208966158843616121516410215917767271631007252480,14518111298028937143547599914296478639047118717804747086686966869633077389308315⟩
private def state443 : State := ⟨4811581,[13,15607,98047,262111,1048573,4194271,4811581],1,780950835338389724765492449611907392983652780097777076816469257420234623808430314563766845440,390654162960972842551690014255856483352420850582629574318270931431737904821948733855354197395⟩
private def pick443 (s : State) : Option Offer :=
  if s.den=390654162960972842551690014255856483352420850582629574318270931431737904821948733855354197395 then some ⟨9623161,77574749,77574749,16006577938175779847207398283685,[(13,38154353602784363414379147688889),(15607,15721098055179339597612372541697),(98047,31206274379311162201136529471032),(262111,8773018831706138384369754323840),(1048573,8773018831706138384369754323840),(4194271,20282570392060316055143472046468),(4811581,8773018831706138384369754323840)]⟩ else 
  if s.den=35384715263066208186942567571266257109701037703820582953979146917238606401217167156254955843829099049459045 then some ⟨9623161,117849531,117849531,5774861622842410182580609632325,[(13,13335818821542273094166388810722),(15607,12869938913421959426898426202064),(262111,5774861622842410182580609632325),(1048573,5774861622842410182580609632325),(4194271,20282570392060316055143472046468),(9412511,18076068383718587270812319807334),(9623161,8840192317293942727273224845376)]⟩ else none
private def state444 : State := ⟨524287,[13,15607,75181,98047,131071,262111,524287],1,15339883090414061275590455400261675439004390086068778433848981585920,7673466494364119382427430552226780596713881498672746101261762139515⟩
private def pick444 (s : State) : Option Offer :=
  if s.den=6034651928629268770041786636618259291454294540882706389161388861140920965 then some ⟨4194271,37748057,37748057,18029132833032357848954959850346,[(13,61816070098272212185713252044710),(15607,43006985059421334212636417784608),(75181,70721499955615119486325936273316),(98047,29904190922515066456403918014169),(131071,24963159782400527214582835946625),(262111,18029132833032357848954959850346),(524287,40564901414425672137713545389419),(786431,18029132833032357848954959850346)]⟩ else 
  if s.den=8046189782394867753190078136440092010638064864707777397638349711917662095 then some ⟨4194271,29037127,29037127,58151106961163437878047858410669,[(13,57759612117703579561766057774875),(15607,47063443039989966836583612054443),(75181,70721499955615119486325936273316),(98047,40737515072419176341661034324475),(131071,24963159782400527214582835946625),(262111,23437743473790534680884552210126),(1048573,50022088131638416408755538280253)]⟩ else 
  if s.den=18460756630942749133169470575672218718548885684573404515700635999385931365 then some ⟨3145721,20881637,20881637,35762307118789722479998338024718,[(13,52801359147924416965095450222449),(15607,52021696009769129433254219606868),(98047,36541970256945010011839568640299),(131071,162260592151167408613834878265715),(262111,32591541259043863607376625446728),(524287,40564901414425672137713545389419),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=25310965579343811753391934478155503016627295418282649809574327620006391716791515 then some ⟨6492511,48707011,48707011,13972623650461263716772708858352,[(13,33371204397199151139217856062309),(15607,13972623650461263716772708858352),(75181,70721499955615119486325936273316),(98047,33371204397199151139217856062309),(262111,13972623650461263716772708858352),(524287,40564901414425672137713545389419),(786431,13972623650461263716772708858352),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=33747900464795104366040302215404721157550926958162754213369998684554604512857745 then some ⟨4194271,70229241,70229241,63491945012855507973310103706301,[(13,63398755607276669970113211850365),(15607,41424299550416876428236457978953),(75181,70721499955615119486325936273316),(98047,43802964629628971897871299067936),(262111,9690617813196598934149796875401),(1048573,44681250079946346313493292984621),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=58072389809845855745943000148774187539532319224561934626534320376624311399439165 then some ⟨3145721,45065705,45065705,15101610722430214437491862489748,[(13,64011711681223819744310575065158),(15607,40811343476469726654039094764159),(98047,28440429867213994750672369333870),(131071,162260592151167408613834878265715),(262111,15101610722430214437491862489748),(2405791,141443088100348934638257955778256),(3145721,15101610722430214437491862489748)]⟩ else 
  if s.den=93139943260932076766544177583150083376210276012835025280500695217771551914968950231245 then some ⟨6492511,106093485,106093485,31120112264992273549861566381904,[(13,42618241390927010326623571225065),(15607,12903011854713266372238892267320),(98047,41184165110742458941976340283114),(131071,21846447434468143327053726828794),(262111,6414764618599124413028276098797),(1048573,6414764618599124413028276098797),(4811581,70721544050174467319128977889128)]⟩ else none
private def state445 : State := ⟨262111,[13,15607,75181,98047,131071,262111],1,29258505040004847098523054886363364103325634166848713748643840,14636003742919659237073264361364635393808889975667422807091845⟩
private def pick445 (s : State) : Option Offer :=
  if s.den=5939012234805682244878826285818903114735165183216302494084535955945 then some ⟨811561,36072745,36072745,36152138687867366245918953332509,[(75181,282886176200697869276515911556511),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(262111,18866452604088680440780129564954),(405781,18866452604088680440780129564954)]⟩ else 
  if s.den=7672500518117086684917783716778930530777890111934352051356494077745 then some ⟨786431,15444139,15444139,44066213975533173259237644446450,[(13,52411527578846773199174834914659),(15607,52411527578846773199174834914659),(75181,282886176200697869276515911556511),(98047,44066213975533173259237644446450),(131071,162260592151167408613834878265715),(524221,44066213975533173259237644446450)]⟩ else 
  if s.den=17585266197512661195747551442843226112937837740105521219188648073900974085 then some ⟨2996537,19773693,19773693,36152138687867366245918953332509,[(13,34417684842273869981027277750471),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(262111,34417684842273869981027277750471),(499423,34417684842273869981027277750471),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=52694900815695997241521780557883112246784409488222578237583893933423003181743645 then some ⟨2996537,43043069,43043069,15811250211779204845424688812583,[(13,37947159182509812323796929629330),(98047,28795249611888489954638782495288),(131071,162260592151167408613834878265715),(262111,15811250211779204845424688812583),(2405791,141443088100348934638257955778256),(2996537,56779279498337240921873404083643)]⟩ else none
private def state446 : State := ⟨1048447,[75181,98047,131071,405781,524287,786431,1048447],0,19581050888475845158601950253219262810261016547127966460891441227569161379512320,9795016404219193385029651177282349523435794405839689631846252343725703222885705⟩
private def state447 : State := ⟨4194271,[98047,524287,811561,2096893,2405791,4194271],1,427550745232292170295565054360772638908513688381745430868362154215460872910945054081614095287582720,213873198917718377116948003603016163372922217001264958703547187910686360765313282785630611224224915⟩
private def state448 : State := ⟨2096893,[75181,98047,131071,524287,811561,2096893],1,42371418180917471742931868726859433161551250646453515570498861557352351378361842401280,21195417801210133708300873394676944623978586678973890661983652544489965885617887754515⟩
private def state449 : State := ⟨1048447,[75181,98047,131071,524287,811561,1048447],1,20206752549684186107133631326552240199815179330215793249682082908030807174021120,10108011138961374618686253134841379423737208660133774428158066503388568651627855⟩
private def pick449 (s : State) : Option Offer :=
  if s.den=24317762226013024405263819615523177045212162959671893315292822971253687964968428908305 then some ⟨4194271,66644069,66644069,67063200650261206239594351656780,[(98047,36152138687867366245918953332509),(131071,10211932495326432228001402718426),(524287,40564901414425672137713545389419),(811561,10211932495326432228001402718426),(1048447,41122994457720272221676801042697),(2405791,141443088100348934638257955778256)]⟩ else none
private def state450 : State := ⟨1048573,[75181,98047,131071,405781,1048447,1048573],1,26108018054113605322947033417789631248482558142201945373233518083899314657034240,13060001113920143363271153380164928756416826457139330565979622317555503032727515⟩
private def pick450 (s : State) : Option Offer :=
  if s.den=27385424915771351177439738624794177954829148480190262288488708180325911420805097110895 then some ⟨2405791,55484937,55484937,70375587765948734812639857463388,[(75181,70721499955615119486325936273316),(98047,27460540307197924367529476646039),(131071,162260592151167408613834878265715),(405781,17470548659151312621319538231565),(1048573,37797607326853119474163539227533),(2096893,24444161361069956707123638707620)]⟩ else 
  if s.den=31419633139859055622067471361620364117828793339147687221658681554974171196608561039365 then some ⟨4194271,26492371,26492371,70907618286116705210175973962903,[(98047,36152138687867366245918953332509),(131071,25689083617388452204853586523590),(405781,25689083617388452204853586523590),(1048447,37278576821864773251095178736573),(1048573,48855070011161470122869014941001),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=131782456109149781083024555175374806228849890867380309230873579944263071998970585919138477915 then some ⟨4194271,64259229,64259229,83091189403913625571646867024614,[(98047,32712327316942185860878749422399),(405781,17470548659151312621319538231565),(1048447,25095005704067852889624285674863),(1048573,39586085475655129753541684929825),(2405791,141443088100348934638257955778256),(4194271,20282570392060316055143472046468)]⟩ else none
private def state451 : State := ⟨524287,[8191,75181,98047,131071,405781,524287],1,23748048315965688761032101442242183429183247687649405790059621253120,11879497264706810195378237452503463255319904728961873350283273509065⟩
private def pick451 (s : State) : Option Offer :=
  if s.den=9640936679642723588971357765191163142950677201741026898029243732290300465 then some ⟨1048573,29389933,29389933,105966744954682542139289754132325,[(8191,23156389429056436669207419250107),(75181,282886176200697869276515911556511),(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(524287,110379507681240848031084346189235),(811561,23156389429056436669207419250107)]⟩ else 
  if s.den=12455023268690061028913726922364898539650388153365889228484447260758672055 then some ⟨2096893,13195423,13195423,109431766141910355742150520521679,[(75181,282886176200697869276515911556511),(98047,51575817906093417916708635627940),(131071,162260592151167408613834878265715),(405781,51575817906093417916708635627940),(524287,106914486494013034428223579799881),(1048447,54093097553990739230635576349738)]⟩ else 
  if s.den=12456520085345414086998344580283913976020558461361738424526582953220814245 then some ⟨1048573,13194869,13194869,54086597546400927143401698345461,[(8191,51577983369283691026167005891725),(75181,282886176200697869276515911556511),(98047,51577983369283691026167005891725),(131071,162260592151167408613834878265715),(405781,51577983369283691026167005891725),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=26116851106953308141101991587418499193503121366075859561984438069954034121425115 then some ⟨2096893,95943529,95943529,112252182160007269883354540529289,[(75181,282886176200697869276515911556511),(98047,23581264277217910757789380538580),(131071,162260592151167408613834878265715),(405781,17470548659151312621319538231565),(524287,104094070475916120287019559792271),(2096893,21857977341083280967296907969314)]⟩ else none
private def state452 : State := ⟨9623161,[98047,131071,499423,786431,851863,1048573,9623161],0,2287172106416782184905169812535433072504773953554434726558321412376778965084317362987591069359114593239040,1144108974985760291630510487613041031047906673572175424945490371565508849487797331089868456975860429703405⟩
private def state453 : State := ⟨2096893,[13,75181,98047,131071,499423,786431,1048573,2096893],0,52989300726603140348443128197586382594496026138391377245536437163946723274421062784715325440,26506777911951701178108019976590529847954827743385651717773562385075236183010704759463898835⟩
private def state454 : State := ⟨2405791,[13,98047,131071,499423,786431,1048447,1048573,2405791],0,60795269466962098334566120305903750287223762248131220865858548995574270935877539579476049920,30411550679778221935492975315145649965659236304183146413171380906871517779858822750600728145⟩
private def pick454 (s : State) : Option Offer :=
  if s.den=613737774565401253040587641349454920077160972382540973217644273183841852876875258469425601600323408933395 then some ⟨33554167,387838633,387838633,1754762615001989569529936990222,[(13,6240741530962723849848572240983),(98047,1754762615001989569529936990222),(499423,10646109909806177994078685600385),(786431,1754762615001989569529936990222),(1048447,1754762615001989569529936990222),(1048573,1754762615001989569529936990222),(4194271,1754762615001989569529936990222),(4811581,4420095641913672779501261993369)]⟩ else none
private def state455 : State := ⟨786431,[13,8191,75181,98047,131071,499423,524287,786431],0,22986123240888035130727381663292805905943925963684304608354668383179898880,11498349821838134595421707625470891760040510098741616616601929370372026245⟩
private def pick455 (s : State) : Option Offer :=
  if s.den=9795018774280498850859722122956510267383389054244329755868369359233225393144435 then some ⟨1048573,127161985,127161985,5351951165608785730474003019563,[(75181,282886176200697869276515911556511),(98047,5351951165608785730474003019563),(131071,162260592151167408613834878265715),(499423,10646109909806177994078685600385),(524287,40564901414425672137713545389419),(786431,5351951165608785730474003019563),(851863,5351951165608785730474003019563)]⟩ else 
  if s.den=12055410375656726702166103094802080053139192691495351716826443042578439800491515 then some ⟨2096893,41694329,41694329,16322717025662576964045858967141,[(13,37691425775568126264486344552051),(75181,282886176200697869276515911556511),(98047,29050983018830176013949367572567),(131071,162260592151167408613834878265715),(499423,16322717025662576964045858967141),(524287,40564901414425672137713545389419),(786431,16322717025662576964045858967141),(1048447,16322717025662576964045858967141)]⟩ else 
  if s.den=12056859167734278307125126229962889385500957795767793160520134885679106675798385 then some ⟨1048573,41691837,41691837,16323692665350220162444490389415,[(13,37690937955724304665287028840914),(8191,16323692665350220162444490389415),(75181,282886176200697869276515911556511),(98047,29051470838673997613148683283704),(131071,162260592151167408613834878265715),(499423,16323692665350220162444490389415),(786431,16323692665350220162444490389415),(1048573,16323692665350220162444490389415)]⟩ else 
  if s.den=60815763651717329293221999314784671542602272795110603107036111385618872059419331237763524945 then some ⟨4194271,77959941,77959941,8729672253624164837769043653632,[(13,41135045606017206909044012948376),(98047,25607363188381095369391699176241),(131071,25668964893540778051744314467482),(499423,10646109909806177994078685600385),(524287,40564901414425672137713545389419),(786431,8729672253624164837769043653632),(2096893,8729672253624164837769043653632),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=1227327466301123459875504081291605425397524352488709406930433792334234902486092614780019376825940543890195 then some ⟨9623161,68975489,68975489,9866762000656159565998136162015,[(13,33371204397199151139217856062309),(98047,33371204397199151139217856062309),(499423,10646109909806177994078685600385),(524287,40564901414425672137713545389419),(786431,9866762000656159565998136162015),(2096893,9866762000656159565998136162015),(4194271,20282570392060316055143472046468),(4811581,9866762000656159565998136162015)]⟩ else none
private def state456 : State := ⟨524287,[13,8191,75181,98047,131071,499423,524287],1,29228367158111616936654894082759610374379381769414653280073380003840,14620926466324616648404892006381859006118159252040696026227258806395⟩
private def pick456 (s : State) : Option Offer :=
  if s.den=14620926466324616648404892006381859006118159252040696026227258806395 then some ⟨1048573,9652331,9652331,132391235397563204451071107541710,[(13,70507811412795202208331771347620),(8191,70507811412795202208331771347620),(75181,282886176200697869276515911556511),(98047,70507811412795202208331771347620),(131071,162260592151167408613834878265715),(499423,94725920492396711574215828728550),(524287,108173126317961695085187050160780)]⟩ else 
  if s.den=12455026282382686911960136519232469558528833494921143438990031368592063885 then some ⟨1048573,12120461,12120461,142176623489108136609581910831489,[(75181,282886176200697869276515911556511),(98047,56150070021418898747064918971609),(131071,162260592151167408613834878265715),(499423,84940532400851779415705025438771),(524287,102960091526248134229432295957233),(851863,66576139604846020458574427378703)]⟩ else 
  if s.den=15329266490838645351170163809415040929387565713324311626609890813788418565 then some ⟨2096893,12538049,12538049,140505163670395307170011779353956,[(13,54279954867130996770450427723128),(75181,282886176200697869276515911556511),(98047,54279954867130996770450427723128),(131071,162260592151167408613834878265715),(499423,86611992219564608855275156916304),(524287,108173126317961695085187050160780),(1048447,54279954867130996770450427723128)]⟩ else 
  if s.den=15331108727573402252867862825807845043622336601390068754309195448398024335 then some ⟨1048573,12537599,12537599,128285899909682325838189371791753,[(13,69009225050123821082006667385272),(8191,69009225050123821082006667385272),(75181,282886176200697869276515911556511),(98047,54281903085421453256460763728649),(131071,162260592151167408613834878265715),(499423,113558577944979958012643468135130),(1048573,54281903085421453256460763728649)]⟩ else 
  if s.den=16073854952098150871812552176129757712450707942717613415249213040286563419957745 then some ⟨2405791,17884165,17884165,125586245959060181133916482482143,[(13,38054040199353837706526931218961),(75181,70721499955615119486325936273316),(98047,38054040199353837706526931218961),(131071,162260592151167408613834878265715),(499423,101530909930899734891370453788116),(1048447,46076818880467194512198192786488),(1048573,54086597546400927143401698345461)]⟩ else 
  if s.den=32143831599774119566351258300815733419546280831309755779656893778197238370018545 then some ⟨2096893,88450081,88450081,161798344500750982198889705285228,[(13,40433293151530245367976059774572),(75181,282886176200697869276515911556511),(98047,33834342554535997791356141795997),(131071,162260592151167408613834878265715),(499423,65318811389208933826397230985032),(524287,109220609614575163803802940420980),(2096893,23148406842319239430149428440613)]⟩ else 
  if s.den=31419640742343182615000334642064893155567781777197922803879434866714486941614514634055 then some ⟨2996537,134928541,134928541,98874555465649853558102313406468,[(98047,36152138687867366245918953332509),(131071,162260592151167408613834878265715),(499423,10646109909806177994078685600385),(851863,34277723744042187359046541350939),(1048573,38532473258709558709544022664602),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=33705153932069947876047637970261256038933902330128964547142168079685612829365455786285 then some ⟨2996537,22730883,22730883,56334842729657522192268023719190,[(13,33371204397199151139217856062309),(75181,70721499955615119486325936273316),(98047,37867694763712341236950506809768),(131071,162260592151167408613834878265715),(499423,29940092245509201157154749107791),(1048573,51838352363144332094535372971731),(2096893,29940092245509201157154749107791)]⟩ else 
  if s.den=38670335579063162484048791712363385936794501112218549895885819489404051696663563301295 then some ⟨2996537,43933045,43933045,76985145070886216954241254019456,[(13,38299167272518361180113382614114),(98047,42436423496555247600104717925369),(131071,162260592151167408613834878265715),(499423,15490952968133142761371291583899),(1048447,31201050037095261507029898680020),(1048573,46898147090877756078220749767586),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=81087555983388491970664523000112797427162831820703291746833703686594930174371949241542376435 then some ⟨4194271,29760629,29760629,59409428041746131743479887948184,[(13,34418806635543406109616061616227),(98047,38790661079332306017895102620783),(131071,24963159782400527214582835946625),(499423,22867955305712017273786424838788),(1048573,48763767051055722543323508742738),(2096893,27046557375925016624867351931841),(2405791,141443088100348934638257955778256)]⟩ else 
  if s.den=94150116011138813403605257767329208741705614103299332004968470117200028556564732837987267535 then some ⟨2996537,50507865,50507865,13474430840461716743060693911009,[(98047,13474430840461716743060693911009),(131071,162260592151167408613834878265715),(851863,13474430840461716743060693911009),(1048573,13474430840461716743060693911009),(2405791,141443088100348934638257955778256),(2996537,56779279498337240921873404083643)]⟩ else 
  if s.den=100998740848143085398648160940492753387138878886617657037199750910996887210868274785467095045 then some ⟨2996537,25245395,25245395,26957975260116822372030590722132,[(13,33371204397199151139217856062309),(75181,70721499955615119486325936273316),(98047,33371204397199151139217856062309),(131071,162260592151167408613834878265715),(1048573,26957975260116822372030590722132),(2096893,26957975260116822372030590722132),(2996537,56779279498337240921873404083643)]⟩ else 
  if s.den=115877091365079191720464114171390243404884383979304036849368005875320348858965143984172615415 then some ⟨2996537,48411989,48411989,14057772628219776859958164802185,[(13,38823897974289526316530191634529),(98047,27918510820108775961905520490089),(131071,162260592151167408613834878265715),(1048447,14057772628219776859958164802185),(1048573,14057772628219776859958164802185),(2405791,141443088100348934638257955778256),(2996537,56779279498337240921873404083643)]⟩ else 
  if s.den=242981861743795001564299157757189001663998230575514779741181825943918112279921997664403668055405595 then some ⟨4194271,71263169,71263169,9550020626249120733414889462235,[(13,40929958512860967935132551496226),(98047,25812450281537334343303160628392),(131071,25258790707228300103921391563181),(1048573,9550020626249120733414889462235),(2096893,9550020626249120733414889462235),(2405791,141443088100348934638257955778256),(2996537,56779279498337240921873404083643)]⟩ else 
  if s.den=1636434020685562916126191542592017069171177513172984647036123643306641897896381998366963227564156237392185 then some ⟨6291437,44553061,44553061,32989815177230298988743701267275,[(13,33371204397199151139217856062309),(98047,39314462198504433503094205397743),(499423,15275375441473638072292029830758),(1048573,15275375441473638072292029830758),(2096893,27046557375925016624867351931841),(4194271,20282570392060316055143472046468),(4811581,70721544050174467319128977889128)]⟩ else none
private def state457 : State := ⟨131071,[13,8191,15607,75181,98047,131071],1,111625965388859903775954763178959239192885614419975864320,55838952744904484119603009264642214152816516573769978395⟩
private def pick457 (s : State) : Option Offer :=
  if s.den=55838952744904484119603009264642214152816516573769978395 then some ⟨524287,4469991,4469991,865385010543693560681496401286239,[(13,152251924856644437746462848552388),(8191,649117583396643152748686355676436),(15607,152251924856644437746462848552388),(75181,282886176200697869276515911556511),(98047,152251924856644437746462848552388),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=10976988847451558201683918370271160384803129277621423662824285 then some ⟨524287,10785875,10785875,63097776846280614871463763010747,[(13,63097776846280614871463763010747),(15607,63097776846280614871463763010747),(75181,282886176200697869276515911556511),(98047,63097776846280614871463763010747),(131071,162260592151167408613834878265715),(196583,216373353300063944699770139840366)]⟩ else 
  if s.den=27887257296718432172464493695975408518842083156821923919966085 then some ⟨786431,5949021,5949021,114399450572098657397032085592493,[(13,132098083831474349147806983432346),(8191,666816216656018844499461253516289),(75181,282886176200697869276515911556511),(98047,114399450572098657397032085592493),(131071,162260592151167408613834878265715),(499423,114399450572098657397032085592493)]⟩ else 
  if s.den=29275637017767737265614302918331472531537713024912140662779365 then some ⟨851863,39047413,39047413,130818369314416375980796507949993,[(13,90161409997777617146617005790914),(8191,649117583396643152748686355676436),(15607,42557027044506282240463766023824),(75181,282886176200697869276515911556511),(98047,42239653737580404540367649668015),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=17819257226253257183110591447069546090871007665462265935902711814345 then some ⟨811561,14822405,14822405,45914595765118880972875131590558,[(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(98047,45914595765118880972875131590558),(131071,162260592151167408613834878265715),(405781,45914595765118880972875131590558),(786431,45914595765118880972875131590558)]⟩ else 
  if s.den=18388662468538650756115176926361254700098757363316326550208652383695 then some ⟨811561,14688461,14688461,46333290726773684930419137502802,[(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(98047,46333290726773684930419137502802),(131071,162260592151167408613834878265715),(811561,46333290726773684930419137502802)]⟩ else 
  if s.den=21931403643115573331823424241819636496881498299102622450302848192635 then some ⟨786431,15063209,15063209,45180594244020442584760605450243,[(13,97488655667435241741671243361221),(8191,701425644820057951905596993587414),(75181,282886176200697869276515911556511),(98047,45180594244020442584760605450243),(131071,162260592151167408613834878265715),(499423,45180594244020442584760605450243),(786431,45180594244020442584760605450243)]⟩ else 
  if s.den=24138676784322561640465303149438612264832001512736401240684636155280072805 then some ⟨1048573,10201405,10201405,66712843362446342138827858992319,[(13,66712843362446342138827858992319),(15607,66712843362446342138827858992319),(75181,282886176200697869276515911556511),(98047,66712843362446342138827858992319),(131071,162260592151167408613834878265715),(524287,66712843362446342138827858992319),(786431,66712843362446342138827858992319),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=25311164731767461427027624319316293978371686322214546458148410987250491781357265 then some ⟨1048573,26960033,26960033,25243468130839340104915643644188,[(13,56475395712026678716325941123719),(15607,48347659445666867682023728705598),(75181,282886176200697869276515911556511),(98047,33371204397199151139217856062309),(131071,162260592151167408613834878265715),(786431,25243468130839340104915643644188),(1048447,324558791698321576374343177838218),(1048573,25243468130839340104915643644188)]⟩ else none
private def state458 : State := ⟨262111,[13,15607,75181,98047,262111],1,223224678344763542926964224902064240290265153250493726720,111664698849628516125407331609315831830144654238293923195⟩
private def state459 : State := ⟨238991,[8191,15607,75181,131071,238991],0,272088290635346015453889735248713145532658685148691169280,136108265989346615033892345376871371919546463558108467435⟩
private def state460 : State := ⟨262111,[13,383,15607,75181,131071,262111],1,298410013870806616132129721017903109735289186590738350080,149275385712154979112805739710186292225247993061158656635⟩
private def pick460 (s : State) : Option Offer :=
  if s.den=31757696895872048375990955326661042737821203590246775380339011930345 then some ⟨524287,21458533,21458533,865385010543693560681496401286239,[(383,433821700522497891289554474576538),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(262111,31715342975303900174664745948083),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=39086414240260401586280606736409634623727771779979386173268463420635 then some ⟨524287,3799395,3799395,865385010543693560681496401286239,[(13,179124501096063169774858685360048),(383,433821700522497891289554474576538),(75181,282886176200697869276515911556511),(131071,179124501096063169774858685360048),(262111,179124501096063169774858685360048),(499423,179124501096063169774858685360048),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=16648051624450941071710354592297578485063369167282754836656697173137386245 then some ⟨786431,8825309,8825309,108173126317961695085187050160780,[(383,433821700522497891289554474576538),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(405781,838588316134206869395669100083219),(524221,77115116744566895836366660347365),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=20489919159443547979961605943967395072085196250272573799136967162828700335 then some ⟨524287,9280285,9280285,865385010543693560681496401286239,[(13,97927478804079530652472499381196),(383,458414714507676178399748992746646),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(499423,96139247195449732241188933660284),(524221,73334464818901243542277981211088),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10625398009533262261069924466430670977137426191667755109094603938865502355432678879795 then some ⟨811561,12732961,12732961,53449055081679503057203207868425,[(383,433821700522497891289554474576538),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(524221,53449055081679503057203207868425),(524287,649039583206376793321535588270083),(786431,53449055081679503057203207868425),(811561,53449055081679503057203207868425)]⟩ else none
private def state461 : State := ⟨75181,[13,383,8191,15607,75181],1,8685934745056192166496720947341511143163166720,4345065641807768229222166975415831014677591835⟩
private def pick461 (s : State) : Option Offer :=
  if s.den=4345065641807768229222166975415831014677591835 then some ⟨238991,2472765,524286,865385010543693560681496401286239,[(13,294848031852819219389368749438608),(383,433821700522497891289554474576538),(8191,2596485192636209709384415760037910),(15607,1382328600415594519401969450727829),(75181,282886176200697869276515911556511)]⟩ else 
  if s.den=426020650982326251570545805438595983496093846646245 then some ⟨499423,4080841,524286,865385010543693560681496401286239,[(13,166770705803503965708722592932079),(8191,649117583396643152748686355676436),(15607,166770705803503965708722592932079),(75181,282886176200697869276515911556511),(98047,166770705803503965708722592932079)]⟩ else 
  if s.den=569512098737385989572378647634728386924806639405285 then some ⟨499423,1972311,524286,865385010543693560681496401286239,[(13,345059543774727680840774712945138),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(15607,345059543774727680840774712945138),(75181,345059543774727680840774712945138),(131071,345059543774727680840774712945138)]⟩ else 
  if s.den=284427440887721523070206061337678955183147706271705650555 then some ⟨499423,4430653,524286,865385010543693560681496401286239,[(13,153603708943552322180669353899648),(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(499423,153603708943552322180669353899648)]⟩ else 
  if s.den=90634062948377674660132580452605559241326492732655380292233015 then some ⟨524287,5658025,5658025,865385010543693560681496401286239,[(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(98047,120283090626477777480083459310190),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=111549667480408455328828589133995002755133929336319216502714245 then some ⟨524287,3057731,3057731,865385010543693560681496401286239,[(13,222571813492382726579528812332915),(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(98047,222571813492382726579528812332915),(499423,222571813492382726579528812332915),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=121161251896608873248322105240379239092679069517291435232931895 then some ⟨524287,2593465,2593465,865385010543693560681496401286239,[(383,433821700522497891289554474576538),(8191,649117583396643152748686355676436),(75181,282886176200697869276515911556511),(131071,262415237468744296501687593572128),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083)]⟩ else none
private def state462 : State := ⟨37591,[13,383,8191,15607,37591],1,115532105358412813791821459223504444456960,57794730607570639246913009609021308770535⟩
private def pick462 (s : State) : Option Offer :=
  if s.den=3453061769610522983085311585110196135113154645 then some ⟨131071,2138461,524286,318249775816288876405391173775691,[(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(37591,318249775816288876405391173775691),(59747,711925031478505075502640530219715)]⟩ else 
  if s.den=5666599951880478466242079853135712261024645145 then some ⟨131071,1104063,524286,865444440095649442427159967548951,[(13,616418387213299356039237991730125),(8191,2596544622188165591130079326300622),(15607,1362704754379816922215579639790671),(37591,616418387213299356039237991730125),(98047,616418387213299356039237991730125)]⟩ else 
  if s.den=7575213135464891256732135082464031961862792985 then some ⟨131071,1140921,524286,1128476988946179625908364047716380,[(13,859596674031611067682558456629565),(383,859596674031611067682558456629565),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(37591,596504695629125002455690810199424),(131071,596504695629125002455690810199424)]⟩ else 
  if s.den=742726922292926193048815648430350941764761263800295 then some ⟨262111,1685817,524286,865385010543693560681496401286239,[(13,403700243764226441497949786283765),(8191,649117583396643152748686355676436),(15607,1362704754379816922215579639790671),(37591,403700243764226441497949786283765),(98047,403700243764226441497949786283765),(131071,403700243764226441497949786283765)]⟩ else 
  if s.den=194676896329121177386218118425727715696903339615959122745 then some ⟨499423,4105009,524286,865385010543693560681496401286239,[(13,165788853043166757229216602171527),(15607,165788853043166757229216602171527),(37591,165788853043166757229216602171527),(98047,165788853043166757229216602171527),(131071,165788853043166757229216602171527),(262111,1298242596318104854692207880018955)]⟩ else none
private def state463 : State := ⟨15607,[13,37,127,383,8191,15607],1,3073316273633028670776267802285178880,1537461908636924775795084185284278385⟩
private def pick463 (s : State) : Option Offer :=
  if s.den=1537461908636924775795084185284278385 then some ⟨122173,547255,131070,1744411580052998736163298341271176,[(13,1381745104645058121019103453249557),(37,1381745104645058121019103453249557),(127,1744411580052998736163298341271176),(383,1243597105265144999911831257573776),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671)]⟩ else 
  if s.den=35495383084700682298781108585658135074495 then some ⟨131071,2492053,524286,273094004759078930876168851490533,[(127,273094004759078930876168851490533),(383,433821700522497891289554474576538),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(23087,273094004759078930876168851490533)]⟩ else 
  if s.den=7409163399527484154086627399562529944449716945 then some ⟨131071,2325781,524286,292617720173084622725333647004399,[(13,1387208644073936169481709681592399),(37,1376281565216180072556497224906715),(127,292617720173084622725333647004399),(8191,2596485192636209709384415760037910),(15607,1373631833237573019140792096476355),(36767,292617720173084622725333647004399),(131071,292617720173084622725333647004399)]⟩ else 
  if s.den=9827363437450888561545477150555277770853736945 then some ⟨131071,956187,524286,711748574119787161848832095462014,[(13,1381745104645058121019103453249557),(37,1381745104645058121019103453249557),(383,711748574119787161848832095462014),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(48767,711748574119787161848832095462014),(131071,711748574119787161848832095462014)]⟩ else 
  if s.den=19758104926523002661509820127965495511286245745 then some ⟨131071,834109,524286,1769174688137113122800252719241412,[(13,1381745104645058121019103453249557),(37,1381745104645058121019103453249557),(127,1719648471968884349526343963300940),(8191,2596544622188165591130079326300622),(15607,1362704754379816922215579639790671),(98047,815918223927420669153251211608479),(131071,815918223927420669153251211608479)]⟩ else 
  if s.den=905199720010471321557225529286752970903255268321485 then some ⟨131071,2459109,524286,276752569260604929235243014792568,[(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(36767,276752569260604929235243014792568),(122173,276752569260604929235243014792568),(131071,276752569260604929235243014792568)]⟩ else 
  if s.den=963543502951747270793849398180493319598896346246415 then some ⟨246271,1311439,524286,518945016765459107840127687878382,[(13,518945016765459107840127687878382),(37,518945016765459107840127687878382),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(48767,518945016765459107840127687878382),(98047,518945016765459107840127687878382),(131071,518945016765459107840127687878382)]⟩ else 
  if s.den=205200251742405586751459671367684000932627517905965478985 then some ⟨499423,3385573,524286,201019069398851221617950407468260,[(37,201019069398851221617950407468260),(15607,201019069398851221617950407468260),(39623,1073503522021491573565063765033987),(98047,201019069398851221617950407468260),(131071,201019069398851221617950407468260),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=237292822015429752125672085139308270310939802086450868465 then some ⟨246271,2736173,524286,248728692901317616585920998001054,[(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(48767,248728692901317616585920998001054),(98047,248728692901317616585920998001054),(131071,248728692901317616585920998001054),(246271,248728692901317616585920998001054)]⟩ else 
  if s.den=102481725325947425352174243453462846797775632875150997411125655 then some ⟨499423,3786653,524286,179727250910468143483638245929463,[(37,179727250910468143483638245929463),(39623,1073503522021491573565063765033987),(98047,179727250910468143483638245929463),(131071,179727250910468143483638245929463),(262111,1298242596318104854692207880018955),(499423,179727250910468143483638245929463)]⟩ else none
private def state464 : State := ⟨1568767,[127,16381,92347,131071,249727,524287,1568767],0,185159727826320469978304381826463296719602364902012363845858880389120,92622241361592040346424364931134105549375438014397598320079469928535⟩
private def pick464 (s : State) : Option Offer :=
  if s.den=273708263314364723203839680081089188711276005002660385988461801824223564105 then some ⟨33548287,234718937,234718937,2899487968633212270072393923903,[(127,5111464494705003397105042860443),(16381,5111464494705003397105042860443),(131071,10141282475904666512092000695347),(249727,5322724481440967050149101218232),(524287,2899487968633212270072393923903),(1568767,13556920039665645979016505735407),(2955103,2899487968633212270072393923903)]⟩ else 
  if s.den=388482780897926008655837667524072776016684467776085429103558038416626422985 then some ⟨16777183,142094735,142094735,4789514079053505585036273264197,[(127,5111464494705003397105042860443),(16381,20286125313283573620623992977273),(92347,4789514079053505585036273264197),(249727,5322724481440967050149101218232),(524287,4789514079053505585036273264197),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=6517646707473408967678572566344525868549926369136988267703919161636771741054751255 then some ⟨33548287,185808987,185808987,3662711609540591957087356678090,[(127,5111464494705003397105042860443),(16381,5111464494705003397105042860443),(92347,3662711609540591957087356678090),(249727,5322724481440967050149101218232),(1568767,13556920039665645979016505735407),(4194271,20282570392060316055143472046468),(16777183,3662711609540591957087356678090)]⟩ else none
private def state465 : State := ⟨131071,[127,383,1951,16381,92347,131071],0,901468706225532854864405223305409422257738544578560,450943625262379320821293765464911785716012444175145⟩
private def pick465 (s : State) : Option Offer :=
  if s.den=236423880457937066975433644414302205397691016319254246615 then some ⟨524287,42076009,42076009,16174650353408683008094926846877,[(127,42916923881502599422637776698822),(383,433821700522497891289554474576538),(1951,170326583947095645341641680685311),(16381,20286125313283573620623992977273),(92347,230301605102591019506856012030562),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=61909245599409377251160456338598455002065476367791350062361517052165 then some ⟨25100287,410165157,410165157,1659245604428259436300068791225,[(127,7769885580392577072955338807335),(383,3407539081095116345663054930040),(16381,20286125313283573620623992977273),(92347,3626794553461098011803676195962),(131071,12672385226083787209247358068108),(249727,5322724481440967050149101218232),(1048573,1659245604428259436300068791225)]⟩ else 
  if s.den=1553939832498662399495398537149790398308429049623280442682741975764735471355 then some ⟨33548287,1591759741,1591759741,427554935780899943571791350429,[(127,6593069277876615494137947189902),(16381,3629859711533391300072138530985),(92347,3862824604798071885969752382577),(131071,10141282475904666512092000695347),(249727,5322724481440967050149101218232),(1048573,427554935780899943571791350429),(25100287,13556911938012916006748871603765)]⟩ else none
private def state466 : State := ⟨23087,[127,383,1951,16381,23087],0,74475466900962589249574361880822819061760,37255710278111224241451485855171776168085⟩
private def state467 : State := ⟨4811647,[13,16381,36767,249727,1048573,4194271,4811647],0,1619157021748572084889241510179840686415396978242647103486348251437361139013386240,809948746628074366534280427300708858080343564408617913232370184754397472771168665⟩
private def state468 : State := ⟨36767,[13,37,127,1951,16381,36767],0,118603342299661836518033183369460040335360,59331255676151746943537349176467306032485⟩
private def state469 : State := ⟨153970591,[1951,16381,131071,955951,1048573,153970591],0,66874163449297265206212010108859130112796604729353304687384640106237554495850807821934851522560,33452370942243119483703447365308762076713740393019713385410202176980560403907192862558958477885⟩
private def pick469 (s : State) : Option Offer :=
  if s.den=41205450561174828838472357792888416590131253492356799963798043467543265670225753149686284010916352562395 then some ⟨1231764727,12394812565,2147483646,54907222700860335835723806677,[(1951,166334471459280184596043029987),(16381,79243276896048010887974405781),(131071,79243276896048010887974405781),(955951,347619280994215103412062911171),(1048573,316913557049165736464488099147),(1231764727,54907222700860335835723806677)]⟩ else none
private def state470 : State := ⟨955951,[1951,16381,75181,131071,524287,955951],0,35782899599880457780340424995573122132593878624365010029311720161280,17899659072350979906064067249598985056959162982102280804338376337045⟩
private def pick470 (s : State) : Option Offer :=
  if s.den=721682635397895079574933429852280470792436610169913398290186152282483141925328151009515 then some ⟨4194271,280175197,280175197,2429068458339932663371159206729,[(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(955951,2429068458339932663371159206729),(2405791,141443088100348934638257955778256),(3995647,2429068458339932663371159206729),(4194271,20282570392060316055143472046468)]⟩ else none
private def state471 : State := ⟨75181,[1951,16381,59747,75181],0,544702790100991014107824611375958628695542060810240,272479243741701445491028915819789782081092151091835⟩
private def pick471 (s : State) : Option Offer :=
  if s.den=18724452479626026758760718122162103556520326859956504888156795 then some ⟨1048573,12140911,12140911,56055491539463301141631728859848,[(1951,170326583947095645341641680685311),(16381,56055491539463301141631728859848),(59747,56055491539463301141631728859848),(75181,282886176200697869276515911556511),(131071,162260592151167408613834878265715),(524287,56055491539463301141631728859848)]⟩ else none
private def state472 : State := ⟨98047,[13,1951,16381,75181,98047],1,893871245293933971869250644309265441961915176714240,447148349057569444927091102639177343861697526873335⟩
private def pick472 (s : State) : Option Offer :=
  if s.den=30727507527907560975717812270467601175057299741211365169282295 then some ⟨524287,4360321,4360321,865385010543693560681496401286239,[(13,181591991789942722379126598903371),(1951,195837238183707563193590300062969),(16381,156081337553330804527177979525713),(75181,282886176200697869276515911556511),(98047,156081337553330804527177979525713),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=8046212618278114185870585751946770472190366683661805448039426571369945445 then some ⟨1048573,9488493,9488493,227103210791090567996592679617561,[(13,71725271214499175678029083740014),(16381,71725271214499175678029083740014),(75181,282886176200697869276515911556511),(98047,71725271214499175678029083740014),(131071,162260592151167408613834878265715),(249727,227103210791090567996592679617561),(1048573,71725271214499175678029083740014)]⟩ else 
  if s.den=3163312167387712645375719694277609183748337329114853179258564280548094462083635 then some ⟨1048573,129183457,129183457,5268203449934591291567226095084,[(13,42243547327196633435164803874488),(75181,282886176200697869276515911556511),(98047,24498861467201668843270908250129),(131071,162260592151167408613834878265715),(249727,5322724481440967050149101218232),(393143,5268203449934591291567226095084),(1048573,5268203449934591291567226095084)]⟩ else none
private def state473 : State := ⟨37591,[13,383,1951,16381,37591],1,121261337133618574803794153318775615651840,60660952270302725796353047376521949059405⟩
private def state474 : State := ⟨16381,[13,37,127,383,1951,16381],1,3225721885869828016700206249169387520,1613709458921090840795750242784760955⟩
private def pick474 (s : State) : Option Offer :=
  if s.den=1613709458921090840795750242784760955 then some ⟨98047,523181,131070,1744411580052998736163298341271176,[(13,1735959808598636911058051045531871),(37,1735959808598636911058051045531871),(127,2098626284006577526202245933553490),(383,1300820813144737532377416639487169),(1951,2725245804769535118196540267587422),(16381,1300820813144737532377416639487169)]⟩ else none
private def state475 : State := ⟨8191,[13,37,127,383,1951,8191],1,196906475758138689824209879695360,98511046878767525840653821060055⟩
private def pick475 (s : State) : Option Offer :=
  if s.den=255239841912364424758718629658494858470423774692508774605 then some ⟨249727,3592573,524286,189436577584332156069410201230020,[(13,230309554599619941430371984725394),(127,189436577584332156069410201230020),(8191,2596485192636209709384415760037910),(56827,230309554599619941430371984725394),(98047,189436577584332156069410201230020),(131071,189436577584332156069410201230020),(249727,189436577584332156069410201230020)]⟩ else none
private def state476 : State := ⟨1202743,[13,98047,131071,499423,1202743],1,76904074365230871086630111455555791891104441799427788759175916421120,38469654978020104004500631692546002227167948029747776998631802831565⟩
private def state477 : State := ⟨1048573,[13,15607,98047,131071,150343,1048573],1,70384291623211383190440075153258802548537010566687025952836540170240,35208269042771358892682425510256098451740325585290287845365398416335⟩
private def pick477 (s : State) : Option Offer :=
  if s.den=35208269042771358892682425510256098451740325585290287845365398416335 then some ⟨6291437,39965221,39965221,32646715081835678953768231167791,[(13,63158011951865637145639911557656),(15607,41665043205827909252709758271661),(98047,39657562293899053538069675497226),(131071,22596017156411009310801464611240),(150343,25943953518038605071786986235078),(1048573,17028924570237630536979870944879)]⟩ else none
private def state478 : State := ⟨524287,[13,15607,98047,131071,150343,524287],1,67123819228029097794185317539113884712511478032725421336821760,33577317976689614259267047225377821526722818139786441044510395⟩
private def pick478 (s : State) : Option Offer :=
  if s.den=40384884155237596723033626180992597196515182457901163461197566013485 then some ⟨4194271,70379357,70379357,30883654423094064528571474815763,[(13,66483250634105492725929570850591),(15607,38339804523588053672420098978727),(98047,41420622952640667963266431849254),(131071,22458592931696346419592357584946),(524287,40564901414425672137713545389419),(1202743,70730496384396925997553218972172)]⟩ else 
  if s.den=169385148450672550045114970315778001636024930842883570771560576400945744435 then some ⟨9412511,45882843,45882843,17114495965629243546820324293623,[(13,35653037664880995765558269927026),(15607,17114495965629243546820324293623),(98047,33371204397199151139217856062309),(524287,40564901414425672137713545389419),(1202743,70730496384396925997553218972172),(4194271,20282570392060316055143472046468)]⟩ else none
private def state479 : State := ⟨150343,[13,15607,98047,131071,150343],1,128028524833734698856707224920490044999144512238932459520,64043773690153702569903597124051943929036611893459958085⟩
private def state480 : State := ⟨131071,[13,15607,18793,98047,131071],1,851570563732072439583270532382336807582241474478080,425984406923858793358544109962232654190994006328595⟩
private def state481 : State := ⟨98047,[13,15607,18793,98047],1,6496967801910953060785450228747076473863536640,3250027900327752083668730001008862785749662445⟩
private def state482 : State := ⟨18793,[13,383,15607,18793],1,66263134402649243847762832783402787143680,33147652659721889335407814629808793596435⟩
private def pick482 (s : State) : Option Offer :=
  if s.den=4344695981762407757081237671343668385478331885 then some ⟨238991,3104965,524286,865385010543693560681496401286239,[(13,696420843609170521357005516462352),(383,433821700522497891289554474576538),(15607,1362704754379816922215579639790671),(18793,696420843609170521357005516462352),(131071,219185959855224431491739589613261)]⟩ else 
  if s.den=342461451922951383104705368092627224970910054767473161285 then some ⟨524287,2986679,2986679,865385010543693560681496401286239,[(13,227866715452807927107917929869108),(383,433821700522497891289554474576538),(15607,227866715452807927107917929869108),(131071,227866715452807927107917929869108),(150343,565844323921403698321626096755195),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=138964350422747135187610448969994367975920852933600026859388585 then some ⟨786431,6674197,6674197,108173126317961695085187050160780,[(383,433821700522497891289554474576538),(131071,162260592151167408613834878265715),(150343,565844323921403698321626096755195),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=171033125703716148604301269048924166576646812282135748628438555 then some ⟨524287,7163297,7163297,865385010543693560681496401286239,[(13,115988084836008229798047502400999),(383,454802593301290438570633992142685),(131071,162260592151167408613834878265715),(150343,565844323921403698321626096755195),(499423,106975610814606951728533935472166),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=109285873067311452272727672993921640801671412293424002723055824290135 then some ⟨786431,23083537,23083537,29482688629644448635698645959826,[(383,433821700522497891289554474576538),(131071,162260592151167408613834878265715),(150343,565844323921403698321626096755195),(405781,838588316134206869395669100083219),(524287,649039583206376793321535588270083),(786431,29482688629644448635698645959826)]⟩ else none
private def state483 : State := ⟨15607,[127,383,15391,15607],1,5774473154755807775950721925387386880,2888911761180675036535482931963170385⟩
private def state484 : State := ⟨1951,[13,37,127,383,1951],1,24036435029069664285181870080,12026742385394643613802200105⟩
private def pick484 (s : State) : Option Offer :=
  if s.den=2123896498989036287269034063548971205 then some ⟨36767,303331,131070,2243637260424674454397174093196991,[(13,2243637260424674454397174093196991),(383,6941279948614700517377039500474639),(1951,2725245804769535118196540267587422),(18793,4526777173656575853232956957227764)]⟩ else none
private def state485 : State := ⟨75181,[2297,6343,8191,75181],0,4156259843891092465112811404101747563602903040,2079099857434005364980347572102295607464301005⟩
private def state486 : State := ⟨123127,[61,127,8191,9187,123127],0,4036482524874891793334952651794518569721528320,2019214762389448700013204607611680404768287515⟩
private def pick486 (s : State) : Option Offer :=
  if s.den=2800909029833783106812017671068669796927106078082440260810421431791196396608465 then some ⟨524287,16255673,16255673,41866290853776212582939458419442,[(127,41866290853776212582939458419442),(123127,172729447872108846745748979296148),(131071,162260592151167408613834878265715),(293983,289372732686644423408664800427720),(499711,41866290853776212582939458419442),(524221,41866290853776212582939458419442),(524287,649039583206376793321535588270083)]⟩ else none
private def state487 : State := ⟨67108351,[13,61,9187,37591,1048573,33548287,67108351],0,212784219012967562767340815244954837752811263798855718168811218497101228933120,106440757303453720351222997033705334771707767894201686201595935247810328421965⟩
private def state488 : State := ⟨33548287,[13,61,9187,37591,131071,1048573,33548287],0,3170756137968751829389891965234891146675919918266741495437277590978560,1586103006814363839028364696872157308286531550957073676293967277601715⟩
private def pick488 (s : State) : Option Offer :=
  if s.den=53264574036513575407681362676673221870624020399068150553720872104178207496733708751795 then some ⟨511703623,13958927709,2147483646,48754800370739345801618780693,[(61,332498518417543057419157091566),(9187,141295756972634040542069224079),(131071,141295756972634040542069224079),(1048573,316913557049165736464488099147),(33548287,48754800370739345801618780693),(109051903,48754800370739345801618780693),(307945471,48754800370739345801618780693)]⟩ else none
private def state489 : State := ⟨1048573,[13,61,9187,16381,37591,131071,1048573],0,94513202520759087002886465182214101258339022195908819413893120,47278211457245606579804348784549187512510893654781052644922445⟩
private def pick489 (s : State) : Option Offer :=
  if s.den=47278211457245606579804348784549187512510893654781052644922445 then some ⟨73377631,759765481,759765481,895756323314558333990366186252,[(13,6240741530962723849848572240983),(61,1330004229894245948244147521536),(9187,1130564450878547136120802554279),(16381,1130564450878547136120802554279),(37591,2210017032696980172907720366413),(131071,1330004229894245948244147521536),(1048573,895756323314558333990366186252)]⟩ else 
  if s.den=3172762809125059659565419749559950252354397942708719709044933806838195 then some ⟨109051903,1108314051,1108314051,614054051942969481424312660694,[(13,850473493332614919954903867286),(61,786442295920909786799741203402),(9187,1117768286365075633351123118467),(16381,1143360615392018638890481990091),(37591,2210017032696980172907720366413),(1048573,805567357219043329734358864482),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=345995822102713520864141176683295987604577326071670858964956344144739577835085 then some ⟨300984493,1544280771,1544280771,440700128255289223520836817351,[(61,777268232232465470723171788129),(9187,440700128255289223520836817351),(16381,552969419126072358011933610646),(37591,2210017032696980172907720366413),(1048573,664998941361682336232074994834),(67108351,1267660295320767004035539524237),(109051903,440700128255289223520836817351)]⟩ else none
private def state490 : State := ⟨524287,[13,61,9187,16381,37591,131071,524287],0,90134985724192176234473165634675379380319388231931002880,45088144990616396359437396141755688457084908399111032465⟩
private def pick490 (s : State) : Option Offer :=
  if s.den=189111898977937623374893846952877773180585975836047829248008015 then some ⟨4811647,47204517,47204517,14417364631479587576899668624161,[(13,14417364631479587576899668624161),(61,85119641923893259356547862563745),(9187,15193402915128650490439472411404),(16381,20286125313283573620623992977273),(37591,15118382132984019221345077650530),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=216948237579664411693697868833290333097467228243857402027119855 then some ⟨4811647,45384047,45384047,14995681937352940933776778762448,[(13,24963159782400527214582835946625),(61,85119641923893259356547862563745),(9187,15833070318817542991100731993732),(16381,20286125313283573620623992977273),(131071,24963159782400527214582835946625),(524287,40564901414425672137713545389419),(4811647,14995681937352940933776778762448)]⟩ else 
  if s.den=722746153506791207575558930239885697641604857176425069389573799654865 then some ⟨7995391,63874593,63874593,10654701687756772507759841457832,[(61,23862255462056134298608566256939),(16381,20286125313283573620623992977273),(37591,13237050661122611686775164067366),(524287,40564901414425672137713545389419),(3821791,10654701687756772507759841457832),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=739325971913984954892082623589938397771893190849923054675405158345945 then some ⟨7995391,63135113,63135113,10779496567019321354928900101336,[(61,24225387555321706966341136209245),(9187,13724977633650733201676792663176),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3909463,21760174522761373251565998897916),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=829130821847823231631269271826249495418902375697320024350628417760305 then some ⟨4811647,120397373,120397373,5652654346884104580311309739820,[(61,85119641923893259356547862563745),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(3821791,5652654346884104580311309739820),(4811647,5652654346884104580311309739820)]⟩ else 
  if s.den=909939701381496631698937854009273478691046968873592029457690021350705 then some ⟨4811647,389322457,389322457,1748074691313984302032567350369,[(13,6887456073489997948700944576625),(61,85119641923893259356547862563745),(9187,9532623967061701724654812455513),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(4811647,1748074691313984302032567350369)]⟩ else 
  if s.den=3477599361282491393557315400011955297400135086218374155853134604387932212655 then some ⟨16777183,109158113,109158113,6234669280531415259319746713317,[(61,21279906488690295119593243647405),(16381,20286125313283573620623992977273),(524287,6234669280531415259319746713317),(3821791,6234669280531415259319746713317),(4194271,20282570392060316055143472046468),(4811647,6234669280531415259319746713317)]⟩ else 
  if s.den=5911200221907328082479563379907381156099814871082757142044242324392743539495 then some ⟨15990781,167636905,167636905,4059754824523137831295258134619,[(9187,4059754824523137831295258134619),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3909463,21760174522761373251565998897916),(4194271,20282570392060316055143472046468),(7995391,4059754824523137831295258134619)]⟩ else 
  if s.den=94524708195671485662080634983718732350718953744027602334615371320295319929229395595 then some ⟨15990781,601425565,601425565,1131585974137758721524831114992,[(9187,1131585974137758721524831114992),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3909463,21760174522761373251565998897916),(4194271,20282570392060316055143472046468),(15990781,1131585974137758721524831114992)]⟩ else none
private def state491 : State := ⟨37591,[13,61,9187,16381,37591],0,1311636671368500919699336600528846311212974080,656125120994977864133186181461764282102566545⟩
private def state492 : State := ⟨16381,[13,37,61,127,9187,16381],0,34891377723145906567869137064504317706240,17454314091005237001760692225845662049495⟩
private def pick492 (s : State) : Option Offer :=
  if s.den=2287754402222147419057775690733816770489359145 then some ⟨131071,2439877,524286,278934033904937391076168681807951,[(13,1251680911410570324864785546369902),(37,1511809297879545917173421360129211),(61,1361919380924690174154508044392821),(127,322727221127483103185759659343136),(9187,2314987767420715985763581494321205),(16381,278934033904937391076168681807951),(131071,278934033904937391076168681807951)]⟩ else none
private def state493 : State := ⟨31231,[13,37,127,8191,9187,31231],0,66519808878604135876430770894799099658240,33277314167400314803857406684902379065245⟩
private def state494 : State := ⟨9187,[13,37,61,127,8191,9187],0,2129860683869241030879571301703352320,1065521890666335205528398280071159395⟩
private def pick494 (s : State) : Option Offer :=
  if s.den=16399447419245565148287577928575214248445 then some ⟨131071,843055,524286,807260183311737581684171512965983,[(61,1361919380924690174154508044392821),(127,807260183311737581684171512965983),(8191,2596485192636209709384415760037910),(9187,2314987767420715985763581494321205),(15391,1381829270150609991526566394313895)]⟩ else 
  if s.den=16508130652093531339251474553142472506735 then some ⟨131071,832337,524286,817655269250167812949261194520413,[(13,1395296877641491810001672430276082),(37,1368193331648624432036534476223031),(8191,2596485192636209709384415760037910),(9187,2314987767420715985763581494321205),(15493,844758815243035190914399148573464)]⟩ else 
  if s.den=2149491972687935469551201126676281906757934595 then some ⟨262111,7504873,524286,90683044715330549487879303868772,[(61,1361919380924690174154508044392821),(127,145825134013916657008786219231475),(8191,649117583396643152748686355676436),(9187,2314987767420715985763581494321205),(15391,1381829270150609991526566394313895),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=563405490453207453859534878514246926862228994630045 then some ⟨293983,2940057,524286,231480115467787504435032795236126,[(61,1361919380924690174154508044392821),(127,231480115467787504435032795236126),(9187,231480115467787504435032795236126),(15391,1381829270150609991526566394313895),(131071,231480115467787504435032795236126),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=567139319315934187684086405874941695658275213683535 then some ⟨293983,1441701,524286,472056781428241311427785105832303,[(13,844758815243035190914399148573464),(37,500535962968919656304424313263447),(9187,500535962968919656304424313263447),(15493,844758815243035190914399148573464),(131071,472056781428241311427785105832303),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=165631636299905286907987642190253854299738666528324519235 then some ⟨492511,3484545,524286,195309497751321026684043172024909,[(61,1361919380924690174154508044392821),(127,195309497751321026684043172024909),(15391,195309497751321026684043172024909),(131071,195309497751321026684043172024909),(262111,1298242596318104854692207880018955),(293983,289372732686644423408664800427720)]⟩ else 
  if s.den=166729318510456280297930773858332984514706722144326669905 then some ⟨293983,3405245,524286,199857788159699794560082817789480,[(13,773096753879877888633664254770829),(37,199857788159699794560082817789480),(15493,916420876606192493195134042376098),(131071,199857788159699794560082817789480),(262111,1298242596318104854692207880018955),(293983,289372732686644423408664800427720)]⟩ else none
private def state495 : State := ⟨131071,[13,2297,8191,18793,31231,131071],0,167607942836040910712442790586784897033101346078720,83842941019288877835171814290752755652465494724285⟩
private def pick495 (s : State) : Option Offer :=
  if s.den=43957764018179907893568724999055890002764176832511209795 then some ⟨524287,36918745,36918745,18434124286778354110540572678285,[(13,222853786958314626077824197572477),(2297,133257364535366468351855230769672),(8191,649117583396643152748686355676436),(18793,18434124286778354110540572678285),(31231,101501511214104338732467276212750),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state496 : State := ⟨150343,[13,2297,8191,31231,150343],0,192251957380231740418636313690029819942814550589440,96170772189599131465947738827922588086293839776405⟩
private def pick496 (s : State) : Option Offer :=
  if s.den=55431591079729222897027674336596609823937651585243544519404692078785 then some ⟨1048573,6502463,6502463,104662607667567954931346662774327,[(13,178107286394014282391410586707371),(2297,178003865099666812038268841634778),(31231,104766028961915425284488407846920),(150343,565844323921403698321626096755195),(1048447,324558791698321576374343177838218),(1048573,104662607667567954931346662774327)]⟩ else none
private def state497 : State := ⟨9397,[13,61,2297,8191,9397],0,2178540564541045625621050401981726720,1089878002241379332355541377797832245⟩
private def pick497 (s : State) : Option Offer :=
  if s.den=639675756035193733435861588686687029567680835 then some ⟨262111,3639353,524286,187001572488812414439255882807614,[(13,696420843609170521357005516462352),(2297,187001572488812414439255882807614),(8191,649117583396643152748686355676436),(18793,696420843609170521357005516462352),(31231,187001572488812414439255882807614)]⟩ else none
private def state498 : State := ⟨30781,[2297,8191,15493,30781],0,1701710389649857788581077394071187165848535040,851282575481199782156363658631577834540438255⟩
private def pick498 (s : State) : Option Offer :=
  if s.den=6868881480695629380326997598887852080428975661781744905 then some ⟨131071,7942189,524286,85689818492342215342237412741442,[(2297,85689818492342215342237412741442),(8191,2596485192636209709384415760037910),(15493,343181910886014399121552605394749),(61561,1381896609937900624437545869047113),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=109181136969037425512077471872856142787155893452518331855013239635175335 then some ⟨524287,9061817,9061817,75102458352654542342529010998958,[(2297,75102458352654542342529010998958),(8191,649117583396643152748686355676436),(15493,343181910886014399121552605394749),(131071,162260592151167408613834878265715),(246241,75102458352654542342529010998958),(524287,649039583206376793321535588270083)]⟩ else none
private def state499 : State := ⟨15391,[61,127,2297,8191,15391],0,3568003444287696772670696721355898880,1785071015483353123793140081482008735⟩
private def state500 : State := ⟨9187,[13,37,61,127,9187],0,259992759261381961777291418664960,130084469621088414787986604818845⟩
private def state501 : State := ⟨2297,[13,37,61,127,2297],0,28296991647951889614420049920,14159624428114554782626167935⟩
private def state502 : State := ⟨8191,[127,383,2927,3847,8191],0,1136544178075976517665339425601617920,568555118514528371439071807089686545⟩
private def state503 : State := ⟨2927,[13,37,127,383,2927],0,36054652543604496427772805120,18043195777575664714299866585⟩
private def pick503 (s : State) : Option Offer :=
  if s.den=37261268518789824820872371268616939465685 then some ⟨16381,320617,131070,2122672016274486153032275939402891,[(127,2122672016274486153032275939402891),(383,6941279948614700517377039500474639),(2927,14532665681013814369565432732511989),(15391,22110615134563902759153645707067461),(16381,2122672016274486153032275939402891)]⟩ else none
private def state504 : State := ⟨16381,[383,3301,4513,16381],1,24631209105266273007020687392876296929280,12321935556921591320272444906004538212665⟩
private def pick504 (s : State) : Option Offer :=
  if s.den=22360097900071881037164774318612400183263232596107189935 then some ⟨524287,3836391,3836391,880915088613508772515820619334234,[(383,433821700522497891289554474576538),(4513,177397125017204171036463492606342),(16381,177397125017204171036463492606342),(26407,192927203087019382870787710654337),(131071,177397125017204171036463492606342),(524287,649039583206376793321535588270083)]⟩ else none
private def state505 : State := ⟨27077,[383,8191,26407,27077],0,1075154568860003840184609682731499802025000960,537846235450665030549008099257676580027752135⟩
private def state506 : State := ⟨4513,[383,3301,4513],1,183539213327597322773613112197120,91833597314110289032610904804115⟩
private def state507 : State := ⟨7255477,[61,16381,24571,52813,131071,7255477],0,107130999722639445042520643791691578434005616734931264162839981205749760,53589998227514938110648543717293620160674119802021099606284588288915035⟩
private def state508 : State := ⟨131071,[37,61,16381,24571,52813,98047,131071],0,14765532983855708065343268050939108137879491431843810175268945920,7386144043667278955008546470107150799413204645541719670020949455⟩
private def pick508 (s : State) : Option Offer :=
  if s.den=7386144043667278955008546470107150799413204645541719670020949455 then some ⟨7995391,295253593,295253593,2305017618674252431287937670800,[(37,2305017618674252431287937670800),(61,21279906488690295119593243647405),(16381,20286125313283573620623992977273),(24571,7094745444750553785009829690844),(52813,6292144076096811723235651516529),(98047,2305017618674252431287937670800),(131071,10141282475904666512092000695347)]⟩ else none
private def state509 : State := ⟨52813,[37,61,383,16381,24571,52813],0,1148948235537902187222854590831405822188011615755960320,574747181527512141763615795588261479364603616562411215⟩
private def pick509 (s : State) : Option Offer :=
  if s.den=574747181527512141763615795588261479364603616562411215 then some ⟨131071,3541341,524286,192177125513153612410312707774693,[(37,254375207948111460243021013690367),(61,1361919380924690174154508044392821),(383,496019782957455739122262780492212),(16381,192177125513153612410312707774693),(24571,865561109850149346823291254738877),(52813,192177125513153612410312707774693)]⟩ else 
  if s.den=39495948904323300881052615614685485238425967382960535056006543055 then some ⟨524287,9372505,9372505,72612896321941351530540577451123,[(37,194593093352505329803134948528582),(61,85119641923893259356547862563745),(383,555801897553061869562148845653997),(16381,72612896321941351530540577451123),(24571,865561109850149346823291254738877),(52813,72612896321941351530540577451123),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state510 : State := ⟨26407,[37,61,383,16381,24571,26407],0,21754614979700499625532142818786795588063990906880,10882683837833717868017643299722823535201628700555⟩
private def state511 : State := ⟨16381,[37,61,383,3301,6143,16381],0,33525509247398312218683009158580409466880,16772357661460078768099629749077305171815⟩
private def state512 : State := ⟨8191,[37,61,383,3301,6143,8191],0,2046484510279472116877243874898083840,1023890950580555446437923798857048115⟩
private def state513 : State := ⟨28411,[61,383,16381,26407,28411],0,29084690488310210845096695356239706450913059143680,14549933213773028652368867713570162809202506241355⟩
private def state514 : State := ⟨8191,[61,383,3301,7103,8191],0,2366247715010639635139313230350909440,1183899954740954799942792242109980915⟩
private def state515 : State := ⟨3301,[37,61,383,3301],1,40659994091182393170937774080,20348680991382736324531554355⟩
private def pick515 (s : State) : Option Offer :=
  if s.den=2730320309532814385170052050964887705 then some ⟨16381,114983,114983,8744129199798269237256984757538498,[(37,5918829164675447039360159457167899),(61,21792018374699869578186013924544875),(383,9766579983737522715273864800845238),(3301,25773109666056082970792593155477408),(16381,5918829164675447039360159457167899)]⟩ else none
private def state516 : State := ⟨6143,[13,37,61,127,383,6143],0,75655664353793041684506869760,37867902856729521127415128265⟩
private def pick516 (s : State) : Option Offer :=
  if s.den=310175992299471507554657315618615 then some ⟨15391,75097,75097,9062475649385154226224073063684787,[(13,9062475649385154226224073063684787),(37,9062475649385154226224073063684787),(61,28329809248078120873978298563128741),(127,15600266522763405522016357702268653),(383,9062475649385154226224073063684787),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=4773918697481165972773730744686103465 then some ⟨15493,154425,131070,4407089097243820151703087031656380,[(61,21792018374699869578186013924544875),(127,4407089097243820151703087031656380),(383,6941279948614700517377039500474639),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481),(15391,22110615134563902759153645707067461)]⟩ else none
private def state517 : State := ⟨383,[13,37,61,127,383],1,12313747453416836211671040,6164398967398587193132855⟩
private def pick517 (s : State) : Option Offer :=
  if s.den=50492591941961827698951215305 then some ⟨8191,56071,56071,18966894729394885903882016634616147,[(13,22110615134563902759153645707067461),(37,42116738558983272022837686132213768),(61,26792270576525964284046433480379488),(127,30314586881829512877838049804731361),(383,12137552992489467406087803229183294),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=194245001200727151157865325278335 then some ⟨15493,83705,83705,15306023360088493987223087639491425,[(61,21792018374699869578186013924544875),(127,8130514710493721126895038705734860),(383,9255354591767895976265424779191868),(3847,14181183478814319137852701566034417),(8191,41548518549565135954013993581412481)]⟩ else none
private def state518 : State := ⟨131071,[443,6091,6343,8191,131071],0,900429870971426627679631839392934050628894720,450424955504816482780261937483445723739488245⟩
private def state519 : State := ⟨6091,[13,61,443,6091],0,132186422713397252167818144645120,66143046468429227779132401065315⟩
private def state520 : State := ⟨524287,[127,443,1663,1951,524287],1,24246275798954165710193907746167848960,12128701260130716970517843794032878605⟩
private def state521 : State := ⟨262111,[61,127,1663,131071,170047,262111],0,3013759477532866547850725821846672539092380884664320,1507569197787626787180381317146196876010499403877485⟩
private def state522 : State := ⟨1048573,[61,127,1663,131071,170047,1048447,1048573],0,6627314537111587143121165568792703136707387994943792726000271360,3315173403252350737711203596721085571655694600059148998185733095⟩
private def state523 : State := ⟨1048447,[61,127,1663,131071,170047,524287,1048447],0,6320311715827006146558245358737393008702664757035548016640,3161604774538683274994877415994008592301818376077916366515⟩
private def pick523 (s : State) : Option Offer :=
  if s.den=3161604774538683274994877415994008592301818376077916366515 then some ⟨3405823,173165365,173165365,3930143500935518640963504537201,[(61,85119641923893259356547862563745),(127,43359562049727504158491316005808),(1663,57339081546770044373749043791297),(131071,162260592151167408613834878265715),(170047,3930143500935518640963504537201),(524287,40564901414425672137713545389419),(1048447,3930143500935518640963504537201)]⟩ else 
  if s.den=22579063381406979376669982836559245690357783133254833626105508329762585 then some ⟨4194271,452970133,452970133,1502449464679996742581589181430,[(61,85119641923893259356547862563745),(127,7831427183055820881391872516920),(131071,12610843623420543400810824358523),(170047,1502449464679996742581589181430),(524287,40564901414425672137713545389419),(2096893,1502449464679996742581589181430),(3405823,1502449464679996742581589181430)]⟩ else 
  if s.den=27806116391778795550198875743653790576005455779733675028854751561599545 then some ⟨6758431,405979237,405979237,1676353546725535934062433874823,[(61,85119641923893259356547862563745),(127,5361866035539943992673048853744),(1663,21810946680098361096649600302409),(170047,1676353546725535934062433874823),(524287,40564901414425672137713545389419),(2096893,1676353546725535934062433874823),(4194271,20282570392060316055143472046468)]⟩ else none
private def state524 : State := ⟨170047,[61,127,1663,8191,131071,170047],0,11497983600647305532942886330449092521869967360,5751644142319959052387657584558438508916067635⟩
private def pick524 (s : State) : Option Offer :=
  if s.den=3015512252444504371699167832035390050524078352151245 then some ⟨1689607,16355073,16355073,41611843239212501645620855062129,[(61,85119641923893259356547862563745),(127,50349321798248774266120179898552),(1663,199823929096082216547649646653154),(8191,41611843239212501645620855062129),(131071,162260592151167408613834878265715),(170047,41611843239212501645620855062129),(524287,41611843239212501645620855062129)]⟩ else 
  if s.den=1506884643181295724086162856514236797537437717431850790195 then some ⟨16777183,180000045,180000045,3780914242781866676348604328758,[(127,7040951286676782223229650254427),(1663,12488988692968542870679660711749),(8191,3780914242781866676348604328758),(131071,13401319519799582058973046621016),(170047,3780914242781866676348604328758),(499711,10639974203868356764326386018562),(524287,3780914242781866676348604328758)]⟩ else 
  if s.den=3161984729082491282545711511140845051448184409950287423385 then some ⟨3405823,57716485,57716485,11791513877566815216254926384785,[(61,85119641923893259356547862563745),(127,45339605396983001325922842939740),(1663,55359038199514547206317516857364),(8191,11791513877566815216254926384785),(131071,162260592151167408613834878265715),(170047,11791513877566815216254926384785),(1048573,11791513877566815216254926384785)]⟩ else 
  if s.den=25281279418542300540111062011542092857619541936456450735796120685 then some ⟨33292033,512838037,512838037,1327055882638980085883819134234,[(127,1327055882638980085883819134234),(1663,12488988692968542870679660711749),(8191,3122628296164959221420928847827),(131071,10141282475904666512092000695347),(170047,1327055882638980085883819134234),(499711,10639974203868356764326386018562),(16777183,1327055882638980085883819134234)]⟩ else none
private def state525 : State := ⟨524287,[127,1663,2657,131071,499711,524221,524287],0,2434120085461198690683621484746165472714138686097391430276218880,1217616976079886087482980107740164519334099454784736118830897735⟩
private def state526 : State := ⟨262111,[61,127,1663,2657,131071,262111],0,17722992787523914117488743306870251570688163840,8865603026149398620266051839469069586705436755⟩
private def pick526 (s : State) : Option Offer :=
  if s.den=2436642331427337175853603598360181223415332972027304019385 then some ⟨1048573,30520105,30520105,22298898835435753806441662466874,[(61,85119641923893259356547862563745),(127,125683285655120095894564866409238),(1663,277111646324215279883426697815521),(2657,22298898835435753806441662466874),(131071,162260592151167408613834878265715),(524221,22298898835435753806441662466874),(524287,40564901414425672137713545389419)]⟩ else none
private def state527 : State := ⟨8191,[61,127,1663,2657,8191],0,515869949679977046440312874530242560,258057461510160049652382484015354355⟩
private def pick527 (s : State) : Option Offer :=
  if s.den=17733404602518741122743522861534693646604046835 then some ⟨524287,4454437,4454437,152783558021333992809135972708456,[(61,152783558021333992809135972708456),(127,177877280452293576019738945140030),(1663,224917651527041799758252619084728),(2657,152783558021333992809135972708456),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=8861577347329242645187288552660363296838154847964685 then some ⟨524287,35522281,35522281,19158812854441327315854215974012,[(127,126660162340750966748231048735078),(1663,276134769638584409029760515489680),(2657,19158812854441327315854215974012),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(499711,19158812854441327315854215974012),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=11496705168811527523908132664847577248494615265252045 then some ⟨524287,4087165,4087165,166512664363165403629838583679283,[(127,184741833623209281430090250625444),(1663,218053098356126094347901313599315),(8191,649117583396643152748686355676436),(170047,166512664363165403629838583679283),(499711,166512664363165403629838583679283),(524287,649039583206376793321535588270083)]⟩ else none
private def state528 : State := ⟨340063,[127,1663,31231,131071,340063],0,931691671896101733726703404381829110003080091402240,466060246451402820945686378034111572854825948806905⟩
private def state529 : State := ⟨3405823,[127,2927,28351,131071,524221,1048573,3405823],0,543304502062188308433480738511740590467009407374269263390488092334547271680,271776611544800372198712374208385241550199702020588177009443292907937432315⟩
private def state530 : State := ⟨524287,[127,1663,2927,28351,131071,524221,524287],0,152132505341324918167726342796635342044633667881086964392263680,76101170193072513725997321871012231934887393149519090603778985⟩
private def pick530 (s : State) : Option Offer :=
  if s.den=76101170193072513725997321871012231934887393149519090603778985 then some ⟨3405823,40162357,40162357,16945338488024418659660567602234,[(127,81093246954761928637152746258173),(1663,35460834705481661790362707512021),(2927,33332343107665446510720353266235),(28351,187538884463854299295920945994363),(131071,162260592151167408613834878265715),(524221,16945338488024418659660567602234),(524287,40564901414425672137713545389419)]⟩ else none
private def state531 : State := ⟨2927,[127,443,1663,2927],0,69369151493895051127034877050880,34706487514626606725867207341955⟩
private def pick531 (s : State) : Option Offer :=
  if s.den=1744968667728275564322852746038869154561283405 then some ⟨131071,2741969,524286,248202927838307773328855729172554,[(127,248202927838307773328855729172554),(443,1500263946039452696970546954265672),(1663,248202927838307773328855729172554),(8191,2596485192636209709384415760037910),(46831,248202927838307773328855729172554),(131071,248202927838307773328855729172554)]⟩ else 
  if s.den=553849378857488838597677467793320391966747605658435 then some ⟨524287,4790129,4790129,142076493940325391430324572650035,[(127,172523748411789275330333245110820),(1663,230271183567546100447658319113939),(2927,142076493940325391430324572650035),(8191,649117583396643152748686355676436),(28351,187538884463854299295920945994363),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=152221357658049992150658195276902125394939688598836523892931305 then some ⟨1048573,26213893,26213893,25961986410865296769417240501575,[(127,138850219406402834376007838961728),(1663,263944712572932541401983725263031),(2927,39696154132874865626199339172558),(28351,187538884463854299295920945994363),(131071,162260592151167408613834878265715),(262111,25961986410865296769417240501575),(1048573,25961986410865296769417240501575)]⟩ else none
private def state532 : State := ⟨786271,[1663,15493,16381,56701,131071,524287,786271],0,646014360945781296508886499980600366230375871435606897280646548196624957440,323155242066836062621628245232488647929597300735488030826114754038875614995⟩
private def pick532 (s : State) : Option Offer :=
  if s.den=2459280975466812584854474571859439275561085658197854920700608793260860014950012550990995 then some ⟨4194271,207260513,207260513,3283619846303656147597922884923,[(1663,12488988692968542870679660711749),(15493,3283619846303656147597922884923),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(786271,3283619846303656147597922884923),(1814431,3283619846303656147597922884923),(4194271,20282570392060316055143472046468)]⟩ else none
private def state533 : State := ⟨131071,[1663,15493,16381,24571,56701,131071],0,1567109865450094687761815688457348622744348282516346871260119040,783916594630269505993548193495999606374742753766376531706736435⟩
private def pick533 (s : State) : Option Offer :=
  if s.den=783916594630269505993548193495999606374742753766376531706736435 then some ⟨786271,7414081,7414081,91793539056543478136636113749437,[(1663,199823929096082216547649646653154),(15493,343181910886014399121552605394749),(16381,91793539056543478136636113749437),(24571,91793539056543478136636113749437),(56701,375084590665871335310124510101540),(131071,162260592151167408613834878265715)]⟩ else none
private def state534 : State := ⟨8191,[61,127,443,1663,6143,8191],0,1192439793391188477550520053090222080,596630404989429124958443959091577645⟩
private def state535 : State := ⟨1663,[61,127,443,1663],1,23691650100373992871255080960,11857358221601163896777317165⟩
private def pick535 (s : State) : Option Offer :=
  if s.den=97123621193135133478503004898515 then some ⟨10631,162509,131070,7015438980369393934665377493746640,[(61,29390905616375022082680936989698119),(127,14539170154466504313313719275699276),(443,24005810717526522995652529624816100),(1663,4263014794429336066039119634082938),(8191,41548518549565135954013993581412481)]⟩ else none
private def state536 : State := ⟨340063,[13,127,1951,8191,131071,340063],0,286674360583415918069754893655947418462486181969920,143402960168251664235817748923461838575139430637785⟩
private def state537 : State := ⟨4194271,[13,127,1951,10627,1048573,2096893,4194271],0,4273435564011425308783418121777432862577801035784215282660257320234165207040,2137694960351447684074027343750149141806194405283402513028620146466390307745⟩
private def state538 : State := ⟨2096893,[13,127,1951,10627,131071,1048573,2096893],0,1018874208447002318586734031979192780672736779060636811980781723320320,509670204989483913670343986773899240608485814408130164462100838612095⟩
private def state539 : State := ⟨4194271,[127,1951,524287,1105207,2096893,4194271],0,4504245930978585529175722434023152413834299083476226765224369164581003591680,2253153031830060892825204862707766729229341877084431356917279184392197617955⟩
private def state540 : State := ⟨1105207,[127,1951,131071,524287,1048447,1105207],0,512140388606213656685992859883179850714059540094252861892853760,256187497845128783499788313033181573409730578797655147086705985⟩
private def state541 : State := ⟨1048447,[13,127,1951,10627,131071,524287,1048447],0,463388238780585787187563662118967516263055949734577438720,231800466197851428284283679919853541834000851241129622855⟩
private def state542 : State := ⟨524287,[13,127,1951,8191,10627,131071,524287],0,441975413926666641729073508766259763252975779184640,221089350437219457239406169238744106124583170385465⟩
private def state543 : State := ⟨131071,[13,127,1951,8191,10627,131071],0,843001201489766391237399117977637793069793280,421695274605739713628997417900394452131338695⟩
private def state544 : State := ⟨10627,[13,127,1951,8191,10627],0,6431588756483203058146660751172163338240,3217304168013822383509681149151181055545⟩
private def pick544 (s : State) : Option Offer :=
  if s.den=421237193709024142625181652886480223620585647403705 then some ⟨524287,30345013,30345013,22427564418636990761109550846577,[(13,307890444786708055750126770422680),(127,22427564418636990761109550846577),(8191,649117583396643152748686355676436),(10627,307890444786708055750126770422680),(249727,22427564418636990761109550846577),(524287,649039583206376793321535588270083)]⟩ else none
private def state545 : State := ⟨249727,[443,3301,6143,8191,131071,249727],0,151187952749562237143947077076578254645924808622080,75628944464967160982360279870477164911790760262305⟩
private def state546 : State := ⟨453631,[1951,3301,6143,131071,262111,453631],0,71984755572708612593777531629508408858703930467800842240,36008954492174898925069921675851187224259741261837626815⟩
private def state547 : State := ⟨524221,[443,1951,3301,6143,131071,524221],0,83186354877602228923742692724243785951448512974595031040,41612346009956148696625846581993702409863227654242727165⟩
private def pick547 (s : State) : Option Offer :=
  if s.den=95950324686817247659446378196112104968026086899721983727639146454755623465 then some ⟨4194271,70578873,70578873,9642612653249321888814365381884,[(443,27057457751946206388962223100883),(1951,30224904077582421414692198816836),(3301,22611921654483641775925340476169),(6143,27047617235871534684335614133289),(524221,9642612653249321888814365381884),(1048573,9642612653249321888814365381884),(4194271,20282570392060316055143472046468)]⟩ else none
private def state548 : State := ⟨8191,[443,1951,3301,6143,8191],0,4618915539700768567791939425644975226880,2310552953916762424198883743826513541665⟩
private def pick548 (s : State) : Option Offer :=
  if s.den=158778475722305709554668594314803210546348782172705 then some ⟨524287,9697105,9697105,70182258915612126188872783667243,[(443,70182258915612126188872783667243),(1951,170326583947095645341641680685311),(3301,70182258915612126188872783667243),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=75516322975871766086696529084275288440467477920013472758849185 then some ⟨1048573,16874901,16874901,40329998608103059503978673111240,[(1951,170326583947095645341641680685311),(3301,40329998608103059503978673111240),(6143,432762391750938840960004740452178),(131071,162260592151167408613834878265715),(453631,40329998608103059503978673111240),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else none
private def state549 : State := ⟨15607,[443,3301,6143,15607],0,8800297087847851050548900214290377605120,4402490532508718246181416016347258801705⟩
private def state550 : State := ⟨28351,[1951,24571,26407,28351],0,10373129397961808430693719921973620225095269089280,5189067017218079532161295885391725154337345419805⟩
private def state551 : State := ⟨10631,[1951,3301,8191,10631],0,7992889000341564357546207677971578224640,3998614431562608063105702927009549969305⟩
private def state552 : State := ⟨453631,[15607,16381,26407,131071,453631],1,301822847696544410784953347561505963320753155533323464867840,150981472072427456921061321149424618237535424707432962928195⟩
private def state553 : State := ⟨131071,[443,15607,16381,26407,131071],1,665347346960850228345781046225808504075446960384901120,332828823586631991466767749887958755546987363534310845⟩
private def state554 : State := ⟨16381,[443,3301,15607,16381],1,192221955857497994546789444414006621236101120,96160176462655110470682969441829464547306885⟩
private def pick554 (s : State) : Option Offer :=
  if s.den=2539301779849333502199325174050390670300732912195 then some ⟨453631,3343093,524286,867826962292054840010211985656421,[(443,203573377660112036047680759961969),(15607,1362704754379816922215579639790671),(16381,203573377660112036047680759961969),(26407,206015329408473315376396344332151)]⟩ else 
  if s.den=2726237162892735036954332866645307149380697496635 then some ⟨340211,2894441,524286,1180674098129095330838746341938178,[(3301,235128210884891737964860646620034),(15607,1362704754379816922215579639790671),(16381,550417298470293508122110587271973),(28351,250052075635992951049108133787195)]⟩ else none
private def state555 : State := ⟨1048447,[52813,56701,499423,524287,1048447],1,7222523148760684941800522574785132033184420231026372119204505843066921287680,3612916751775221418664408376803239950102305389268991294540326314120352260295⟩
private def state556 : State := ⟨56701,[8191,15607,52813,56701],1,26308901840020204163164243778899645457138979258244981063680,13160544106544093591561262822394186651806308528169045816985⟩
private def pick556 (s : State) : Option Offer :=
  if s.den=13160544106544093591561262822394186651806308528169045816985 then some ⟨524287,28219729,28219729,865385010543693560681496401286239,[(8191,649117583396643152748686355676436),(15607,24116628966985364279251200990043),(52813,24116628966985364279251200990043),(56701,375084590665871335310124510101540)]⟩ else none
private def state557 : State := ⟨131071,[8191,15607,28351,52813,131071],1,60815498253591199606261926573805762219288919074048290324480,30422138526460571967681809481208945849965691347518474176435⟩
private def state558 : State := ⟨28351,[8191,15607,26407,28351],1,8785273408399148406656225543554412310667261378560,4394832107960958068546063610860303149606011769345⟩
private def pick558 (s : State) : Option Offer :=
  if s.den=249191375353494283444630352799390048885810473333630845 then some ⟨131071,2250125,524286,865444440095649442427159967548951,[(8191,2596544622188165591130079326300622),(15607,1362704754379816922215579639790671),(26407,302456411906839365336036537909466),(56701,375084590665871335310124510101540)]⟩ else 
  if s.den=32661762758957849225371144971768853097512064550312328484995 then some ⟨499423,1854185,524286,865385010543693560681496401286239,[(8191,649117583396643152748686355676436),(15607,367042519404415916926708615841212),(26407,367042519404415916926708615841212),(56701,375084590665871335310124510101540),(131071,367042519404415916926708615841212)]⟩ else 
  if s.den=60837081820609493930930921141436000379033938283750141410835 then some ⟨340211,2831981,524286,865385010543693560681496401286239,[(15607,1362704754379816922215579639790671),(28351,250052075635992951049108133787195),(52813,240314018293864586989372179708670),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=8561007298513200818311256179695305854241984751346914731530524445 then some ⟨524221,4760785,524286,898137546462703120977374820351960,[(15607,142952209318815474113355090570891),(26407,175704745237825034409233509636612),(56701,375084590665871335310124510101540),(131071,162260592151167408613834878265715),(262111,142952209318815474113355090570891)]⟩ else 
  if s.den=16312035542367005933682533335235715920518767813910634028961657885 then some ⟨499423,4195073,524286,888498884604117377714788646643297,[(8191,649117583396643152748686355676436),(26407,185343407096410777671819683345274),(56701,375084590665871335310124510101540),(131071,162260592151167408613834878265715),(499423,162229533035986960638527437988216)]⟩ else 
  if s.den=2241622595628856762986419701132825792504111217440676866651990617119643072445 then some ⟨524287,3776139,3776139,879499816085599102650213315371573,[(26407,194342475614929052736395014616998),(56701,375084590665871335310124510101540),(131071,180227670073023510767678100531664),(262111,180227670073023510767678100531664),(499423,180227670073023510767678100531664),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2352926554650376376637647689729049462624464004497127820931701530159957413015 then some ⟨524287,3738991,3738991,878604508034861259555913582358235,[(15607,182018286174499196956277566558341),(26407,195237783665666895830694747630337),(56701,375084590665871335310124510101540),(131071,182018286174499196956277566558341),(524221,182018286174499196956277566558341),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1175105638703154921149503922147551069772297686517969067713173173297076411080190345 then some ⟨524287,9441413,9441413,933572184985533794467044481602275,[(26407,140270106714994360919563848386296),(56701,375084590665871335310124510101540),(131071,162260592151167408613834878265715),(499423,95513480922576174037057827089870),(524221,72082932273154127134015768070260),(524287,649039583206376793321535588270083)]⟩ else none
private def state559 : State := ⟨131071,[1951,16381,52813,56701,131071],1,3619364414243756418094348342257274486388052702454740686827683840,1810512125853899060534156467146381742381232608376482399889702605⟩
private def state560 : State := ⟨52813,[1951,16381,28351,52813],1,486994445850801996766712105198232042026368767476367360,243615045558834688760467295494705079856716281753606255⟩
private def pick560 (s : State) : Option Offer :=
  if s.den=31930867636442021490523208887786489521899659765726925449105 then some ⟨249727,1685347,524286,1346472195242985343741058010203898,[(1951,403812825395527999235023538098408),(16381,634759605725611638757192033011160),(28351,653953229764736142772416652103315),(52813,403812825395527999235023538098408),(131071,403812825395527999235023538098408)]⟩ else 
  if s.den=7242089943065690936593688090353892505343129300515604733243604685 then some ⟨524287,9048225,9048225,865385010543693560681496401286239,[(1951,170326583947095645341641680685311),(16381,75215275243694418178896879207087),(52813,75215275243694418178896879207087),(56701,375084590665871335310124510101540),(524287,649039583206376793321535588270083)]⟩ else none
private def state561 : State := ⟨8191,[443,1951,3301,8191],1,751776617789838634080719307559403520,376127780224118903499736894648626655⟩
private def state562 : State := ⟨1951,[13,127,443,1951],1,27792128002361799329741537280,13910827354385971595076696205⟩
private def pick562 (s : State) : Option Offer :=
  if s.den=113943586859775493335273218615155 then some ⟨10631,66321,66321,10261677807057748328987036004637090,[(13,10261677807057748328987036004637090),(127,10261677807057748328987036004637090),(443,24005810717526522995652529624816100),(1951,43609171718690050424628297761344126),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=619309132471231740905971835999948829812157995 then some ⟨138163,1847969,524286,368277137680273276730696897439047,[(13,368277137680273276730696897439047),(127,368277137680273276730696897439047),(2657,4002239004986162138049405542403447),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(131071,368277137680273276730696897439047)]⟩ else none
private def state563 : State := ⟨443,[13,61,127,443],1,14237770493013216869744640,7130101155502804507983955⟩
private def pick563 (s : State) : Option Offer :=
  if s.den=564288063924139431339687283770645935 then some ⟨8191,136945,131070,4969620897746372097752741720132436,[(443,24005810717526522995652529624816100),(2927,14532665681013814369565432732511989),(3301,25773109666056082970792593155477408),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=1184291621689780842746736926615332415 then some ⟨8191,52907,52907,12863415688696711719181756948296756,[(61,21792018374699869578186013924544875),(443,24005810717526522995652529624816100),(3301,25773109666056082970792593155477408),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else none
private def state564 : State := ⟨524287,[13,37,487,761,524287],1,6251780605320903401918663680327680,3127336922376314324674826147984665⟩
private def state565 : State := ⟨761,[13,37,487,761],1,11924325190202528766476943360,5964933180445661106750360295⟩
private def state566 : State := ⟨5843,[13,127,887,5843],0,81208598022901177641504771932160,40623789430428549395611654488395⟩
private def state567 : State := ⟨131071,[127,887,6143,50647,131071],0,566780943076352577641492787474419637288960,283521109649806582504716306985979077157615⟩
private def state568 : State := ⟨810367,[127,6143,56767,131071,524287,810367],0,269903635008682265170849930123445882592383415342858240,135013891224024470245455368304719658088624917350646935⟩
private def state569 : State := ⟨131071,[13,127,487,6143,56767,131071],0,635267346717706190324440502277441438351360,317780773421734165282153545099869178293015⟩
private def pick569 (s : State) : Option Offer :=
  if s.den=166608328354960740313284435699775111879709955305 then some ⟨1572607,9102683,9102683,74765289952630112124826187494779,[(13,104977793075653473104293609822633),(127,109042423616979603383975030596835),(487,104977793075653473104293609822633),(6143,109042423616979603383975030596835),(56767,374648499094365518070459815882890),(131071,162260592151167408613834878265715),(524287,74765289952630112124826187494779)]⟩ else none
private def state570 : State := ⟨382967807,[13,127,887,8191,131071,382967807],0,89049786825076317249030688273595218282957158481920,44545252338737219354975564488004928405328252657865⟩
private def state571 : State := ⟨414881791,[127,887,8191,131071,414881791],1,96470602393832677019783245629728153139870255022080,48257356709991647533841211243167190587456766060745⟩
private def state572 : State := ⟨131071,[13,127,887,8191,15583,131071],1,232525515108247211340099605117710620426240,116315918791412196573942217780213908176695⟩
private def pick572 (s : State) : Option Offer :=
  if s.den=249786533490337696178890339005922007971412099006665 then some ⟨2147483647,13568178753,13568178753,50158886187389023627403356842,[(13,97512328648854066503663857965),(127,159704012702132058033561455671),(887,182930413660024105964087963318),(8191,50158886187389023627403356842),(15583,50158886187389023627403356842),(131071,97512328648854066503663857965),(2147483647,50158886187389023627403356842)]⟩ else 
  if s.den=402260261840265424602511278899633950141384599203253996486455 then some ⟨2147483647,30939572253,30939572253,21996578630006340538102629821,[(13,89514709165804567438556295126),(127,159704012702132058033561455671),(887,182930413660024105964087963318),(15583,21996578630006340538102629821),(131071,105509948131903565568771420805),(1610416127,105650446900482669583902296893),(2147483647,21996578630006340538102629821)]⟩ else none
private def state573 : State := ⟨195071,[13,887,8191,15583,195071],0,346063364282196045002257615429092759306240,173111234327651185982219425842513655056695⟩
private def pick573 (s : State) : Option Offer :=
  if s.den=90759969711941257345059876116693956668709451465 then some ⟨3633151,53407995,53407995,12742750104022383295361475652916,[(13,28818580802403919687894146690517),(887,28818580802403919687894146690517),(8191,12742750104022383295361475652916),(15583,12742750104022383295361475652916),(195071,54512591158079882059489984883990),(524287,40564901414425672137713545389419)]⟩ else none
private def state574 : State := ⟨524287,[13,127,887,15583,524221,524287],1,127800559084747518820231082666776208101010201578045440,63929497951465848414139343744348781431006887974287365⟩
private def pick574 (s : State) : Option Offer :=
  if s.den=63929497951465848414139343744348781431006887974287365 then some ⟨2147483647,13205831173,13205831173,82649450451893316312236814963,[(13,97511770677769309067793299602),(127,159704012702132058033561455671),(887,182930413660024105964087963318),(15583,51535168436298540201453566990),(524221,51535168436298540201453566990),(524287,128626052693364085178576547575)]⟩ else 
  if s.den=137287551411692909148345124270300756787464550669143072816220155 then some ⟨3489654271,17695926759,17695926759,45308125214832559078352597364,[(13,45308125214832559078352597364),(127,159704012702132058033561455671),(887,182930413660024105964087963318),(15583,38458835364231342596887000083),(524221,43344021110325855433824687681),(524287,38458835364231342596887000083),(2147483647,38458835364231342596887000083)]⟩ else none
private def state575 : State := ⟨1048573,[13,127,887,15583,262111,1048573],1,255632810987959385144852728951154655152413807717908480,127874971539603333458902512657911519743495940727026245⟩
private def state576 : State := ⟨524287,[13,127,887,15583,262111,524287],1,243790911264211572235104750786453464564650475520,121951424974325424609352436747762454062326553065⟩
private def state577 : State := ⟨262111,[13,127,887,15583,262111],1,464994261291907448263368131230265549783040,232604327351861527387389801287772639913495⟩
private def state578 : State := ⟨524287,[127,887,8191,405157,524287],1,376838290600908894608528303241125598202618183680,188505913480635173870808188955874391385825239155⟩
private def state579 : State := ⟨524287,[13,127,887,8191,15583,524287],1,930102060432988845360398420470842481704960,465266337446064547498397384114983553007415⟩
private def pick579 (s : State) : Option Offer :=
  if s.den=465266337446064547498397384114983553007415 then some ⟨1048447,6287695,6287695,108237555072546764263652930821794,[(13,108237555072546764263652930821794),(127,108237555072546764263652930821794),(887,187320846604703061235222662115117),(8191,108237555072546764263652930821794),(15583,341199853326533512077350603203784),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=365899871024045988153712153186930630575174385865 then some ⟨1048447,16165573,16165573,42099635678975123673423095789029,[(13,60419080269930328306798028705492),(127,42099635678975123673423095789029),(887,187320846604703061235222662115117),(8191,42099635678975123673423095789029),(15583,359519297917488716710725536120247),(524287,649039583206376793321535588270083),(786431,42099635678975123673423095789029)]⟩ else 
  if s.den=422595365839873629653676864825646066410445948105 then some ⟨1048447,15569241,15569241,149352204926553447241375649285379,[(13,77132816638497792992281589492582),(127,43712133034736691848160691639595),(8191,64159751166495524601739091546709),(15583,342805561548921252025241975333158),(524287,649039583206376793321535588270083),(908287,62440339489173473768078838441566)]⟩ else 
  if s.den=487807095696314036631052242183202161199965234505 then some ⟨1048573,7544507,7544507,108173126317961695085187050160780,[(13,90206654171290042798919692812736),(127,90206654171290042798919692812736),(887,187320846604703061235222662115117),(15583,341199853326533512077350603203784),(524287,108173126317961695085187050160780),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=380629535279589790700733860896404264756237272936202935 then some ⟨1048573,18337529,18337529,37113219226095125844204484413551,[(13,57925872043490329392188723017753),(887,187320846604703061235222662115117),(15583,362012506143928715625334841807986),(524287,40564901414425672137713545389419),(780287,37113219226095125844204484413551),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=383626622075547944141795045872377858834649859337001655 then some ⟨1048573,20570709,20570709,33084165151618105478364854359835,[(13,55911345006251819209268907990895),(127,33084165151618105478364854359835),(887,187320846604703061235222662115117),(15583,364027033181167225808254656834844),(524287,40564901414425672137713545389419),(786431,33084165151618105478364854359835),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=443068843528717987389508547895854141389832822952842935 then some ⟨1048573,19614705,19614705,152828465074409942234503348811422,[(13,71151847068593961055605064634293),(127,34696659156580582115649927687597),(15583,348786531118825083961918500191447),(524287,92386297681235254991257991469172),(908287,52742120290468395210586014110495),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=511501349755571098332332342742766839775931145840611365 then some ⟨1048573,18857985,18857985,119888147718091462848755995626436,[(13,80035327954461628863910844239123),(127,36088942368014235186142592374718),(887,187320846604703061235222662115117),(15583,341199853326533512077350603203784),(1048447,324558791698321576374343177838218),(1048573,54086597546400927143401698345461)]⟩ else none
private def state580 : State := ⟨15583,[13,127,887,8191,15583],1,1774028893342950525971218911115345920,887426805253734209504331375973433545⟩
private def pick580 (s : State) : Option Offer :=
  if s.den=887426805253734209504331375973433545 then some ⟨786431,4192431,4192431,162331767378372339801597024462308,[(13,162331767378372339801597024462308),(127,162331767378372339801597024462308),(887,749284623832005477268998107274071),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784)]⟩ else 
  if s.den=692447599591020505131506216364182540527415 then some ⟨780287,8817181,8817181,77186204280242962793522012859160,[(13,113879540830707144382714684256378),(887,749284623832005477268998107274071),(8191,685034759656786049264553552692256),(15583,341976013616854797150676077585182),(780287,77186204280242962793522012859160)]⟩ else 
  if s.den=697899949882499448114700828338163316227895 then some ⟨851863,10060917,10060917,67644403968532582758286269021357,[(13,73191464414709057849229615321656),(127,67644403968532582758286269021357),(887,749284623832005477268998107274071),(8191,649117583396643152748686355676436),(15583,346746913772709987168293949504083),(786431,67644403968532582758286269021357)]⟩ else none
private def state581 : State := ⟨33548287,[13,487,908287,16777183,33292033,33548287],1,2181131505417373006425020543778631947428184992186176608108405787399437680640,1091064412784434308731750404903419329550382499853222548779343377319612151205⟩
private def state582 : State := ⟨67108351,[13,127,487,908287,16777183,33548287,67108351],1,4396611538479114091691379993758502193241065811020954422643715602946898001920,2199310975594272207011589560080358729298740662200097761665645258572523084635⟩
private def pick582 (s : State) : Option Offer :=
  if s.den=2199310975594272207011589560080358729298740662200097761665645258572523084635 then some ⟨109051903,4778324953,2147483646,552070709881265756004504964704,[(13,488052862716060730719654979525),(127,376959548331533541469296605063),(487,333902599613263038928906401626),(908287,1463444925999708919196432433682),(16777183,195023553091642822305070897161),(33548287,142427469989163151610118051941),(67108351,1267660295320767004035539524237)]⟩ else none
private def state583 : State := ⟨16777183,[13,127,487,16381,131071,908287,16777183],1,1952860219939801344647184783285030242670500597671550433361920,976876640100842970563901271841724121768560980266352744619355⟩
private def state584 : State := ⟨908287,[13,127,487,16381,131071,524287,908287],1,116399761720429444217050059371407635671785002636410880,58226499651392189652094828544322614932945595232903685⟩
private def pick584 (s : State) : Option Offer :=
  if s.den=58226499651392189652094828544322614932945595232903685 then some ⟨47865281,660850757,660850757,4957046864218175903257711501180,[(13,6240741530962723849848572240983),(127,8671029425762845264743549548948),(487,1093718279508833216172372657040),(16381,5143408030116791608287728921910),(131071,10141282475904666512092000695347),(524287,1365538397748545824436518751209),(908287,1463444925999708919196432433682)]⟩ else none
private def state585 : State := ⟨14881390591,[13,127,487,1048573,4194271,33548287,14881390591],1,281383138462663301868248319600544140367428211905341083049197798588601472122880,140755900089493819003208438330249780938664693082573156138172705150458669452305⟩
private def pick585 (s : State) : Option Offer :=
  if s.den=140755900089493819003208438330249780938664693082573156138172705150458669452305 then some ⟨53107859401,700842104413,700842104413,1800738249645872149241852342,[(13,971067134175526361515884080),(127,1293480391937337527433251775),(487,3386860537117471416522090713),(1048573,1247691168332047853167843293),(4194271,4951799117043592163441359179),(33548287,1754949026040582474976443860),(14881390591,971067134175526361515884080)]⟩ else none
private def state586 : State := ⟨33548287,[13,127,487,887,1048573,4194271,33548287],1,18908390094533935734777353769530313284275376669405082103310859632640,9458517954271053176418063841292651475077776424890906630875669967855⟩
private def state587 : State := ⟨8522758417,[13,487,887,16381,1048573,8522758417],1,161179885856577130059214190194527821236839335572949379734938846735991801118720,80626792468788320291823839086745226000894398446782187085444339850197430398935⟩
private def pick587 (s : State) : Option Offer :=
  if s.den=80626792468788320291823839086745226000894398446782187085444339850197430398935 then some ⟨357087977471,5919689575861,5919689575861,1150372279455092258732620862,[(13,913878760445564569052654629),(487,222047730764918396011330022),(887,135323089934291162333430930),(16381,510607841489993120590250999),(1048573,619835223655581995775365021),(8522758417,348712877604946178251977407)]⟩ else none
private def state588 : State := ⟨14881390591,[13,127,487,16381,1048573,33554167,14881390591],1,281432456414570727374282645409338055560518258046771710017951890691772309831680,140780570341436227378805644399739465127664249107455306757609472682174512260505⟩
private def state589 : State := ⟨33554167,[13,127,487,887,16381,1048573,33554167],1,18911704163310138548528102864094090674111529835099143805737149399040,9460175746383393034267656525872546740391127813752530430951946558055⟩
private def state590 : State := ⟨49929287,[13,487,887,1048573,4194271,49929287],0,28141002445380584042774108539808786567612962933763032349068115312640,14076935061794728590393874403072301321677963659969047625686354332855⟩
private def state591 : State := ⟨49938431,[13,487,887,16381,1048573,4194271,49938431],0,28146156160497862704157926519518170998337756224087267078147365928960,14079513097691877512192628741133281305695869289178348310702931397615⟩
private def state592 : State := ⟨66572383,[13,487,887,1048573,4194271,66572383],1,37521336593840778723698811386411715423483950578350709798757487083520,18769246843038782810993297933840425565823753890808438876414009647695⟩
private def pick592 (s : State) : Option Offer :=
  if s.den=2046822086110121568342508459931266506282932124396314467932129567941499313585 then some ⟨1395130367,6270833265,2147483646,211276762586476582082346031496,[(487,108528596612571061068827384117),(887,182930413660024105964087963318),(1048573,316913557049165736464488099147),(4194271,211276762586476582082346031496),(66572383,108528596612571061068827384117),(109051903,108528596612571061068827384117)]⟩ else none
private def state593 : State := ⟨4194271,[13,127,487,887,16381,1048573,4194271],1,563617138810002338562771184315882625196116614636343950049280,281937434071404396189232071410759407032549126126496611611665⟩
private def state594 : State := ⟨5407151,[13,487,16381,131071,1048573,5407151],0,726601312301820617490798244562105978962363991907090542100480,363466804738327197326782743451903593853486109954271500332865⟩
private def state595 : State := ⟨6291437,[13,127,487,887,16381,131071,6291437],0,845429739549681921659511832878255857440482048316001086341120,422908201306471198486600807544456219329327975333474509078755⟩
private def state596 : State := ⟨1048573,[13,127,487,887,16381,131071,1048573],1,134377822613793845168546814397321543570878716172042240,67219651298498450908210764495369852599545696052185615⟩
private def pick596 (s : State) : Option Offer :=
  if s.den=67219651298498450908210764495369852599545696052185615 then some ⟨21798911,149057709,149057709,7162751765482778104929277748557,[(13,9629606886941233237203529044539),(127,11461243895284567054367519103454),(487,4565780182773887440647227543687),(887,7954645538752396828002184347243),(16381,20286125313283573620623992977273),(131071,11748336490712481116032579693674),(1048573,4565780182773887440647227543687)]⟩ else 
  if s.den=793712367082285994222269296994851909443317495740322330216945 then some ⟨33292033,196011947,196011947,5994334604709310327412636937790,[(127,7633741685271710840588624112338),(487,3472057414142602883929055685895),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(1048573,3472057414142602883929055685895),(11807743,3472057414142602883929055685895)]⟩ else none
private def state597 : State := ⟨524287,[13,127,487,887,16381,131071,524287],1,128152922553671791565065331008895455705442549760,64105838409436873644668291568989333694025781755⟩
private def pick597 (s : State) : Option Offer :=
  if s.den=3166501228926337012069762421030462698542626180247590869762302423205 then some ⟨12482321,90030709,90030709,7559251075562194305575769872740,[(127,7559251075562194305575769872740),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3241471,7559251075562194305575769872740),(3633151,7559251075562194305575769872740),(4194271,20282570392060316055143472046468)]⟩ else none
private def state598 : State := ⟨908287,[127,16381,131071,810367,908287],1,179913791858407912924351544404390073593279016526151680,89998099977683472128431812963085265313399575370174085⟩
private def state599 : State := ⟨131071,[13,127,487,887,16381,131071],1,244432301623672087793474828737059508715520,122272416461664839381232591250573318991365⟩
private def state600 : State := ⟨16381,[13,127,487,887,16381],1,1864870465268494322154806737801052160,932871622721004946793971139692024315⟩
private def pick600 (s : State) : Option Offer :=
  if s.den=932871622721004946793971139692024315 then some ⟨524287,2974327,2974327,865385010543693560681496401286239,[(13,419911949564688626451966898206204),(127,228813016807458267677612184155790),(487,419911949564688626451966898206204),(887,749284623832005477268998107274071),(16381,228813016807458267677612184155790)]⟩ else 
  if s.den=381632491817291924419416096798620444034990922235 then some ⟨780287,8454601,8454601,80496375150273434184150052127066,[(13,419911949564688626451966898206204),(487,419911949564688626451966898206204),(887,749284623832005477268998107274071),(16381,80496375150273434184150052127066),(524287,649039583206376793321535588270083),(780287,80496375150273434184150052127066)]⟩ else none
private def state601 : State := ⟨131071,[8191,48767,50647,56767,131071],0,2092148537970132304485958320659034856520550155550720,1046559185752302709552912433358223516013396139387695⟩
private def pick601 (s : State) : Option Offer :=
  if s.den=575280117586894143492384920800614706372886393567765784923783855 then some ⟨1048573,55697077,55697077,12219038601287405565766929113059,[(48767,218053822881483216715831994012193),(50647,12219038601287405565766929113059),(56767,374648499094365518070459815882890),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else none
private def state602 : State := ⟨56767,[8191,48767,50647,56767],0,15961826614152010379684130254051474430241013760,7984673846635050541713364766868517948389774545⟩
private def state603 : State := ⟨50647,[887,8191,48767,50647],0,281176483479284286564334312536137866936320,140656963493491826971891499759869606433135⟩
private def pick603 (s : State) : Option Offer :=
  if s.den=979075929483461909833360485166279079144325249060440575235 then some ⟨524287,2634971,2634971,258281678941391357600045395134724,[(887,749284623832005477268998107274071),(8191,649117583396643152748686355676436),(48767,258281678941391357600045395134724),(101293,839848772298457844868893892780501),(131071,258281678941391357600045395134724),(524287,649039583206376793321535588270083)]⟩ else none
private def state604 : State := ⟨131071,[127,8191,56767,101293,131071],1,4345515379042539814029705178248775359998207994101760,2173788004232534262077699245640587581921072347017405⟩
private def pick604 (s : State) : Option Offer :=
  if s.den=2173788004232534262077699245640587581921072347017405 then some ⟨340601,3777737,524286,865385010543693560681496401286239,[(127,180151432945670100096102300097529),(8191,649117583396643152748686355676436),(56767,374648499094365518070459815882890),(101293,839848772298457844868893892780501),(131071,180151432945670100096102300097529)]⟩ else 
  if s.den=222320232222324854130113484437849855443368333613428922680106685 then some ⟨524287,3229781,3229781,210715442886646780981976553476393,[(8191,649117583396643152748686355676436),(56767,374648499094365518070459815882890),(101293,839848772298457844868893892780501),(131071,210715442886646780981976553476393),(195071,210715442886646780981976553476393),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=298724968796109056912089318860769993797728608002980803669461085 then some ⟨524287,3208861,3208861,865385010543693560681496401286239,[(127,212089191099856593017506590302147),(56767,374648499094365518070459815882890),(101293,839848772298457844868893892780501),(131071,212089191099856593017506590302147),(262111,212089191099856593017506590302147),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=156597901867265085923512374822511706918639088615930599880408559439785 then some ⟨524287,23197453,23197453,865385010543693560681496401286239,[(127,29337907650545813237632132064824),(56767,375647856031762680349651834308459),(101293,839848772298457844868893892780501),(131071,162260592151167408613834878265715),(524221,29337907650545813237632132064824),(524287,649039583206376793321535588270083)]⟩ else none
private def state605 : State := ⟨8191,[13,127,487,887,8191],1,113836556297673930054621336698880,56948392816128743470726520950615⟩
private def pick605 (s : State) : Option Offer :=
  if s.den=16584812843668960045148806720331633861960863555 then some ⟨195071,2279145,524286,1244435686496650114856236458972280,[(127,298605281297099099410853287028047),(8191,2596485192636209709384415760037910),(56767,753699175047322072245199873568931),(101293,839848772298457844868893892780501)]⟩ else 
  if s.den=16789253353590306504723154874520254900581207265 then some ⟨131071,2626601,524286,259104726542736002509231213596408,[(487,259104726542736002509231213596408),(8191,2596485192636209709384415760037910),(39623,1073503522021491573565063765033987),(56767,374648499094365518070459815882890),(131071,259104726542736002509231213596408)]⟩ else 
  if s.den=21460397107722490814544926556036326122447477585 then some ⟨195071,1193433,524286,1146630928448988032611415783905070,[(127,570258015189689682560101166017311),(8191,2596485192636209709384415760037910),(50647,570258015189689682560101166017311),(56767,851503933094984154490020548636142),(131071,570258015189689682560101166017311)]⟩ else none
private def state606 : State := ⟨887,[13,127,487,887],1,13896064001180899664870768640,6952556808219844154648580265⟩
private def state607 : State := ⟨23081,[6091,8191,15583,23081],0,1647407674351940528578990014797293575760427089920,824089219780390807363921261966970302223161560785⟩
private def state608 : State := ⟨8191,[487,3847,6091,8191],1,4579823155575696958819742021651886243840,2291229231259323761256043722927953850295⟩
private def state609 : State := ⟨131071,[1523,3847,8191,15583,24571,131071],0,231829870913199959349848784014583109332234310810337280,115968749091523788811266325585719953660147158463306105⟩
private def pick609 (s : State) : Option Offer :=
  if s.den=115968749091523788811266325585719953660147158463306105 then some ⟨524287,9142249,9142249,74441719301440698774092590878190,[(1523,74441719301440698774092590878190),(3847,74441719301440698774092590878190),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715)]⟩ else none
private def state610 : State := ⟨3847,[487,1523,3847],1,91769606663798661386806556098560,45924349764127069588553656651195⟩
private def state611 : State := ⟨61561,[5843,6091,16381,61561],0,3323497704554258160010839308233100917530555521429321809920,1662562117704778217054889650712172504616538601508977397405⟩
private def state612 : State := ⟨16381,[5843,6091,15391,16381],0,1753823272760169595735704082558439261639414906880,877383554563146316604786303425285183431672833705⟩
private def state613 : State := ⟨5843,[13,37,1523,5843],0,139371512823087156222582513991680,69752008232855333404190022306455⟩
private def state614 : State := ⟨1048573,[6143,15583,16381,123127,131071,194911,1048573],0,49691270385146340558407825878672328879289555099747434462985444734786455920967680,24857028487950764833663403756690990787268956333474050171794292340456959466325055⟩
private def pick614 (s : State) : Option Offer :=
  if s.den=819350430724491738483327333994981981141053116582556797386595428630051365889280970423341669268521345 then some ⟨4194271,671408161,671408161,1013637863484171928209179475350,[(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(194911,27278667747684056052139715335741),(1048573,1013637863484171928209179475350),(1994623,2665622538590007062529655274780),(3940063,1349448474358099325686043650817),(4194271,20282570392060316055143472046468)]⟩ else none
private def state615 : State := ⟨16381,[6091,6143,15391,15583,16381],0,28734640500902618656533775688637468862700173834321920,14374249854294605186428307521450421598393462256806515⟩
private def state616 : State := ⟨786271,[6091,8191,15583,30781,131071,524287,786271],0,71685091032699797081117781113747472395296699749059470795300740605757358080,35859010059778578214932499482754953343648112414012477300822535367138997855⟩
private def state617 : State := ⟨131071,[6091,8191,15583,24571,30781,131071],0,173894606922616552151693279128075112711055137181105130863329280,86987519908652129047908178786670005080142323921250783722575615⟩
private def state618 : State := ⟨194911,[8191,15583,24571,30781,194911],0,258591809268959330848623965617457400274178916154812341818490880,129356032172755950018362803636873430126996974905317816344965215⟩
private def pick618 (s : State) : Option Offer :=
  if s.den=67819686039757698767277379230365460060992862982184361978052777676705 then some ⟨786271,10884545,10884545,62525786226422595241854318656732,[(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(24571,62525786226422595241854318656732),(30781,62525786226422595241854318656732),(194911,62525786226422595241854318656732),(524287,649039583206376793321535588270083)]⟩ else none
private def state619 : State := ⟨30781,[6091,8191,15583,24571,30781],0,1326710563069279114926859124207116033256951425026742026240,663667172056764112945717807803938362262760823685260536065⟩
private def pick619 (s : State) : Option Offer :=
  if s.den=67369392544424743457305454296754880911973790827973621151098617287972753735 then some ⟨786271,33816805,33816805,20125045338904042736348073535142,[(6091,54557059961354102238682848880941),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(246247,20125045338904042736348073535142),(524287,649039583206376793321535588270083),(786271,20125045338904042736348073535142)]⟩ else none
private def state620 : State := ⟨131071,[6091,6143,8191,15583,123121,131071],0,53640644673330292090207848485764942342631234120052919575927702159360,26833165984093375429849106052660057292375739399806094524390538735765⟩
private def pick620 (s : State) : Option Offer :=
  if s.den=675208222271791719181187067102828332529571165913561826102213773283860031570236374805 then some ⟨524287,3421743,3421743,198894169971817558164581388743555,[(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,198894169971817558164581388743555),(194911,198894169971817558164581388743555),(246241,198894169971817558164581388743555),(524287,649039583206376793321535588270083)]⟩ else none
private def state621 : State := ⟨15583,[6091,6143,8191,15391,15583],0,1754037388652339070719922823137435530625086914560,877495260014321786608162354035188425516968576815⟩
private def pick621 (s : State) : Option Offer :=
  if s.den=42479180766283768799858018614452647614251409119123510122915540773115 then some ⟨194911,2600449,524286,261710471476993752589167953250972,[(6143,432762391750938840960004740452178),(8191,2596485192636209709384415760037910),(15583,341199853326533512077350603203784),(61561,1381896609937900624437545869047113),(131071,261710471476993752589167953250972),(194911,261710471476993752589167953250972)]⟩ else none
private def state622 : State := ⟨798355423,[487,16381,30781,131071,786271,16777183,798355423],0,4908141424122359750537974544820639907501953018611874297717589163094798883856722211635080005872244490240,2455192838506633781224982530487400315849741432688023840680602252085234152685176281956567534188941312605⟩
private def state623 : State := ⟨524287,[487,16381,24571,30781,131071,194911,524287],0,18680245981682786653871268354180423349381392159805853920977622089219440640,9344406599687525466899566762805880160664483950795515555481495890273077885⟩
private def state624 : State := ⟨24571,[487,6091,15391,16381,24571],0,45307211652218887681490498987499992613851942470287360,22665064055051834950634020670574235326581900860681055⟩
private def state625 : State := ⟨15391,[487,6091,6143,8191,15391],0,112553733871428328459953979924116756328611840,56311060772272462722721064880651249792528305⟩
private def state626 : State := ⟨6091,[13,37,487,6091],1,145285978117427610490755077898240,72712558984480889228978508620335⟩
private def state627 : State := ⟨1523,[13,37,487,1523],1,23848650380405057532953886720,11937704643651434777372928685⟩
private def pick627 (s : State) : Option Offer :=
  if s.den=97781738736148902261461658858835 then some ⟨9137,118077,118077,18128144753414072284232956003789134,[(13,21246758079675046302325002129590686),(37,29778706847450134876596919743327327),(487,43676340254259846420661610503371610),(1523,8791311622263776534723155523204102),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=893431746832192519962975176993175395 then some ⟨9137,129437,129437,5257884019576140724265466712482030,[(13,21113851512144921659651827988492924),(37,23107378756982883858655463425641998),(487,43676340254259846420661610503371610),(8191,41548518549565135954013993581412481),(9137,5257884019576140724265466712482030)]⟩ else none
private def state628 : State := ⟨747871,[1663,9397,16381,24571,131071,524287,747871],0,34804017950476140898434293497458531555257310068844517619654237454933688320,17409995654676678180511792416142528329302089409012181798155460701901532085⟩
private def state629 : State := ⟨131071,[1663,9397,16381,23371,24571,131071],0,88763045085552575408665874807777118417769243475430262041477120,44402035573695406848281409280697991254108067812490599110803605⟩
private def state630 : State := ⟨16381,[1663,5843,6143,9397,16381],0,1179195687003554606719212725239554697254603325440,589924102155338699370176382719555231524130729555⟩
private def state631 : State := ⟨1048447,[1663,24571,131071,150343,524287,747871,1048447],0,6293825261669347732636138028365461207570618421738805042613294190548864058168474337280,3148357633447283861415072652724330271304164982537454908154974733089323350682168938105⟩
private def state632 : State := ⟨747871,[1663,8191,24571,131071,150343,524287,747871],0,6002992291147818234796707159883428846800812650449812525383513717942009578127360,3002877239810199143509469389224567642717433482605658567533670975346701693726215⟩
private def state633 : State := ⟨1048447,[1663,23371,131071,150343,524287,786271,1048447],0,6616986029886506488323244512214614151350719491701004608362981967223316878749629153280,3310012428357603555959103361047843661204401701609912950348282174814741259206761130105⟩
private def state634 : State := ⟨524287,[1663,8191,23371,24571,131071,150343,524287],0,8026764327515695513131534754454544155685481807648651808576218548016250880,4015234231318234218881958772601916162971198886713963460989490133120152665⟩
private def state635 : State := ⟨150343,[1663,8191,23371,24571,131071,150343],0,15309837965995207811606473454388702689524615874573997132446705909760,7658466128891683789378639509661533020981254325806215795908519824295⟩
private def pick635 (s : State) : Option Offer :=
  if s.den=6021629821629793104758532265901083229939951820005979100064787790768253945 then some ⟨786271,39512557,39512557,17224011441271111027482964842381,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(23371,17224011441271111027482964842381),(131071,162260592151167408613834878265715),(150343,565844323921403698321626096755195),(786271,17224011441271111027482964842381)]⟩ else none
private def state636 : State := ⟨131071,[1663,8191,18793,23371,24571,131071],0,101832051601628317801884168669110191890096151988599459455959040,50939958154963541963234999365860286285236122239187829136764065⟩
private def pick636 (s : State) : Option Offer :=
  if s.den=26707157841191370525278588112528791915627590820417069374626621346655 then some ⟨524287,19861933,19861933,34264778450409480634475466958002,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(18793,34264778450409480634475466958002),(23371,910004056643369739295264170061022),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state637 : State := ⟨262111,[1663,23371,24571,150343,262111],0,30615938178580748824430816422094205012181672028475490847624748072960,15315120930716391342995968448527088994990635248005989337697721385095⟩
private def state638 : State := ⟨8191,[37,127,1663,5843,6143,8191],0,7659201933464224022182334965870535639040,3832361804162584969894753006314688360115⟩
private def pick638 (s : State) : Option Offer :=
  if s.den=101867868345825155431220399011108525139119448514436916502249665 then some ⟨524221,1687095,524286,403394434718778093069299129487988,[(1663,403394434718778093069299129487988),(18793,403394434718778093069299129487988),(23371,910004056643369739295264170061022),(24571,865561109850149346823291254738877),(262111,403394434718778093069299129487988)]⟩ else 
  if s.den=30634039805282894148072104222916710507825521180993228563064981064615 then some ⟨524287,16198357,16198357,42014429848772744478143629928859,[(1663,199823929096082216547649646653154),(8191,649117583396643152748686355676436),(23371,910004056643369739295264170061022),(24571,865561109850149346823291254738877),(150343,565844323921403698321626096755195),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=53401275812116808805309788790002322156954336419686634805725821635965 then some ⟨524221,3812369,524286,178514916536640846394131631765849,[(1663,199823929096082216547649646653154),(18793,178514916536640846394131631765849),(23371,910004056643369739295264170061022),(24571,865561109850149346823291254738877),(524221,178514916536640846394131631765849)]⟩ else none
private def state639 : State := ⟨8191,[37,127,487,1663,6143,8191],1,1310609502646171119469940959252316160,655889406839394997414813110784646305⟩
private def pick639 (s : State) : Option Offer :=
  if s.den=655889406839394997414813110784646305 then some ⟨15583,82845,82845,9232753606493880601893168206852839,[(37,9861622278325740982142926345191864),(127,9052470521972292191098020947905513),(487,9024067971476593542408888919086538),(1663,8214916215123144751363983521800187),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=10220724626778292244715032705357143370815 then some ⟨15583,97191,97191,9232753606493880601893168206852839,[(37,9052470521972292191098020947905513),(127,9052470521972292191098020947905513),(1663,7002343157719098753246177268096187),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481),(15583,7002343157719098753246177268096187)]⟩ else none
private def state640 : State := ⟨1663,[37,127,487,1663],2,26039471281492136308947025920,13035064230067193719482061985⟩
private def pick640 (s : State) : Option Offer :=
  if s.den=80074399565302771018778306773855 then some ⟨8191,114993,114993,23877510712784849993264367245088088,[(37,43439211279951885556362502107283564),(127,28992114160860899344313233829661566),(487,43676340254259846420661610503371610),(1663,5918314452548215342905648299144613),(6143,27699012366376757302675995720941654)]⟩ else 
  if s.den=106770211108480383756277569719135 then some ⟨9397,60279,60279,23953425800432103580414937873558230,[(37,23953425800432103580414937873558230),(127,11290245920500952685458438508660337),(487,43676340254259846420661610503371610),(1663,11290245920500952685458438508660337),(8191,41548518549565135954013993581412481)]⟩ else none
private def state641 : State := ⟨487,[13,37,127,487],2,15648720722050562685665280,7838282760112563872208095⟩
private def pick641 (s : State) : Option Offer :=
  if s.den=48150570995371479866974327585 then some ⟨6143,55309,8190,35193125181077564281343502588755632,[(13,22110615134563902759153645707067461),(37,60634069108119412193839433888791035),(127,27939876382992216860541808812101770),(487,43676340254259846420661610503371610),(6143,27699012366376757302675995720941654)]⟩ else 
  if s.den=9247529097914320518683172130491241291205 then some ⟨8191,47303,47303,14387348240954631353756616173678973,[(487,43676340254259846420661610503371610),(3301,25773109666056082970792593155477408),(6143,27699012366376757302675995720941654),(7103,23955112067647903094922534842081536),(8191,41548518549565135954013993581412481)]⟩ else none
private def state642 : State := ⟨92221,[761,1951,8191,92221],0,113531103616684541871349641481488585656893440,56791776318240361140869082246361500113950265⟩
private def state643 : State := ⟨1048447,[13,761,3547,131071,249727,524287,1048447],0,22150029127528586035021833646747599163275166155449839575367680,11080090532531681468774257932214866384315406067214206079248045⟩
private def state644 : State := ⟨249727,[13,761,3547,8191,131071,249727],0,40295587166124310200324836949196187461218541240320,20157085515886305584252089820370785805894122639405⟩
private def state645 : State := ⟨4194271,[13,761,1951,3547,524221,524287,4194271],0,48754971341285838279969544148084073819760871821554583485328140533760,24388634047325902378446061430099218569829631179067271198415630797305⟩
private def state646 : State := ⟨524287,[13,761,1951,3547,131071,524221,524287],0,11624179676779626662259754290633529208349117992718303315886080,5814749225151618094883726261393033156376789000774454296924455⟩
private def state647 : State := ⟨524287,[13,761,1951,3547,131071,262111,524287],0,22174154607741809123348036310253154595475043002236272640,11092171479493606885042236502148966097078882762755506355⟩
private def state648 : State := ⟨1048447,[1951,3547,131071,524287,633151,1048447],0,56158441352803767720264223543637621353736857707807601978245120,28092158239849782577117773344651458857455075610017105852719085⟩
private def pick648 (s : State) : Option Offer :=
  if s.den=28092158239849782577117773344651458857455075610017105852719085 then some ⟨1266301,18268797,18268797,37252848878986225908950064684804,[(1951,170326583947095645341641680685311),(3547,374747521748639048075863717683393),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(633151,37252848878986225908950064684804),(1048447,324558791698321576374343177838218)]⟩ else none
private def state649 : State := ⟨131071,[13,761,1951,3547,8191,131071],0,161357906066297372342407887578470125341245440,80716484464580544291374540279468322631890515⟩
private def pick649 (s : State) : Option Offer :=
  if s.den=80716484464580544291374540279468322631890515 then some ⟨524287,8056641,8056641,84472515759592232907827122353291,[(13,553774573859527653392894576852476),(761,521112473193898749397517197393022),(1951,170326583947095645341641680685311),(3547,374747521748639048075863717683393),(8191,681779684062272056744063735135890),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=26794066118601877421670120992908042902936510486478673555 then some ⟨1048573,14359345,14359345,47395249145547859385421076996447,[(1951,170326583947095645341641680685311),(3547,374747521748639048075863717683393),(8191,47395249145547859385421076996447),(131071,162260592151167408613834878265715),(524287,47395249145547859385421076996447),(633151,537443523526713201395205887122749)]⟩ else 
  if s.den=46523939221503252883176548642142576049849468764358686530232455 then some ⟨1048573,17437793,17437793,39028146155988715253515695183648,[(13,39028146155988715253515695183648),(761,57297763927873222332463905830761),(1951,170326583947095645341641680685311),(3547,374747521748639048075863717683393),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,39028146155988715253515695183648)]⟩ else none
private def state650 : State := ⟨8191,[13,761,1951,3547,8191],0,1231063126116160372485411739948044779520,615822603509399823693834183606353217965⟩
private def pick650 (s : State) : Option Offer :=
  if s.den=80628803426139142112677674051870651614886678794285 then some ⟨524287,6624265,6624265,102738150397346260592948684097562,[(13,549208165200089146471614186416408),(761,525678881853337256318797587829090),(3547,374747521748639048075863717683393),(8191,672646866743395042901502954263754),(249727,102738150397346260592948684097562),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=44363354404495411608088183209047258023336886121067622105 then some ⟨524287,8057341,8057341,84465177015826552075523328957226,[(13,537443523526713201395205887122749),(761,537443523526713201395205887122749),(1951,170326583947095645341641680685311),(3547,374747521748639048075863717683393),(524221,84465177015826552075523328957226),(524287,649039583206376793321535588270083)]⟩ else none
private def state651 : State := ⟨761,[13,37,61,761],1,24435092602874034357534720,12248322752455156276694785⟩
private def state652 : State := ⟨15607,[1523,1663,3547,8191,15607],0,63945633930617191480007675822699027953593876480,31987665922141184690677908758320447770207952295⟩
private def state653 : State := ⟨16777183,[1523,1663,1951,16381,131071,1816063,16777183],0,140527274501023467540287629736031630323859339737365382899623194127237120,70295768910435880265445441161702513509788190282538005310916361054665005⟩
private def pick653 (s : State) : Option Offer :=
  if s.den=257067947053501315357983745796251545980049253913941679224407545197370666617392211301165 then some ⟨99793051,3468926109,2147483646,196188881647313556809678708226,[(1523,556797521978303668840481726556),(1951,3021960203193024836478262259291),(16381,332729868064977447033905275485),(1816063,196188881647313556809678708226),(16777183,196188881647313556809678708226),(54493183,196188881647313556809678708226),(67108351,1267660295320767004035539524237)]⟩ else none
private def state654 : State := ⟨4194271,[1523,1951,3547,16381,524287,3405823,4194271],0,65885401823655641628546895184768462345509261942919332059359430951567360,32957768232851383447587304715920964246316235348712518945950318287363885⟩
private def state655 : State := ⟨524287,[1523,1663,1951,3547,16381,131071,524287],0,4612224158410296297656391552532656155858808944465144709120,2307168075435765000003382895218616164743780275180399592845⟩
private def pick655 (s : State) : Option Offer :=
  if s.den=9676888150926041502329188779311480439916060038561169780681590995 then some ⟨4194271,169080101,169080101,4025102479929775573807761179795,[(1523,27274050031274085020687000827704),(1663,12488988692968542870679660711749),(1951,5323678045205241528270063975556),(3547,4025102479929775573807761179795),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state656 : State := ⟨1951,[887,1523,1663,1951],0,140958115835594743890134870167388160,70544800047339560625471897785081405⟩
private def state657 : State := ⟨887,[13,61,127,887],1,28475540986026433739489280,14276297347474012637882095⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [state0,state1] ⟨checked0,checked1,True.intro⟩ pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state4] ⟨checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state5] ⟨checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state7] ⟨checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state8] ⟨checked8,True.intro⟩ pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro (fun _ => none) state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state6,state9,state11] ⟨checked6,checked9,checked11,True.intro⟩ (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [] True.intro pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state14] ⟨checked14,True.intro⟩ (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state13,state15,state16,state17] ⟨checked13,checked15,checked16,checked17,True.intro⟩ pick18 state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state3,state12,state18] ⟨checked3,checked12,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state21,state22,state23] ⟨checked21,checked22,checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24,True.intro⟩ pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state27,state28,state29] ⟨checked27,checked28,checked29,True.intro⟩ pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [state26,state30] ⟨checked26,checked30,True.intro⟩ (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state2,state19,state20,state25,state31,state32] ⟨checked2,checked19,checked20,checked25,checked31,checked32,True.intro⟩ pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state33,state34] ⟨checked33,checked34,True.intro⟩ (fun _ => none) state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state36,state37] ⟨checked36,checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state38] ⟨checked38,True.intro⟩ (fun _ => none) state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro (fun _ => none) state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state40] ⟨checked40,True.intro⟩ (fun _ => none) state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro (fun _ => none) state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state42,state43] ⟨checked42,checked43,True.intro⟩ (fun _ => none) state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro (fun _ => none) state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ (fun _ => none) state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state46] ⟨checked46,True.intro⟩ (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro (fun _ => none) state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro (fun _ => none) state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state47,state48,state49,state50] ⟨checked47,checked48,checked49,checked50,True.intro⟩ (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state52] ⟨checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state54,state56] ⟨checked54,checked56,True.intro⟩ pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro (fun _ => none) state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro (fun _ => none) state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state59] ⟨checked59,True.intro⟩ (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state60] ⟨checked60,True.intro⟩ (fun _ => none) state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state57,state58,state61] ⟨checked57,checked58,checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state53,state62] ⟨checked53,checked62,True.intro⟩ (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [state64] ⟨checked64,True.intro⟩ pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state63,state65] ⟨checked63,checked65,True.intro⟩ (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state66,state67] ⟨checked66,checked67,True.intro⟩ (fun _ => none) state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro (fun _ => none) state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [state70] ⟨checked70,True.intro⟩ (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state69,state71] ⟨checked69,checked71,True.intro⟩ pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [state74] ⟨checked74,True.intro⟩ pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state78,state79] ⟨checked78,checked79,True.intro⟩ (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state44,state51,state68,state72,state73,state75,state76,state80,state81,state82] ⟨checked44,checked51,checked68,checked72,checked73,checked75,checked76,checked80,checked81,checked82,True.intro⟩ (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state84] ⟨checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state86] ⟨checked86,True.intro⟩ (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state87,state88] ⟨checked87,checked88,True.intro⟩ pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [] True.intro (fun _ => none) state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro (fun _ => none) state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state91,state92,state93] ⟨checked91,checked92,checked93,True.intro⟩ pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro (fun _ => none) state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state94,state96,state97,state98] ⟨checked94,checked96,checked97,checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state100] ⟨checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state99,state101,state102] ⟨checked99,checked101,checked102,True.intro⟩ (fun _ => none) state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro (fun _ => none) state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state90,state103,state104] ⟨checked90,checked103,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state106] ⟨checked106,True.intro⟩ (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro (fun _ => none) state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro (fun _ => none) state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro (fun _ => none) state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state109,state111,state112] ⟨checked109,checked111,checked112,True.intro⟩ (fun _ => none) state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro (fun _ => none) state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [state105,state107,state108,state113,state114,state115] ⟨checked105,checked107,checked108,checked113,checked114,checked115,True.intro⟩ pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [] True.intro (fun _ => none) state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state117,state118,state120] ⟨checked117,checked118,checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro (fun _ => none) state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state123] ⟨checked123,True.intro⟩ pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state122,state124,state125] ⟨checked122,checked124,checked125,True.intro⟩ pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state121,state126,state127] ⟨checked121,checked126,checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state129,state130,state131] ⟨checked129,checked130,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [state133] ⟨checked133,True.intro⟩ (fun _ => none) state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro (fun _ => none) state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro (fun _ => none) state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state136] ⟨checked136,True.intro⟩ (fun _ => none) state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro (fun _ => none) state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro (fun _ => none) state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro (fun _ => none) state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [] True.intro (fun _ => none) state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state139,state140,state141,state142] ⟨checked139,checked140,checked141,checked142,True.intro⟩ pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro (fun _ => none) state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state144] ⟨checked144,True.intro⟩ (fun _ => none) state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro (fun _ => none) state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro (fun _ => none) state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state148,state149,state150,state151] ⟨checked148,checked149,checked150,checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro (fun _ => none) state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [state153] ⟨checked153,True.intro⟩ pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro (fun _ => none) state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state156] ⟨checked156,True.intro⟩ (fun _ => none) state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state155,state157,state158] ⟨checked155,checked157,checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state154,state159] ⟨checked154,checked159,True.intro⟩ pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state161,state162] ⟨checked161,checked162,True.intro⟩ (fun _ => none) state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro (fun _ => none) state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state164] ⟨checked164,True.intro⟩ pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro (fun _ => none) state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state166] ⟨checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state169] ⟨checked169,True.intro⟩ (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [state168,state170] ⟨checked168,checked170,True.intro⟩ pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro (fun _ => none) state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state172,state174] ⟨checked172,checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state165,state167,state171,state175] ⟨checked165,checked167,checked171,checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state160,state163,state176] ⟨checked160,checked163,checked176,True.intro⟩ pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro (fun _ => none) state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state178] ⟨checked178,True.intro⟩ (fun _ => none) state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ (fun _ => none) state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state179,state181] ⟨checked179,checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro (fun _ => none) state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro (fun _ => none) state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [] True.intro pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro (fun _ => none) state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro (fun _ => none) state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state189,state190,state191] ⟨checked189,checked190,checked191,True.intro⟩ (fun _ => none) state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state193] ⟨checked193,True.intro⟩ pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro (fun _ => none) state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state195] ⟨checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state196] ⟨checked196,True.intro⟩ (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state192,state194,state197] ⟨checked192,checked194,checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [] True.intro pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state183,state184,state185,state187,state188,state198,state199] ⟨checked183,checked184,checked185,checked187,checked188,checked198,checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [state177,state182,state200,state201] ⟨checked177,checked182,checked200,checked201,True.intro⟩ pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [] True.intro pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro (fun _ => none) state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [state204] ⟨checked204,True.intro⟩ pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro (fun _ => none) state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state206,state207] ⟨checked206,checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state205,state208,state209] ⟨checked205,checked208,checked209,True.intro⟩ pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro (fun _ => none) state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state212,state213,state214] ⟨checked212,checked213,checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [] True.intro pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state219] ⟨checked219,True.intro⟩ (fun _ => none) state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state217,state218,state220,state221] ⟨checked217,checked218,checked220,checked221,True.intro⟩ pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro (fun _ => none) state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state223] ⟨checked223,True.intro⟩ pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [] True.intro pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [state224,state225] ⟨checked224,checked225,True.intro⟩ pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state222,state226,state227] ⟨checked222,checked226,checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [] True.intro pick230 state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [state229,state230] ⟨checked229,checked230,True.intro⟩ pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state228,state231] ⟨checked228,checked231,True.intro⟩ pick232 state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state215,state216,state232] ⟨checked215,checked216,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro (fun _ => none) state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state235] ⟨checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state234,state236] ⟨checked234,checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [state145,state146,state147,state152,state202,state203,state210,state211,state233,state237] ⟨checked145,checked146,checked147,checked152,checked202,checked203,checked210,checked211,checked233,checked237,True.intro⟩ pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [state132,state134,state135,state137,state138,state143,state238,state239] ⟨checked132,checked134,checked135,checked137,checked138,checked143,checked238,checked239,True.intro⟩ pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro (fun _ => none) state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [] True.intro (fun _ => none) state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [] True.intro (fun _ => none) state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state243,state244,state245] ⟨checked243,checked244,checked245,True.intro⟩ pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [] True.intro (fun _ => none) state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [] True.intro (fun _ => none) state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [] True.intro pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [state241,state242,state246,state247,state248,state249] ⟨checked241,checked242,checked246,checked247,checked248,checked249,True.intro⟩ pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [] True.intro pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [] True.intro (fun _ => none) state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro (fun _ => none) state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro (fun _ => none) state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state254] ⟨checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [state253,state255] ⟨checked253,checked255,True.intro⟩ pick256 state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [state116,state128,state240,state250,state251,state252,state256,state258] ⟨checked116,checked128,checked240,checked250,checked251,checked252,checked256,checked258,True.intro⟩ pick259 state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro (fun _ => none) state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [] True.intro (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [state262] ⟨checked262,True.intro⟩ (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [state85,state89,state259,state261,state263,state264] ⟨checked85,checked89,checked259,checked261,checked263,checked264,True.intro⟩ (fun _ => none) state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [] True.intro pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [state266] ⟨checked266,True.intro⟩ (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [state268] ⟨checked268,True.intro⟩ (fun _ => none) state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [state267,state270] ⟨checked267,checked270,True.intro⟩ pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro (fun _ => none) state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [state272,state273] ⟨checked272,checked273,True.intro⟩ pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state274] ⟨checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro (fun _ => none) state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [] True.intro pick277 state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro pick278 state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state277,state278] ⟨checked277,checked278,True.intro⟩ pick279 state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro (fun _ => none) state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [state280] ⟨checked280,True.intro⟩ pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state276,state279,state281] ⟨checked276,checked279,checked281,True.intro⟩ (fun _ => none) state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [state283] ⟨checked283,True.intro⟩ pick284 state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state282,state284] ⟨checked282,checked284,True.intro⟩ (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [] True.intro (fun _ => none) state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [] True.intro pick287 state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [state286,state287] ⟨checked286,checked287,True.intro⟩ pick288 state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state288] ⟨checked288,True.intro⟩ (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [] True.intro (fun _ => none) state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [] True.intro (fun _ => none) state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state291] ⟨checked291,True.intro⟩ (fun _ => none) state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro pick293 state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state293,state294] ⟨checked293,checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [] True.intro (fun _ => none) state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [] True.intro (fun _ => none) state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [state297] ⟨checked297,True.intro⟩ (fun _ => none) state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [] True.intro (fun _ => none) state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [state299] ⟨checked299,True.intro⟩ (fun _ => none) state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [state300] ⟨checked300,True.intro⟩ (fun _ => none) state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [] True.intro pick302 state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [state301,state302] ⟨checked301,checked302,True.intro⟩ pick303 state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro pick304 state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [state298,state303,state304] ⟨checked298,checked303,checked304,True.intro⟩ pick305 state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [state292,state295,state296,state305] ⟨checked292,checked295,checked296,checked305,True.intro⟩ pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [] True.intro (fun _ => none) state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [state306,state307] ⟨checked306,checked307,True.intro⟩ pick308 state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [] True.intro (fun _ => none) state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [state309] ⟨checked309,True.intro⟩ pick310 state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [] True.intro (fun _ => none) state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [] True.intro pick312 state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [state310,state311,state312] ⟨checked310,checked311,checked312,True.intro⟩ pick313 state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [state290,state308,state313] ⟨checked290,checked308,checked313,True.intro⟩ pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro (fun _ => none) state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [] True.intro (fun _ => none) state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [state315,state316] ⟨checked315,checked316,True.intro⟩ (fun _ => none) state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [] True.intro (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [state318] ⟨checked318,True.intro⟩ pick319 state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [state319] ⟨checked319,True.intro⟩ pick320 state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro (fun _ => none) state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [state320,state321] ⟨checked320,checked321,True.intro⟩ pick322 state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [] True.intro pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [state323,state324] ⟨checked323,checked324,True.intro⟩ pick325 state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [] True.intro (fun _ => none) state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [] True.intro (fun _ => none) state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [] True.intro pick328 state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [state328] ⟨checked328,True.intro⟩ (fun _ => none) state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [state326,state327,state329] ⟨checked326,checked327,checked329,True.intro⟩ pick330 state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [] True.intro (fun _ => none) state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [] True.intro (fun _ => none) state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [] True.intro pick333 state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [state333] ⟨checked333,True.intro⟩ (fun _ => none) state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [state334] ⟨checked334,True.intro⟩ (fun _ => none) state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [state335] ⟨checked335,True.intro⟩ (fun _ => none) state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [] True.intro (fun _ => none) state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [state337] ⟨checked337,True.intro⟩ pick338 state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [state338] ⟨checked338,True.intro⟩ (fun _ => none) state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [state339] ⟨checked339,True.intro⟩ (fun _ => none) state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [] True.intro (fun _ => none) state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [state341] ⟨checked341,True.intro⟩ pick342 state342 (by decide +kernel)
  have checked343 : impossible state343 := replay [] True.intro (fun _ => none) state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state343] ⟨checked343,True.intro⟩ (fun _ => none) state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [] True.intro (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [state330,state331,state332,state336,state340,state342,state344,state345] ⟨checked330,checked331,checked332,checked336,checked340,checked342,checked344,checked345,True.intro⟩ pick346 state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [] True.intro (fun _ => none) state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [] True.intro (fun _ => none) state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [state348] ⟨checked348,True.intro⟩ (fun _ => none) state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [] True.intro pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [] True.intro (fun _ => none) state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [state350,state351] ⟨checked350,checked351,True.intro⟩ (fun _ => none) state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [] True.intro (fun _ => none) state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [state353] ⟨checked353,True.intro⟩ (fun _ => none) state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [] True.intro pick355 state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [] True.intro (fun _ => none) state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [] True.intro (fun _ => none) state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [state357] ⟨checked357,True.intro⟩ (fun _ => none) state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [] True.intro pick359 state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [] True.intro pick360 state360 (by decide +kernel)
  have checked361 : impossible state361 := replay [] True.intro pick361 state361 (by decide +kernel)
  have checked362 : impossible state362 := replay [] True.intro (fun _ => none) state362 (by decide +kernel)
  have checked363 : impossible state363 := replay [state361,state362] ⟨checked361,checked362,True.intro⟩ pick363 state363 (by decide +kernel)
  have checked364 : impossible state364 := replay [state360,state363] ⟨checked360,checked363,True.intro⟩ pick364 state364 (by decide +kernel)
  have checked365 : impossible state365 := replay [] True.intro (fun _ => none) state365 (by decide +kernel)
  have checked366 : impossible state366 := replay [] True.intro pick366 state366 (by decide +kernel)
  have checked367 : impossible state367 := replay [state364,state365,state366] ⟨checked364,checked365,checked366,True.intro⟩ pick367 state367 (by decide +kernel)
  have checked368 : impossible state368 := replay [state354,state355,state356,state358,state359,state367] ⟨checked354,checked355,checked356,checked358,checked359,checked367,True.intro⟩ (fun _ => none) state368 (by decide +kernel)
  have checked369 : impossible state369 := replay [] True.intro pick369 state369 (by decide +kernel)
  have checked370 : impossible state370 := replay [] True.intro (fun _ => none) state370 (by decide +kernel)
  have checked371 : impossible state371 := replay [state370] ⟨checked370,True.intro⟩ pick371 state371 (by decide +kernel)
  have checked372 : impossible state372 := replay [] True.intro pick372 state372 (by decide +kernel)
  have checked373 : impossible state373 := replay [] True.intro pick373 state373 (by decide +kernel)
  have checked374 : impossible state374 := replay [state372,state373] ⟨checked372,checked373,True.intro⟩ pick374 state374 (by decide +kernel)
  have checked375 : impossible state375 := replay [] True.intro (fun _ => none) state375 (by decide +kernel)
  have checked376 : impossible state376 := replay [state375] ⟨checked375,True.intro⟩ pick376 state376 (by decide +kernel)
  have checked377 : impossible state377 := replay [state369,state371,state374,state376] ⟨checked369,checked371,checked374,checked376,True.intro⟩ (fun _ => none) state377 (by decide +kernel)
  have checked378 : impossible state378 := replay [] True.intro (fun _ => none) state378 (by decide +kernel)
  have checked379 : impossible state379 := replay [] True.intro (fun _ => none) state379 (by decide +kernel)
  have checked380 : impossible state380 := replay [state379] ⟨checked379,True.intro⟩ pick380 state380 (by decide +kernel)
  have checked381 : impossible state381 := replay [state380] ⟨checked380,True.intro⟩ (fun _ => none) state381 (by decide +kernel)
  have checked382 : impossible state382 := replay [state378,state381] ⟨checked378,checked381,True.intro⟩ pick382 state382 (by decide +kernel)
  have checked383 : impossible state383 := replay [] True.intro pick383 state383 (by decide +kernel)
  have checked384 : impossible state384 := replay [state347,state349,state352,state368,state377,state382,state383] ⟨checked347,checked349,checked352,checked368,checked377,checked382,checked383,True.intro⟩ pick384 state384 (by decide +kernel)
  have checked385 : impossible state385 := replay [] True.intro (fun _ => none) state385 (by decide +kernel)
  have checked386 : impossible state386 := replay [state385] ⟨checked385,True.intro⟩ pick386 state386 (by decide +kernel)
  have checked387 : impossible state387 := replay [] True.intro (fun _ => none) state387 (by decide +kernel)
  have checked388 : impossible state388 := replay [state387] ⟨checked387,True.intro⟩ pick388 state388 (by decide +kernel)
  have checked389 : impossible state389 := replay [state325,state346,state384,state386,state388] ⟨checked325,checked346,checked384,checked386,checked388,True.intro⟩ pick389 state389 (by decide +kernel)
  have checked390 : impossible state390 := replay [] True.intro (fun _ => none) state390 (by decide +kernel)
  have checked391 : impossible state391 := replay [] True.intro pick391 state391 (by decide +kernel)
  have checked392 : impossible state392 := replay [] True.intro pick392 state392 (by decide +kernel)
  have checked393 : impossible state393 := replay [] True.intro (fun _ => none) state393 (by decide +kernel)
  have checked394 : impossible state394 := replay [state390,state391,state392,state393] ⟨checked390,checked391,checked392,checked393,True.intro⟩ pick394 state394 (by decide +kernel)
  have checked395 : impossible state395 := replay [state394] ⟨checked394,True.intro⟩ pick395 state395 (by decide +kernel)
  have checked396 : impossible state396 := replay [] True.intro (fun _ => none) state396 (by decide +kernel)
  have checked397 : impossible state397 := replay [state322,state389,state395,state396] ⟨checked322,checked389,checked395,checked396,True.intro⟩ pick397 state397 (by decide +kernel)
  have checked398 : impossible state398 := replay [] True.intro pick398 state398 (by decide +kernel)
  have checked399 : impossible state399 := replay [state317,state397,state398] ⟨checked317,checked397,checked398,True.intro⟩ pick399 state399 (by decide +kernel)
  have checked400 : impossible state400 := replay [] True.intro (fun _ => none) state400 (by decide +kernel)
  have checked401 : impossible state401 := replay [state400] ⟨checked400,True.intro⟩ pick401 state401 (by decide +kernel)
  have checked402 : impossible state402 := replay [] True.intro (fun _ => none) state402 (by decide +kernel)
  have checked403 : impossible state403 := replay [] True.intro pick403 state403 (by decide +kernel)
  have checked404 : impossible state404 := replay [state402,state403] ⟨checked402,checked403,True.intro⟩ pick404 state404 (by decide +kernel)
  have checked405 : impossible state405 := replay [state404] ⟨checked404,True.intro⟩ pick405 state405 (by decide +kernel)
  have checked406 : impossible state406 := replay [] True.intro (fun _ => none) state406 (by decide +kernel)
  have checked407 : impossible state407 := replay [state401,state405,state406] ⟨checked401,checked405,checked406,True.intro⟩ pick407 state407 (by decide +kernel)
  have checked408 : impossible state408 := replay [] True.intro (fun _ => none) state408 (by decide +kernel)
  have checked409 : impossible state409 := replay [state408] ⟨checked408,True.intro⟩ pick409 state409 (by decide +kernel)
  have checked410 : impossible state410 := replay [] True.intro (fun _ => none) state410 (by decide +kernel)
  have checked411 : impossible state411 := replay [state410] ⟨checked410,True.intro⟩ (fun _ => none) state411 (by decide +kernel)
  have checked412 : impossible state412 := replay [state409,state411] ⟨checked409,checked411,True.intro⟩ (fun _ => none) state412 (by decide +kernel)
  have checked413 : impossible state413 := replay [state412] ⟨checked412,True.intro⟩ pick413 state413 (by decide +kernel)
  have checked414 : impossible state414 := replay [] True.intro (fun _ => none) state414 (by decide +kernel)
  have checked415 : impossible state415 := replay [] True.intro pick415 state415 (by decide +kernel)
  have checked416 : impossible state416 := replay [] True.intro (fun _ => none) state416 (by decide +kernel)
  have checked417 : impossible state417 := replay [] True.intro (fun _ => none) state417 (by decide +kernel)
  have checked418 : impossible state418 := replay [state417] ⟨checked417,True.intro⟩ pick418 state418 (by decide +kernel)
  have checked419 : impossible state419 := replay [state416,state418] ⟨checked416,checked418,True.intro⟩ pick419 state419 (by decide +kernel)
  have checked420 : impossible state420 := replay [] True.intro pick420 state420 (by decide +kernel)
  have checked421 : impossible state421 := replay [] True.intro (fun _ => none) state421 (by decide +kernel)
  have checked422 : impossible state422 := replay [state421] ⟨checked421,True.intro⟩ (fun _ => none) state422 (by decide +kernel)
  have checked423 : impossible state423 := replay [] True.intro (fun _ => none) state423 (by decide +kernel)
  have checked424 : impossible state424 := replay [] True.intro pick424 state424 (by decide +kernel)
  have checked425 : impossible state425 := replay [] True.intro (fun _ => none) state425 (by decide +kernel)
  have checked426 : impossible state426 := replay [state425] ⟨checked425,True.intro⟩ (fun _ => none) state426 (by decide +kernel)
  have checked427 : impossible state427 := replay [state424,state426] ⟨checked424,checked426,True.intro⟩ (fun _ => none) state427 (by decide +kernel)
  have checked428 : impossible state428 := replay [state423,state427] ⟨checked423,checked427,True.intro⟩ pick428 state428 (by decide +kernel)
  have checked429 : impossible state429 := replay [] True.intro (fun _ => none) state429 (by decide +kernel)
  have checked430 : impossible state430 := replay [] True.intro (fun _ => none) state430 (by decide +kernel)
  have checked431 : impossible state431 := replay [state430] ⟨checked430,True.intro⟩ pick431 state431 (by decide +kernel)
  have checked432 : impossible state432 := replay [] True.intro (fun _ => none) state432 (by decide +kernel)
  have checked433 : impossible state433 := replay [] True.intro (fun _ => none) state433 (by decide +kernel)
  have checked434 : impossible state434 := replay [state431,state432,state433] ⟨checked431,checked432,checked433,True.intro⟩ pick434 state434 (by decide +kernel)
  have checked435 : impossible state435 := replay [] True.intro (fun _ => none) state435 (by decide +kernel)
  have checked436 : impossible state436 := replay [] True.intro (fun _ => none) state436 (by decide +kernel)
  have checked437 : impossible state437 := replay [] True.intro (fun _ => none) state437 (by decide +kernel)
  have checked438 : impossible state438 := replay [state437] ⟨checked437,True.intro⟩ (fun _ => none) state438 (by decide +kernel)
  have checked439 : impossible state439 := replay [state436,state438] ⟨checked436,checked438,True.intro⟩ pick439 state439 (by decide +kernel)
  have checked440 : impossible state440 := replay [] True.intro (fun _ => none) state440 (by decide +kernel)
  have checked441 : impossible state441 := replay [] True.intro (fun _ => none) state441 (by decide +kernel)
  have checked442 : impossible state442 := replay [state441] ⟨checked441,True.intro⟩ (fun _ => none) state442 (by decide +kernel)
  have checked443 : impossible state443 := replay [] True.intro pick443 state443 (by decide +kernel)
  have checked444 : impossible state444 := replay [state442,state443] ⟨checked442,checked443,True.intro⟩ pick444 state444 (by decide +kernel)
  have checked445 : impossible state445 := replay [state429,state434,state435,state439,state440,state444] ⟨checked429,checked434,checked435,checked439,checked440,checked444,True.intro⟩ pick445 state445 (by decide +kernel)
  have checked446 : impossible state446 := replay [] True.intro (fun _ => none) state446 (by decide +kernel)
  have checked447 : impossible state447 := replay [] True.intro (fun _ => none) state447 (by decide +kernel)
  have checked448 : impossible state448 := replay [state447] ⟨checked447,True.intro⟩ (fun _ => none) state448 (by decide +kernel)
  have checked449 : impossible state449 := replay [state448] ⟨checked448,True.intro⟩ pick449 state449 (by decide +kernel)
  have checked450 : impossible state450 := replay [] True.intro pick450 state450 (by decide +kernel)
  have checked451 : impossible state451 := replay [state446,state449,state450] ⟨checked446,checked449,checked450,True.intro⟩ pick451 state451 (by decide +kernel)
  have checked452 : impossible state452 := replay [] True.intro (fun _ => none) state452 (by decide +kernel)
  have checked453 : impossible state453 := replay [] True.intro (fun _ => none) state453 (by decide +kernel)
  have checked454 : impossible state454 := replay [] True.intro pick454 state454 (by decide +kernel)
  have checked455 : impossible state455 := replay [state452,state453,state454] ⟨checked452,checked453,checked454,True.intro⟩ pick455 state455 (by decide +kernel)
  have checked456 : impossible state456 := replay [state455] ⟨checked455,True.intro⟩ pick456 state456 (by decide +kernel)
  have checked457 : impossible state457 := replay [state422,state428,state445,state451,state456] ⟨checked422,checked428,checked445,checked451,checked456,True.intro⟩ pick457 state457 (by decide +kernel)
  have checked458 : impossible state458 := replay [] True.intro (fun _ => none) state458 (by decide +kernel)
  have checked459 : impossible state459 := replay [] True.intro (fun _ => none) state459 (by decide +kernel)
  have checked460 : impossible state460 := replay [] True.intro pick460 state460 (by decide +kernel)
  have checked461 : impossible state461 := replay [state457,state458,state459,state460] ⟨checked457,checked458,checked459,checked460,True.intro⟩ pick461 state461 (by decide +kernel)
  have checked462 : impossible state462 := replay [state420,state461] ⟨checked420,checked461,True.intro⟩ pick462 state462 (by decide +kernel)
  have checked463 : impossible state463 := replay [state407,state413,state414,state415,state419,state462] ⟨checked407,checked413,checked414,checked415,checked419,checked462,True.intro⟩ pick463 state463 (by decide +kernel)
  have checked464 : impossible state464 := replay [] True.intro pick464 state464 (by decide +kernel)
  have checked465 : impossible state465 := replay [state464] ⟨checked464,True.intro⟩ pick465 state465 (by decide +kernel)
  have checked466 : impossible state466 := replay [state465] ⟨checked465,True.intro⟩ (fun _ => none) state466 (by decide +kernel)
  have checked467 : impossible state467 := replay [] True.intro (fun _ => none) state467 (by decide +kernel)
  have checked468 : impossible state468 := replay [state467] ⟨checked467,True.intro⟩ (fun _ => none) state468 (by decide +kernel)
  have checked469 : impossible state469 := replay [] True.intro pick469 state469 (by decide +kernel)
  have checked470 : impossible state470 := replay [state469] ⟨checked469,True.intro⟩ pick470 state470 (by decide +kernel)
  have checked471 : impossible state471 := replay [state470] ⟨checked470,True.intro⟩ pick471 state471 (by decide +kernel)
  have checked472 : impossible state472 := replay [] True.intro pick472 state472 (by decide +kernel)
  have checked473 : impossible state473 := replay [state471,state472] ⟨checked471,checked472,True.intro⟩ (fun _ => none) state473 (by decide +kernel)
  have checked474 : impossible state474 := replay [state466,state468,state473] ⟨checked466,checked468,checked473,True.intro⟩ pick474 state474 (by decide +kernel)
  have checked475 : impossible state475 := replay [state314,state399,state463,state474] ⟨checked314,checked399,checked463,checked474,True.intro⟩ pick475 state475 (by decide +kernel)
  have checked476 : impossible state476 := replay [] True.intro (fun _ => none) state476 (by decide +kernel)
  have checked477 : impossible state477 := replay [] True.intro pick477 state477 (by decide +kernel)
  have checked478 : impossible state478 := replay [state477] ⟨checked477,True.intro⟩ pick478 state478 (by decide +kernel)
  have checked479 : impossible state479 := replay [state476,state478] ⟨checked476,checked478,True.intro⟩ (fun _ => none) state479 (by decide +kernel)
  have checked480 : impossible state480 := replay [state479] ⟨checked479,True.intro⟩ (fun _ => none) state480 (by decide +kernel)
  have checked481 : impossible state481 := replay [state480] ⟨checked480,True.intro⟩ (fun _ => none) state481 (by decide +kernel)
  have checked482 : impossible state482 := replay [state481] ⟨checked481,True.intro⟩ pick482 state482 (by decide +kernel)
  have checked483 : impossible state483 := replay [] True.intro (fun _ => none) state483 (by decide +kernel)
  have checked484 : impossible state484 := replay [state271,state275,state285,state289,state475,state482,state483] ⟨checked271,checked275,checked285,checked289,checked475,checked482,checked483,True.intro⟩ pick484 state484 (by decide +kernel)
  have checked485 : impossible state485 := replay [] True.intro (fun _ => none) state485 (by decide +kernel)
  have checked486 : impossible state486 := replay [] True.intro pick486 state486 (by decide +kernel)
  have checked487 : impossible state487 := replay [] True.intro (fun _ => none) state487 (by decide +kernel)
  have checked488 : impossible state488 := replay [state487] ⟨checked487,True.intro⟩ pick488 state488 (by decide +kernel)
  have checked489 : impossible state489 := replay [state488] ⟨checked488,True.intro⟩ pick489 state489 (by decide +kernel)
  have checked490 : impossible state490 := replay [state489] ⟨checked489,True.intro⟩ pick490 state490 (by decide +kernel)
  have checked491 : impossible state491 := replay [state490] ⟨checked490,True.intro⟩ (fun _ => none) state491 (by decide +kernel)
  have checked492 : impossible state492 := replay [state491] ⟨checked491,True.intro⟩ pick492 state492 (by decide +kernel)
  have checked493 : impossible state493 := replay [] True.intro (fun _ => none) state493 (by decide +kernel)
  have checked494 : impossible state494 := replay [state486,state492,state493] ⟨checked486,checked492,checked493,True.intro⟩ pick494 state494 (by decide +kernel)
  have checked495 : impossible state495 := replay [] True.intro pick495 state495 (by decide +kernel)
  have checked496 : impossible state496 := replay [] True.intro pick496 state496 (by decide +kernel)
  have checked497 : impossible state497 := replay [state495,state496] ⟨checked495,checked496,True.intro⟩ pick497 state497 (by decide +kernel)
  have checked498 : impossible state498 := replay [] True.intro pick498 state498 (by decide +kernel)
  have checked499 : impossible state499 := replay [state498] ⟨checked498,True.intro⟩ (fun _ => none) state499 (by decide +kernel)
  have checked500 : impossible state500 := replay [] True.intro (fun _ => none) state500 (by decide +kernel)
  have checked501 : impossible state501 := replay [state485,state494,state497,state499,state500] ⟨checked485,checked494,checked497,checked499,checked500,True.intro⟩ (fun _ => none) state501 (by decide +kernel)
  have checked502 : impossible state502 := replay [] True.intro (fun _ => none) state502 (by decide +kernel)
  have checked503 : impossible state503 := replay [state502] ⟨checked502,True.intro⟩ pick503 state503 (by decide +kernel)
  have checked504 : impossible state504 := replay [] True.intro pick504 state504 (by decide +kernel)
  have checked505 : impossible state505 := replay [] True.intro (fun _ => none) state505 (by decide +kernel)
  have checked506 : impossible state506 := replay [state504,state505] ⟨checked504,checked505,True.intro⟩ (fun _ => none) state506 (by decide +kernel)
  have checked507 : impossible state507 := replay [] True.intro (fun _ => none) state507 (by decide +kernel)
  have checked508 : impossible state508 := replay [state507] ⟨checked507,True.intro⟩ pick508 state508 (by decide +kernel)
  have checked509 : impossible state509 := replay [state508] ⟨checked508,True.intro⟩ pick509 state509 (by decide +kernel)
  have checked510 : impossible state510 := replay [state509] ⟨checked509,True.intro⟩ (fun _ => none) state510 (by decide +kernel)
  have checked511 : impossible state511 := replay [state510] ⟨checked510,True.intro⟩ (fun _ => none) state511 (by decide +kernel)
  have checked512 : impossible state512 := replay [state511] ⟨checked511,True.intro⟩ (fun _ => none) state512 (by decide +kernel)
  have checked513 : impossible state513 := replay [] True.intro (fun _ => none) state513 (by decide +kernel)
  have checked514 : impossible state514 := replay [state513] ⟨checked513,True.intro⟩ (fun _ => none) state514 (by decide +kernel)
  have checked515 : impossible state515 := replay [state506,state512,state514] ⟨checked506,checked512,checked514,True.intro⟩ pick515 state515 (by decide +kernel)
  have checked516 : impossible state516 := replay [] True.intro pick516 state516 (by decide +kernel)
  have checked517 : impossible state517 := replay [state39,state41,state83,state265,state484,state501,state503,state515,state516] ⟨checked39,checked41,checked83,checked265,checked484,checked501,checked503,checked515,checked516,True.intro⟩ pick517 state517 (by decide +kernel)
  have checked518 : impossible state518 := replay [] True.intro (fun _ => none) state518 (by decide +kernel)
  have checked519 : impossible state519 := replay [state518] ⟨checked518,True.intro⟩ (fun _ => none) state519 (by decide +kernel)
  have checked520 : impossible state520 := replay [] True.intro (fun _ => none) state520 (by decide +kernel)
  have checked521 : impossible state521 := replay [] True.intro (fun _ => none) state521 (by decide +kernel)
  have checked522 : impossible state522 := replay [] True.intro (fun _ => none) state522 (by decide +kernel)
  have checked523 : impossible state523 := replay [state522] ⟨checked522,True.intro⟩ pick523 state523 (by decide +kernel)
  have checked524 : impossible state524 := replay [state521,state523] ⟨checked521,checked523,True.intro⟩ pick524 state524 (by decide +kernel)
  have checked525 : impossible state525 := replay [] True.intro (fun _ => none) state525 (by decide +kernel)
  have checked526 : impossible state526 := replay [state525] ⟨checked525,True.intro⟩ pick526 state526 (by decide +kernel)
  have checked527 : impossible state527 := replay [state524,state526] ⟨checked524,checked526,True.intro⟩ pick527 state527 (by decide +kernel)
  have checked528 : impossible state528 := replay [] True.intro (fun _ => none) state528 (by decide +kernel)
  have checked529 : impossible state529 := replay [] True.intro (fun _ => none) state529 (by decide +kernel)
  have checked530 : impossible state530 := replay [state529] ⟨checked529,True.intro⟩ pick530 state530 (by decide +kernel)
  have checked531 : impossible state531 := replay [state530] ⟨checked530,True.intro⟩ pick531 state531 (by decide +kernel)
  have checked532 : impossible state532 := replay [] True.intro pick532 state532 (by decide +kernel)
  have checked533 : impossible state533 := replay [state532] ⟨checked532,True.intro⟩ pick533 state533 (by decide +kernel)
  have checked534 : impossible state534 := replay [state533] ⟨checked533,True.intro⟩ (fun _ => none) state534 (by decide +kernel)
  have checked535 : impossible state535 := replay [state520,state527,state528,state531,state534] ⟨checked520,checked527,checked528,checked531,checked534,True.intro⟩ pick535 state535 (by decide +kernel)
  have checked536 : impossible state536 := replay [] True.intro (fun _ => none) state536 (by decide +kernel)
  have checked537 : impossible state537 := replay [] True.intro (fun _ => none) state537 (by decide +kernel)
  have checked538 : impossible state538 := replay [state537] ⟨checked537,True.intro⟩ (fun _ => none) state538 (by decide +kernel)
  have checked539 : impossible state539 := replay [] True.intro (fun _ => none) state539 (by decide +kernel)
  have checked540 : impossible state540 := replay [state539] ⟨checked539,True.intro⟩ (fun _ => none) state540 (by decide +kernel)
  have checked541 : impossible state541 := replay [state538,state540] ⟨checked538,checked540,True.intro⟩ (fun _ => none) state541 (by decide +kernel)
  have checked542 : impossible state542 := replay [state541] ⟨checked541,True.intro⟩ (fun _ => none) state542 (by decide +kernel)
  have checked543 : impossible state543 := replay [state536,state542] ⟨checked536,checked542,True.intro⟩ (fun _ => none) state543 (by decide +kernel)
  have checked544 : impossible state544 := replay [state543] ⟨checked543,True.intro⟩ pick544 state544 (by decide +kernel)
  have checked545 : impossible state545 := replay [] True.intro (fun _ => none) state545 (by decide +kernel)
  have checked546 : impossible state546 := replay [] True.intro (fun _ => none) state546 (by decide +kernel)
  have checked547 : impossible state547 := replay [] True.intro pick547 state547 (by decide +kernel)
  have checked548 : impossible state548 := replay [state545,state546,state547] ⟨checked545,checked546,checked547,True.intro⟩ pick548 state548 (by decide +kernel)
  have checked549 : impossible state549 := replay [] True.intro (fun _ => none) state549 (by decide +kernel)
  have checked550 : impossible state550 := replay [] True.intro (fun _ => none) state550 (by decide +kernel)
  have checked551 : impossible state551 := replay [] True.intro (fun _ => none) state551 (by decide +kernel)
  have checked552 : impossible state552 := replay [] True.intro (fun _ => none) state552 (by decide +kernel)
  have checked553 : impossible state553 := replay [state552] ⟨checked552,True.intro⟩ (fun _ => none) state553 (by decide +kernel)
  have checked554 : impossible state554 := replay [state553] ⟨checked553,True.intro⟩ pick554 state554 (by decide +kernel)
  have checked555 : impossible state555 := replay [] True.intro (fun _ => none) state555 (by decide +kernel)
  have checked556 : impossible state556 := replay [state555] ⟨checked555,True.intro⟩ pick556 state556 (by decide +kernel)
  have checked557 : impossible state557 := replay [] True.intro (fun _ => none) state557 (by decide +kernel)
  have checked558 : impossible state558 := replay [state556,state557] ⟨checked556,checked557,True.intro⟩ pick558 state558 (by decide +kernel)
  have checked559 : impossible state559 := replay [] True.intro (fun _ => none) state559 (by decide +kernel)
  have checked560 : impossible state560 := replay [state559] ⟨checked559,True.intro⟩ pick560 state560 (by decide +kernel)
  have checked561 : impossible state561 := replay [state551,state554,state558,state560] ⟨checked551,checked554,checked558,checked560,True.intro⟩ (fun _ => none) state561 (by decide +kernel)
  have checked562 : impossible state562 := replay [state544,state548,state549,state550,state561] ⟨checked544,checked548,checked549,checked550,checked561,True.intro⟩ pick562 state562 (by decide +kernel)
  have checked563 : impossible state563 := replay [state519,state535,state562] ⟨checked519,checked535,checked562,True.intro⟩ pick563 state563 (by decide +kernel)
  have checked564 : impossible state564 := replay [] True.intro (fun _ => none) state564 (by decide +kernel)
  have checked565 : impossible state565 := replay [state564] ⟨checked564,True.intro⟩ (fun _ => none) state565 (by decide +kernel)
  have checked566 : impossible state566 := replay [] True.intro (fun _ => none) state566 (by decide +kernel)
  have checked567 : impossible state567 := replay [] True.intro (fun _ => none) state567 (by decide +kernel)
  have checked568 : impossible state568 := replay [] True.intro (fun _ => none) state568 (by decide +kernel)
  have checked569 : impossible state569 := replay [state568] ⟨checked568,True.intro⟩ pick569 state569 (by decide +kernel)
  have checked570 : impossible state570 := replay [] True.intro (fun _ => none) state570 (by decide +kernel)
  have checked571 : impossible state571 := replay [] True.intro (fun _ => none) state571 (by decide +kernel)
  have checked572 : impossible state572 := replay [state570,state571] ⟨checked570,checked571,True.intro⟩ pick572 state572 (by decide +kernel)
  have checked573 : impossible state573 := replay [] True.intro pick573 state573 (by decide +kernel)
  have checked574 : impossible state574 := replay [] True.intro pick574 state574 (by decide +kernel)
  have checked575 : impossible state575 := replay [] True.intro (fun _ => none) state575 (by decide +kernel)
  have checked576 : impossible state576 := replay [state575] ⟨checked575,True.intro⟩ (fun _ => none) state576 (by decide +kernel)
  have checked577 : impossible state577 := replay [state574,state576] ⟨checked574,checked576,True.intro⟩ (fun _ => none) state577 (by decide +kernel)
  have checked578 : impossible state578 := replay [] True.intro (fun _ => none) state578 (by decide +kernel)
  have checked579 : impossible state579 := replay [] True.intro pick579 state579 (by decide +kernel)
  have checked580 : impossible state580 := replay [state572,state573,state577,state578,state579] ⟨checked572,checked573,checked577,checked578,checked579,True.intro⟩ pick580 state580 (by decide +kernel)
  have checked581 : impossible state581 := replay [] True.intro (fun _ => none) state581 (by decide +kernel)
  have checked582 : impossible state582 := replay [] True.intro pick582 state582 (by decide +kernel)
  have checked583 : impossible state583 := replay [state581,state582] ⟨checked581,checked582,True.intro⟩ (fun _ => none) state583 (by decide +kernel)
  have checked584 : impossible state584 := replay [state583] ⟨checked583,True.intro⟩ pick584 state584 (by decide +kernel)
  have checked585 : impossible state585 := replay [] True.intro pick585 state585 (by decide +kernel)
  have checked586 : impossible state586 := replay [state585] ⟨checked585,True.intro⟩ (fun _ => none) state586 (by decide +kernel)
  have checked587 : impossible state587 := replay [] True.intro pick587 state587 (by decide +kernel)
  have checked588 : impossible state588 := replay [] True.intro (fun _ => none) state588 (by decide +kernel)
  have checked589 : impossible state589 := replay [state587,state588] ⟨checked587,checked588,True.intro⟩ (fun _ => none) state589 (by decide +kernel)
  have checked590 : impossible state590 := replay [] True.intro (fun _ => none) state590 (by decide +kernel)
  have checked591 : impossible state591 := replay [] True.intro (fun _ => none) state591 (by decide +kernel)
  have checked592 : impossible state592 := replay [] True.intro pick592 state592 (by decide +kernel)
  have checked593 : impossible state593 := replay [state586,state589,state590,state591,state592] ⟨checked586,checked589,checked590,checked591,checked592,True.intro⟩ (fun _ => none) state593 (by decide +kernel)
  have checked594 : impossible state594 := replay [] True.intro (fun _ => none) state594 (by decide +kernel)
  have checked595 : impossible state595 := replay [] True.intro (fun _ => none) state595 (by decide +kernel)
  have checked596 : impossible state596 := replay [state593,state594,state595] ⟨checked593,checked594,checked595,True.intro⟩ pick596 state596 (by decide +kernel)
  have checked597 : impossible state597 := replay [state584,state596] ⟨checked584,checked596,True.intro⟩ pick597 state597 (by decide +kernel)
  have checked598 : impossible state598 := replay [] True.intro (fun _ => none) state598 (by decide +kernel)
  have checked599 : impossible state599 := replay [state597,state598] ⟨checked597,checked598,True.intro⟩ (fun _ => none) state599 (by decide +kernel)
  have checked600 : impossible state600 := replay [state599] ⟨checked599,True.intro⟩ pick600 state600 (by decide +kernel)
  have checked601 : impossible state601 := replay [] True.intro pick601 state601 (by decide +kernel)
  have checked602 : impossible state602 := replay [state601] ⟨checked601,True.intro⟩ (fun _ => none) state602 (by decide +kernel)
  have checked603 : impossible state603 := replay [state602] ⟨checked602,True.intro⟩ pick603 state603 (by decide +kernel)
  have checked604 : impossible state604 := replay [] True.intro pick604 state604 (by decide +kernel)
  have checked605 : impossible state605 := replay [state580,state600,state603,state604] ⟨checked580,checked600,checked603,checked604,True.intro⟩ pick605 state605 (by decide +kernel)
  have checked606 : impossible state606 := replay [state566,state567,state569,state605] ⟨checked566,checked567,checked569,checked605,True.intro⟩ (fun _ => none) state606 (by decide +kernel)
  have checked607 : impossible state607 := replay [] True.intro (fun _ => none) state607 (by decide +kernel)
  have checked608 : impossible state608 := replay [state607] ⟨checked607,True.intro⟩ (fun _ => none) state608 (by decide +kernel)
  have checked609 : impossible state609 := replay [] True.intro pick609 state609 (by decide +kernel)
  have checked610 : impossible state610 := replay [state608,state609] ⟨checked608,checked609,True.intro⟩ (fun _ => none) state610 (by decide +kernel)
  have checked611 : impossible state611 := replay [] True.intro (fun _ => none) state611 (by decide +kernel)
  have checked612 : impossible state612 := replay [state611] ⟨checked611,True.intro⟩ (fun _ => none) state612 (by decide +kernel)
  have checked613 : impossible state613 := replay [state612] ⟨checked612,True.intro⟩ (fun _ => none) state613 (by decide +kernel)
  have checked614 : impossible state614 := replay [] True.intro pick614 state614 (by decide +kernel)
  have checked615 : impossible state615 := replay [state614] ⟨checked614,True.intro⟩ (fun _ => none) state615 (by decide +kernel)
  have checked616 : impossible state616 := replay [] True.intro (fun _ => none) state616 (by decide +kernel)
  have checked617 : impossible state617 := replay [state616] ⟨checked616,True.intro⟩ (fun _ => none) state617 (by decide +kernel)
  have checked618 : impossible state618 := replay [] True.intro pick618 state618 (by decide +kernel)
  have checked619 : impossible state619 := replay [state617,state618] ⟨checked617,checked618,True.intro⟩ pick619 state619 (by decide +kernel)
  have checked620 : impossible state620 := replay [] True.intro pick620 state620 (by decide +kernel)
  have checked621 : impossible state621 := replay [state615,state619,state620] ⟨checked615,checked619,checked620,True.intro⟩ pick621 state621 (by decide +kernel)
  have checked622 : impossible state622 := replay [] True.intro (fun _ => none) state622 (by decide +kernel)
  have checked623 : impossible state623 := replay [state622] ⟨checked622,True.intro⟩ (fun _ => none) state623 (by decide +kernel)
  have checked624 : impossible state624 := replay [state623] ⟨checked623,True.intro⟩ (fun _ => none) state624 (by decide +kernel)
  have checked625 : impossible state625 := replay [state621,state624] ⟨checked621,checked624,True.intro⟩ (fun _ => none) state625 (by decide +kernel)
  have checked626 : impossible state626 := replay [state625] ⟨checked625,True.intro⟩ (fun _ => none) state626 (by decide +kernel)
  have checked627 : impossible state627 := replay [state610,state613,state626] ⟨checked610,checked613,checked626,True.intro⟩ pick627 state627 (by decide +kernel)
  have checked628 : impossible state628 := replay [] True.intro (fun _ => none) state628 (by decide +kernel)
  have checked629 : impossible state629 := replay [state628] ⟨checked628,True.intro⟩ (fun _ => none) state629 (by decide +kernel)
  have checked630 : impossible state630 := replay [state629] ⟨checked629,True.intro⟩ (fun _ => none) state630 (by decide +kernel)
  have checked631 : impossible state631 := replay [] True.intro (fun _ => none) state631 (by decide +kernel)
  have checked632 : impossible state632 := replay [state631] ⟨checked631,True.intro⟩ (fun _ => none) state632 (by decide +kernel)
  have checked633 : impossible state633 := replay [] True.intro (fun _ => none) state633 (by decide +kernel)
  have checked634 : impossible state634 := replay [state632,state633] ⟨checked632,checked633,True.intro⟩ (fun _ => none) state634 (by decide +kernel)
  have checked635 : impossible state635 := replay [state634] ⟨checked634,True.intro⟩ pick635 state635 (by decide +kernel)
  have checked636 : impossible state636 := replay [state635] ⟨checked635,True.intro⟩ pick636 state636 (by decide +kernel)
  have checked637 : impossible state637 := replay [] True.intro (fun _ => none) state637 (by decide +kernel)
  have checked638 : impossible state638 := replay [state630,state636,state637] ⟨checked630,checked636,checked637,True.intro⟩ pick638 state638 (by decide +kernel)
  have checked639 : impossible state639 := replay [] True.intro pick639 state639 (by decide +kernel)
  have checked640 : impossible state640 := replay [state638,state639] ⟨checked638,checked639,True.intro⟩ pick640 state640 (by decide +kernel)
  have checked641 : impossible state641 := replay [state565,state606,state627,state640] ⟨checked565,checked606,checked627,checked640,True.intro⟩ pick641 state641 (by decide +kernel)
  have checked642 : impossible state642 := replay [] True.intro (fun _ => none) state642 (by decide +kernel)
  have checked643 : impossible state643 := replay [] True.intro (fun _ => none) state643 (by decide +kernel)
  have checked644 : impossible state644 := replay [state643] ⟨checked643,True.intro⟩ (fun _ => none) state644 (by decide +kernel)
  have checked645 : impossible state645 := replay [] True.intro (fun _ => none) state645 (by decide +kernel)
  have checked646 : impossible state646 := replay [state645] ⟨checked645,True.intro⟩ (fun _ => none) state646 (by decide +kernel)
  have checked647 : impossible state647 := replay [] True.intro (fun _ => none) state647 (by decide +kernel)
  have checked648 : impossible state648 := replay [] True.intro pick648 state648 (by decide +kernel)
  have checked649 : impossible state649 := replay [state644,state646,state647,state648] ⟨checked644,checked646,checked647,checked648,True.intro⟩ pick649 state649 (by decide +kernel)
  have checked650 : impossible state650 := replay [state642,state649] ⟨checked642,checked649,True.intro⟩ pick650 state650 (by decide +kernel)
  have checked651 : impossible state651 := replay [state650] ⟨checked650,True.intro⟩ (fun _ => none) state651 (by decide +kernel)
  have checked652 : impossible state652 := replay [] True.intro (fun _ => none) state652 (by decide +kernel)
  have checked653 : impossible state653 := replay [] True.intro pick653 state653 (by decide +kernel)
  have checked654 : impossible state654 := replay [] True.intro (fun _ => none) state654 (by decide +kernel)
  have checked655 : impossible state655 := replay [state653,state654] ⟨checked653,checked654,True.intro⟩ pick655 state655 (by decide +kernel)
  have checked656 : impossible state656 := replay [state652,state655] ⟨checked652,checked655,True.intro⟩ (fun _ => none) state656 (by decide +kernel)
  have checked657 : impossible state657 := replay [state656] ⟨checked656,True.intro⟩ (fun _ => none) state657 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state35,state517,state563,state641,state651,state657] ⟨checked35,checked517,checked563,checked641,checked651,checked657,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT61127.Search

namespace OMA.SuppliersT61127.Search

/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,61,127,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n73 : 73∉P) (n103 : 103∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n73,n103⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT61127.Search
#print axioms OMA.SuppliersT61127.Search.branch_impossible
