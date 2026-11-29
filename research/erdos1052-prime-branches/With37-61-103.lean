import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT61103.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,61,103,137,257,547}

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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠73 ∧ q≠127)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n127 : p≠127 := fun eq => C.no127 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n73,n127]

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

def initial : State := ⟨3,[37,61,103],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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

end OMA.SuppliersT61103.Search

namespace OMA.SuppliersT61103.Search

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

end OMA.SuppliersT61103.Search


namespace OMA.SuppliersT61103.Search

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

end OMA.SuppliersT61103.Search


namespace OMA.SuppliersT61103.Search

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

end OMA.SuppliersT61103.Search

namespace OMA.SuppliersT61103.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 7807 then (if q < 3901 then (if q < 2047 then (if q < 1853 then 17 else 17) else (if q < 3071 then 23 else (if q < 3551 then 37 else 53))) else (if q < 5321 then (if q < 4607 then 47 else 17) else (if q < 6583 then 17 else (if q < 7093 then 29 else 41)))) else (if q < 19771 then (if q < 11707 then (if q < 10643 then 37 else 29) else (if q < 14191 then 23 else (if q < 18943 then 23 else 19))) else (if q < 23411 then (if q < 21311 then 17 else 101) else (if q < 23423 then 41 else (if q < 29621 then 59 else 19)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 56831 then (if q < 42563 then (if q < 36103 then (if q < 32761 then 43 else 181) else (if q < 36863 then 79 else (if q < 39547 then 191 else 71))) else (if q < 46847 then (if q < 42617 then 31 else 19) else (if q < 49141 then 79 else (if q < 49151 then 157 else 23)))) else (if q < 81251 then (if q < 79003 then (if q < 62431 then 17 else 149) else (if q < 79007 then 199 else (if q < 79097 then 41 else 19))) else (if q < 98291 then (if q < 93661 then 31 else 229) else (if q < 98303 then 227 else (if q < 105463 then 197 else 263)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 216427 then (if q < 147431 then (if q < 118487 then (if q < 113653 then 17 else 89) else (if q < 118511 then 47 else (if q < 121801 then 37 else 349))) else (if q < 187391 then (if q < 158173 then 379 else 61) else (if q < 196571 then 17 else (if q < 196607 then 17 else 421)))) else (if q < 303103 then (if q < 227327 then (if q < 227287 then 17 else 167) else (if q < 294851 then 59 else (if q < 294863 then 43 else 71))) else (if q < 340511 then (if q < 316411 then 47 else 23) else (if q < 340943 then 37 else (if q < 340961 then 367 else 59)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 603167 then (if q < 454591 then (if q < 433231 then (if q < 401623 then 19 else 223) else (if q < 433343 then 29 else (if q < 454567 then 23 else 41))) else (if q < 577783 then (if q < 524191 then 83 else 19) else (if q < 589703 then 23 else (if q < 589727 then 19 else 241)))) else (if q < 681851 then (if q < 632063 then (if q < 631933 then 31 else 41) else (if q < 632767 then 23 else (if q < 632831 then 53 else 43))) else (if q < 681887 then (if q < 681881 then 43 else 23) else (if q < 749311 then 17 else (if q < 786287 then 163 else 37)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 1206311 then (if q < 1048441 then (if q < 999301 then (if q < 909163 then 839 else 181) else (if q < 999391 then 181 else (if q < 999421 then 97 else 53))) else (if q < 1179407 then (if q < 1096013 then 17 else 1033) else (if q < 1204627 then 859 else (if q < 1206091 then 101 else 653)))) else (if q < 1363723 then (if q < 1265647 then (if q < 1264127 then 37 else 19) else (if q < 1298201 then 19 else (if q < 1362047 then 229 else 31))) else (if q < 1461643 then (if q < 1363763 then 17 else 19) else (if q < 1498891 then 17 else (if q < 1499083 then 19 else 41)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 1818463 then (if q < 1687423 then (if q < 1572541 then (if q < 1499131 then 373 else 59) else (if q < 1572671 then 89 else (if q < 1572863 then 23 else 71))) else (if q < 1818253 then (if q < 1733131 then 29 else 821) else (if q < 1818301 then 193 else (if q < 1818367 then 541 else 31)))) else (if q < 1948831 then (if q < 1818623 then (if q < 1818493 then 167 else 151) else (if q < 1895801 then 19 else (if q < 1895807 then 19 else 503))) else (if q < 1998847 then (if q < 1998481 then 257 else 37) else (if q < 2096767 then 991 else (if q < 2192027 then 233 else 53)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 2923243 then (if q < 2531327 then (if q < 2412623 then (if q < 2358847 then 107 else 263) else (if q < 2528191 then 17 else (if q < 2531071 then 29 else 89))) else (if q < 2599697 then (if q < 2596403 then 67 else 1021) else (if q < 2727551 then 97 else (if q < 2922727 then 47 else 229)))) else (if q < 3145343 then (if q < 2998271 then (if q < 2997661 then 101 else 17) else (if q < 3145151 then 47 else (if q < 3145213 then 41 else 761))) else (if q < 3466703 then (if q < 3375103 then 61 else 19) else (if q < 3636803 then 43 else (if q < 3637247 then 29 else 61)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 5061631 then (if q < 4717681 then (if q < 3997207 then (if q < 3791603 then 47 else 149) else (if q < 3997687 then 53 else (if q < 4193767 then 317 else 41))) else (if q < 4819483 then (if q < 4818511 then 19 else 73) else (if q < 4819487 then 17 else (if q < 5056511 then 181 else 593)))) else (if q < 5454983 then (if q < 5192497 then (if q < 5062627 then 17 else 1847) else (if q < 5192807 then 17 else (if q < 5454907 then 521 else 563))) else (if q < 5995567 then (if q < 5455103 then 103 else 29) else (if q < 5995811 then 337 else (if q < 5996351 then 19 else 103)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 6923743 then (if q < 6290663 then (if q < 6290303 then (if q < 6290287 then 1453 else 1019) else (if q < 6290651 then 29 else (if q < 6290653 then 29 else 19))) else (if q < 6291443 then (if q < 6291407 then 17 else 1873) else (if q < 6425983 then 23 else (if q < 6433663 then 17 else 811)))) else (if q < 7227767 then (if q < 6933281 then (if q < 6925693 then 17 else 29) else (if q < 6933503 then 23 else (if q < 7227763 then 59 else 1217))) else (if q < 7273471 then (if q < 7273207 then 41 else 83) else (if q < 7429921 then 113 else (if q < 7583207 then 137 else 17)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 10110973 then (if q < 8388607 then (if q < 7795453 then (if q < 7795327 then 239 else 373) else (if q < 7993927 then 19 else (if q < 8387551 then 17 else 137))) else (if q < 9435367 then (if q < 8993107 then 47 else 151) else (if q < 9638731 then 107 else (if q < 9699253 then 41 else 19)))) else (if q < 10910111 then (if q < 10125263 then (if q < 10112503 then 79 else 19) else (if q < 10896377 then 29 else (if q < 10896383 then 293 else 269))) else (if q < 11692987 then (if q < 11692591 then 191 else 743) else (if q < 11692991 then 151 else (if q < 11693183 then 17 else 2591)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 13864933 then (if q < 12581363 then (if q < 11993063 then (if q < 11993053 then 3371 else 881) else (if q < 11993087 then 31 else (if q < 12581311 then 43 else 61))) else (if q < 12582887 then (if q < 12582883 then 19 else 19) else (if q < 13497943 then 47 else (if q < 13864567 then 101 else 1483)))) else (if q < 14548991 then (if q < 13867003 then (if q < 13866563 then 103 else 431) else (if q < 14532607 then 127 else (if q < 14546431 then 1873 else 41))) else (if q < 15990661 then (if q < 15988831 then 17 else 29) else (if q < 16775071 then 223 else (if q < 16775167 then 1447 else 1531)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 20226047 then (if q < 18871283 then (if q < 18489343 then (if q < 17985971 then 71 else 479) else (if q < 18870503 then 109 else (if q < 18870751 then 29 else 67))) else (if q < 19301131 then (if q < 19300991 then 79 else 1471) else (if q < 20221951 then 19 else (if q < 20225983 then 31 else 71)))) else (if q < 21792767 then (if q < 20246503 then (if q < 20246263 then 439 else 29) else (if q < 20248573 then 31 else (if q < 20250511 then 107 else 23))) else (if q < 21819583 then (if q < 21819047 then 131 else 151) else (if q < 21819631 then 283 else (if q < 21820223 then 2351 else 1663)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 25160671 then (if q < 23386343 then (if q < 23386303 then (if q < 23381557 then 827 else 1009) else (if q < 23386331 then 53 else (if q < 23386333 then 23 else 139))) else (if q < 23386367 then (if q < 23386361 then 1667 else 59) else (if q < 23985343 then 43 else (if q < 23985407 then 23 else 29)))) else (if q < 25162751 then (if q < 25162607 then (if q < 25161151 then 2531 else 2027) else (if q < 25162723 then 31 else (if q < 25162727 then 227 else 113))) else (if q < 25165747 then (if q < 25165631 then 787 else 233) else (if q < 25165823 then 19 else (if q < 25734343 then 19 else 2803)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 30332831 then (if q < 29065207 then (if q < 27733127 then (if q < 27000703 then 643 else 157) else (if q < 27733631 then 31 else (if q < 29057023 then 269 else 19))) else (if q < 29093887 then (if q < 29092831 then 2267 else 17) else (if q < 29097983 then 41 else (if q < 29719687 then 877 else 73)))) else (if q < 31977541 then (if q < 30332927 then (if q < 30332921 then 3499 else 61) else (if q < 31181767 then 29 else (if q < 31181791 then 23 else 17))) else (if q < 33550207 then (if q < 31981561 then 79 else 467) else (if q < 33550303 then 761 else (if q < 33554431 then 29 else 31)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 40451071 then (if q < 38554927 then (if q < 37741051 then (if q < 36974173 then 23 else 71) else (if q < 37741453 then 97 else (if q < 38547973 then 2221 else 31))) else (if q < 38792353 then (if q < 38555903 then 2243 else 157) else (if q < 38797237 then 151 else (if q < 40447157 then 73 else 31)))) else (if q < 43639291 then (if q < 40497151 then (if q < 40452091 then 479 else 53) else (if q < 40500727 then 19 else (if q < 43585511 then 59 else 127))) else (if q < 46771903 then (if q < 46770343 then 59 else 19) else (if q < 46772587 then 23 else (if q < 46772723 then 1423 else 463)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 50331503 then (if q < 50325311 then (if q < 50321407 then (if q < 47966251 then 23 else 71) else (if q < 50323423 then 2213 else (if q < 50323453 then 4099 else 197))) else (if q < 50325503 then (if q < 50325427 then 23 else 61) else (if q < 50331251 then 1201 else (if q < 50331263 then 2707 else 97)))) else (if q < 53929543 then (if q < 50331583 then (if q < 50331551 then 53 else 19) else (if q < 50331647 then 1289 else (if q < 51466423 then 6563 else 271))) else (if q < 55468031 then (if q < 55459003 then 19 else 23) else (if q < 57822143 then 853 else (if q < 58106953 then 29 else 61)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 63951421 then (if q < 58195523 then (if q < 58185727 then (if q < 58184053 then 719 else 79) else (if q < 58187263 then 5233 else (if q < 58188863 then 23 else 4289))) else (if q < 59440351 then (if q < 58195967 then 41 else 197) else (if q < 60665663 then 179 else (if q < 62363647 then 347 else 467)))) else (if q < 67096573 then (if q < 63961087 then (if q < 63955327 then 97 else 5821) else (if q < 63963013 then 19 else (if q < 63963127 then 31 else 619))) else (if q < 67108333 then (if q < 67100287 then 397 else 29) else (if q < 70144891 then 17 else (if q < 71943887 then 41 else 47)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 77594623 then (if q < 77111807 then (if q < 75483007 then (if q < 75482941 then 4289 else 17) else (if q < 77107903 then 59 else (if q < 77111743 then 17 else 7229))) else (if q < 77204527 then (if q < 77203967 then 5521 else 8389) else (if q < 77204983 then 3461 else (if q < 77594401 then 353 else 29)))) else (if q < 81002111 then (if q < 80904133 then (if q < 80891023 then 61 else 23) else (if q < 80904191 then 23 else (if q < 80986111 then 2633 else 41))) else (if q < 87276191 then (if q < 87177907 then 19 else 193) else (if q < 89160527 then 23 else (if q < 93526231 then 41 else 17)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 95943971 then (if q < 95925061 then (if q < 93545303 then (if q < 93540703 then 79 else 1237) else (if q < 93545447 then 19 else (if q < 93545471 then 2083 else 139))) else (if q < 95929087 then (if q < 95929081 then 6661 else 19) else (if q < 95941501 then 43 else (if q < 95941631 then 53 else 1429)))) else (if q < 100650863 then (if q < 95944703 then (if q < 95944447 then 17 else 17) else (if q < 100642687 then 73 else (if q < 100650463 then 23 else 4451))) else (if q < 100651007 then (if q < 100650911 then 17 else 5821) else (if q < 100662503 then 6761 else (if q < 100663007 then 41 else 19)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 116391787 then (if q < 110935841 then (if q < 102938623 then (if q < 102815743 then 17 else 47) else (if q < 110809183 then 971 else (if q < 110811013 then 41 else 167))) else (if q < 116371327 then (if q < 115643921 then 103 else 2531) else (if q < 116375551 then 37 else (if q < 116377727 then 19 else 67)))) else (if q < 121331711 then (if q < 118880581 then (if q < 118878751 then 47 else 353) else (if q < 121331597 then 97 else (if q < 121331687 then 79 else 71))) else (if q < 124727167 then (if q < 124727047 then 547 else 43) else (if q < 127902847 then 31 else (if q < 127910533 then 29 else 17)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 150965887 then (if q < 134217463 then (if q < 134200831 then (if q < 134193151 then 43 else 1381) else (if q < 134216671 then 41 else (if q < 134216701 then 229 else 31))) else (if q < 140289791 then (if q < 140289493 then 19 else 1607) else (if q < 147912703 then 29 else (if q < 150964207 then 229 else 1279)))) else (if q < 161775463 then (if q < 155170153 then (if q < 154219711 then 19 else 3637) else (if q < 155188063 then 61 else (if q < 155188951 then 157 else 67))) else (if q < 161800063 then (if q < 161775583 then 41 else 23) else (if q < 161804287 then 41 else (if q < 161808271 then 23 else 641)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 191883007 then (if q < 187090571 then (if q < 187058023 then (if q < 178312027 then 127 else 71) else (if q < 187062961 then 2423 else (if q < 187081471 then 19 else 23))) else (if q < 187090751 then (if q < 187090583 then 29 else 53) else (if q < 191823871 then 71 else (if q < 191865983 then 41 else 179)))) else (if q < 201269251 then (if q < 191889041 then (if q < 191889023 then 659 else 23) else (if q < 191889163 then 73 else (if q < 191889407 then 31 else 67))) else (if q < 201293821 then (if q < 201285631 then 23 else 47) else (if q < 201300863 then 17 else (if q < 201300991 then 3089 else 19)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 232745983 then (if q < 231287843 then (if q < 201326591 then (if q < 201326207 then 1319 else 29) else (if q < 215744383 then 1223 else (if q < 221872127 then 101 else 29))) else (if q < 232521727 then (if q < 232517503 then 2617 else 1931) else (if q < 232742911 then 37 else (if q < 232745833 then 23 else 47)))) else (if q < 242663423 then (if q < 232767487 then (if q < 232755233 then 523 else 47) else (if q < 232783427 then 10223 else (if q < 242662631 then 3529 else 43))) else (if q < 249454201 then (if q < 249454111 then 17 else 37) else (if q < 249454207 then 29 else (if q < 249454441 then 3499 else 2113)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 301928063 then (if q < 268401151 then (if q < 255821311 then (if q < 255805687 then 19 else 71) else (if q < 255852031 then 491 else (if q < 267427267 then 9013 else 3433))) else (if q < 280579567 then (if q < 280578691 then 17 else 79) else (if q < 280579577 then 157 else (if q < 295829503 then 17 else 89)))) else (if q < 323616571 then (if q < 301931767 then (if q < 301928383 then 67 else 23) else (if q < 310340311 then 43 else (if q < 323551231 then 23 else 29))) else (if q < 323885131 then (if q < 323616767 then 5639 else 67) else (if q < 323977183 then 47 else (if q < 324005881 then 29 else 3847)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 383729893 then (if q < 374181503 then (if q < 374106037 then (if q < 349104323 then 16787 else 73) else (if q < 374181167 then 137 else (if q < 374181307 then 149 else 19))) else (if q < 374181823 then (if q < 374181791 then 23 else 15241) else (if q < 383700727 then 367 else (if q < 383716351 then 17 else 79)))) else (if q < 383777791 then (if q < 383766007 then (if q < 383731967 then 43 else 761) else (if q < 383777717 then 17 else (if q < 383777773 then 53 else 109))) else (if q < 383778763 then (if q < 383778047 then 71 else 31) else (if q < 383778767 then 37 else (if q < 383778803 then 601 else 83)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 432011263 then (if q < 402652031 then (if q < 402602491 then (if q < 402578431 then 53 else 31) else (if q < 402603583 then 1321 else (if q < 402604031 then 71 else 103))) else (if q < 402652391 then (if q < 402652387 then 967 else 43) else (if q < 402653183 then 2551 else (if q < 431980543 then 47 else 71)))) else (if q < 465502207 then (if q < 465473023 then (if q < 443743367 then 47 else 17) else (if q < 465485311 then 283 else (if q < 465491671 then 137 else 17))) else (if q < 465510467 then (if q < 465508543 then 79 else 853) else (if q < 465566411 then 233 else (if q < 465566851 then 1153 else 23)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 511701061 then (if q < 498900991 then (if q < 485325311 then (if q < 485325263 then 29 else 37) else (if q < 485325823 then 139 else (if q < 498848281 then 53 else 151))) else (if q < 498908407 then (if q < 498908191 then 59 else 2371) else (if q < 498908887 then 37 else (if q < 511640671 then 773 else 353)))) else (if q < 561159167 then (if q < 536803327 then (if q < 511705087 then 53 else 29) else (if q < 536870911 then 5197 else (if q < 561157391 then 233 else 21323))) else (if q < 575551103 then (if q < 575551091 then 19 else 149) else (if q < 575557447 then 23 else (if q < 591586783 then 157 else 103)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 620680327 then (if q < 616767583 then (if q < 603856111 then (if q < 591658933 then 421 else 3917) else (if q < 603863551 then 907 else (if q < 603864061 then 23 else 19))) else (if q < 616894097 then (if q < 616874711 then 73 else 571) else (if q < 617499331 then 83 else (if q < 617636101 then 23 else 103)))) else (if q < 647888893 then (if q < 647233151 then (if q < 647233087 then 79 else 23) else (if q < 647233471 then 103 else (if q < 647880703 then 1109 else 7193))) else (if q < 648011743 then (if q < 648011647 then 1301 else 14891) else (if q < 698208647 then 347 else (if q < 698209531 then 131 else 911)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 748362751 then (if q < 748325887 then (if q < 713282263 then (if q < 713248111 then 269 else 929) else (if q < 713283247 then 37 else (if q < 748325293 then 31 else 929))) else (if q < 748362323 then (if q < 748362287 then 19 else 17) else (if q < 748362611 then 157 else (if q < 748362623 then 83 else 47)))) else (if q < 767557487 then (if q < 767401471 then (if q < 748363331 then 5507 else 22699) else (if q < 767432671 then 17 else (if q < 767556077 then 89 else 13007))) else (if q < 804995101 then (if q < 767557607 then 9403 else 53) else (if q < 805175263 then 17 else (if q < 805204991 then 5059 else 53)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 887485993 then (if q < 805305343 then (if q < 805300031 then (if q < 805206911 then 1201 else 7681) else (if q < 805304063 then 3037 else (if q < 805304783 then 47 else 113))) else (if q < 822525463 then (if q < 805306367 then 211 else 15683) else (if q < 862971463 then 29 else (if q < 887307943 then 3257 else 9199)))) else (if q < 931016791 then (if q < 930899467 then (if q < 925153783 then 14771 else 8017) else (if q < 930944863 then 61 else (if q < 930996223 then 29 else 59))) else (if q < 931020787 then (if q < 931020491 then 67 else 61) else (if q < 931128161 then 307 else (if q < 931128383 then 349 else 19)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 997816447 then (if q < 951045631 then (if q < 931135483 then (if q < 931133711 then 17 else 29) else (if q < 951043801 then 11471 else (if q < 951044167 then 17 else 367))) else (if q < 970650623 then (if q < 970643143 then 509 else 41) else (if q < 970652783 then 23 else (if q < 997680181 then 37 else 613)))) else (if q < 1023285247 then (if q < 997818103 then (if q < 997817341 then 199 else 103) else (if q < 1023222751 then 1129 else (if q < 1023283783 then 19 else 2423))) else (if q < 1023408103 then (if q < 1023402361 then 2797 else 9007) else (if q < 1073545183 then 97 else (if q < 1073604607 then 1483 else 43)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 1233787903 then (if q < 1207713791 then (if q < 1073733631 then (if q < 1073733613 then 19 else 29) else (if q < 1122314783 then 8941 else (if q < 1122318271 then 61 else 26387))) else (if q < 1207728127 then (if q < 1207727071 then 1609 else 6113) else (if q < 1233726463 then 17 else (if q < 1233749423 then 23 else 37)))) else (if q < 1294466287 then (if q < 1241513983 then (if q < 1241511541 then 17 else 67) else (if q < 1294204927 then 29 else (if q < 1294466143 then 43 else 19))) else (if q < 1295540527 then (if q < 1294467071 then 31 else 23) else (if q < 1295730703 then 23 else (if q < 1296023527 then 2683 else 23)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 1535103551 then (if q < 1496725247 then (if q < 1496423041 then (if q < 1426566487 then 773 else 37) else (if q < 1496651263 then 31 else (if q < 1496725211 then 31 else 2719))) else (if q < 1534800991 then (if q < 1496726663 then 19 else 593) else (if q < 1534926163 then 163 else (if q < 1534927871 then 53 else 43)))) else (if q < 1610406911 then (if q < 1535111167 then (if q < 1535110903 then 1091 else 36947) else (if q < 1535112167 then 37 else (if q < 1610350591 then 47 else 839))) else (if q < 1610413823 then (if q < 1610407933 then 163 else 31) else (if q < 1610414587 then 31 else (if q < 1610414591 then 137 else 3929)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 1774963481 then (if q < 1610609551 then (if q < 1610600447 then (if q < 1610600443 then 71 else 31) else (if q < 1610607871 then 1823 else (if q < 1610608127 then 43 else 349))) else (if q < 1774615903 then (if q < 1772946943 then 197 else 19) else (if q < 1774688053 then 19 else (if q < 1774751323 then 509 else 23)))) else (if q < 1861967797 then (if q < 1861667881 then (if q < 1774973471 then 53 else 47) else (if q < 1861667887 then 113 else (if q < 1861941247 then 59 else 61))) else (if q < 1862036543 then (if q < 1862008831 then 1553 else 31) else (if q < 1862043583 then 2659 else (if q < 1862256751 then 137 else 179)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 2046445567 then (if q < 1995632767 then (if q < 1941301247 then (if q < 1902089311 then 1783 else 2539) else (if q < 1941305567 then 17 else (if q < 1995603943 then 28477 else 83))) else (if q < 1995633631 then (if q < 1995633151 then 29 else 33857) else (if q < 1995634687 then 19 else (if q < 1995635533 then 43 else 367)))) else (if q < 2147090431 then (if q < 2046804247 then (if q < 2046568543 then 17 else 23) else (if q < 2046819967 then 23 else (if q < 2046820081 then 47 else 41))) else (if q < 2147466751 then (if q < 2147213311 then 7247 else 71) else (if q < 2147479423 then 31 else (if q < 2244629567 then 17 else 97)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 2470559743 then (if q < 2366631517 then (if q < 2302204367 then (if q < 2302204171 then 1049 else 431) else (if q < 2302229791 then 31 else (if q < 2366603263 then 19 else 191))) else (if q < 2415424511 then (if q < 2415424447 then 149 else 17) else (if q < 2415454207 then 23 else (if q < 2467577611 then 4679 else 107)))) else (if q < 2588933887 then (if q < 2482724863 then (if q < 2482715383 then 23 else 31) else (if q < 2483008357 then 17 else (if q < 2588401663 then 15601 else 823))) else (if q < 2591521783 then (if q < 2591048293 then 223 else 31) else (if q < 2792834591 then 4993 else (if q < 2792838143 then 337 else 31)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 3069730693 then (if q < 2993452031 then (if q < 2993450423 then (if q < 2993449663 then 41 else 2687) else (if q < 2993450743 then 17 else (if q < 2993451007 then 61 else 19))) else (if q < 3069605821 then (if q < 2993455103 then 53 else 89) else (if q < 3069605887 then 239 else (if q < 3069730687 then 21269 else 19)))) else (if q < 3070132223 then (if q < 3069840127 then (if q < 3069730813 then 47 else 193) else (if q < 3069844031 then 17 else (if q < 3069851347 then 457 else 17))) else (if q < 3070224383 then (if q < 3070221743 then 67 else 17) else (if q < 3070224671 then 19 else (if q < 3070229951 then 71 else 53)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 3221218303 then (if q < 3220819967 then (if q < 3220701151 then (if q < 3220308031 then 43 else 953) else (if q < 3220813823 then 79 else (if q < 3220819933 then 19 else 73))) else (if q < 3221200027 then (if q < 3220827391 then 79 else 971) else (if q < 3221200841 then 29 else (if q < 3221200847 then 691 else 73)))) else (if q < 3451905607 then (if q < 3289702183 then (if q < 3221225471 then 227 else 431) else (if q < 3289998463 then 16067 else (if q < 3451471063 then 2477 else 691))) else (if q < 3549507161 then (if q < 3549227293 then 17 else 31) else (if q < 3549926957 then 31 else (if q < 3700605137 then 173 else 79)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 3882602111 then (if q < 3724083743 then (if q < 3724067167 then (if q < 3720280063 then 17 else 43) else (if q < 3724073083 then 709 else (if q < 3724081967 then 23 else 25703))) else (if q < 3804176671 then (if q < 3724537213 then 53 else 107) else (if q < 3804181543 then 107 else (if q < 3804182527 then 67 else 19)))) else (if q < 3991273471 then (if q < 3991265791 then (if q < 3991207903 then 15187 else 491) else (if q < 3991267327 then 659 else (if q < 3991269367 then 17 else 17))) else (if q < 4093509631 then (if q < 4092891013 then 79 else 79) else (if q < 4093608373 then 149 else (if q < 4093609447 then 31 else 239)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 4489258691 then (if q < 4294418431 then (if q < 4093640167 then (if q < 4093632511 then 19 else 53281) else (if q < 4093640191 then 3833 else (if q < 4093640701 then 101 else 241))) else (if q < 4294443007 then (if q < 4294436863 then 37 else 21407) else (if q < 4294959103 then 33601 else (if q < 4294967293 then 59 else 9241)))) else (if q < 4830854647 then (if q < 4733258521 then (if q < 4732628743 then 46271 else 23197) else (if q < 4830848863 then 197 else (if q < 4830854143 then 3499 else 379))) else (if q < 4830855167 then (if q < 4830854653 then 1319 else 53) else (if q < 4965430783 then 17 else (if q < 4966016863 then 2683 else 17)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 5985678253 then (if q < 5585669183 then (if q < 5177606143 then (if q < 5177208241 then 677 else 541) else (if q < 5183043583 then 31 else (if q < 5184094141 then 23 else 53))) else (if q < 5585823743 then (if q < 5585676287 then 18013 else 41) else (if q < 5706265951 then 821 else (if q < 5706269047 then 17 else 563)))) else (if q < 5986900847 then (if q < 5985850183 then (if q < 5985678847 then 61 else 41) else (if q < 5986898303 then 29 else (if q < 5986898591 then 857 else 29))) else (if q < 5986908623 then (if q < 5986906063 then 37 else 131) else (if q < 5986909183 then 61 else (if q < 5986910207 then 59 else 1373)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 6140448767 then (if q < 6140248063 then (if q < 6139688063 then (if q < 6139688053 then 631 else 7069) else (if q < 6139702703 then 19 else (if q < 6139705631 then 173 else 83))) else (if q < 6140264447 then (if q < 6140264443 then 61967 else 107) else (if q < 6140444671 then 19 else (if q < 6140448763 then 7351 else 41)))) else (if q < 6440353951 then (if q < 6140459903 then (if q < 6140459887 then 353 else 863) else (if q < 6140460223 then 937 else (if q < 6140460863 then 19 else 317))) else (if q < 6441132031 then (if q < 6441091081 then 257 else 29) else (if q < 6441402367 then 19 else (if q < 6441658351 then 29 else 3109)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 6911688703 then (if q < 6442438207 then (if q < 6442400023 then (if q < 6441664511 then 47 else 30431) else (if q < 6442400057 then 193 else (if q < 6442401683 then 13789 else 23))) else (if q < 6442450943 then (if q < 6442438271 then 23 else 59) else (if q < 6903804631 then 101 else (if q < 6903824383 then 6581 else 113)))) else (if q < 7440564223 then (if q < 7099894553 then (if q < 7099853927 then 25097 else 17659) else (if q < 7099899067 then 3719 else (if q < 7099908091 then 173 else 601))) else (if q < 7447764991 then (if q < 7447568383 then 401 else 23) else (if q < 7447871413 then 17 else (if q < 7448163343 then 26731 else 19)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 7765222271 then (if q < 7449062591 then (if q < 7449027007 then (if q < 7448167487 then 17 else 23) else (if q < 7449027071 then 19 else (if q < 7449062567 then 17 else 17))) else (if q < 7608350293 then (if q < 7449074431 then 2309 else 19) else (if q < 7608360541 then 37 else (if q < 7765204217 then 73 else 47)))) else (if q < 8185782013 then (if q < 7982486041 then (if q < 7982415871 then 19 else 757) else (if q < 7982531071 then 163 else (if q < 7982542207 then 37 else 67))) else (if q < 8186265601 then (if q < 8185782271 then 17 else 23) else (if q < 8186281981 then 31643 else (if q < 8187216991 then 1249 else 1523)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 9208805951 then (if q < 8588869633 then (if q < 8187280327 then (if q < 8187279871 then 79 else 71) else (if q < 8187280351 then 31 else (if q < 8187281407 then 14303 else 103))) else (if q < 8589867007 then (if q < 8589866743 then 1447 else 17) else (if q < 8589868927 then 43 else (if q < 8978538251 then 761 else 659)))) else (if q < 9466543831 then (if q < 9465379513 then (if q < 9465375001 then 8219 else 131) else (if q < 9466524961 then 29 else (if q < 9466526071 then 89 else 113))) else (if q < 9661698041 then (if q < 9661697791 then 19 else 23) else (if q < 9661698047 then 139 else (if q < 9661709311 then 80849 else 389)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 10355729401 then (if q < 9932033431 then (if q < 9870310447 then (if q < 9870305567 then 67801 else 509) else (if q < 9879989311 then 71 else (if q < 9930885247 then 373 else 31))) else (if q < 9932083453 then (if q < 9932083423 then 1759 else 59) else (if q < 9932092927 then 53 else (if q < 10353605623 then 19 else 37)))) else (if q < 11973811831 then (if q < 11157883027 then (if q < 10355730431 then 17 else 41) else (if q < 11171350207 then 23 else (if q < 11973214207 then 587 else 4133))) else (if q < 11973813311 then (if q < 11973813307 then 41 else 41) else (if q < 11973819223 then 9227 else (if q < 12278423551 then 31 else 67)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 12883259383 then (if q < 12280922111 then (if q < 12280897247 then (if q < 12280888831 then 139 else 79) else (if q < 12280919743 then 19 else (if q < 12280921727 then 19 else 607))) else (if q < 12880691521 then (if q < 12880658761 then 17 else 5003) else (if q < 12882280447 then 37273 else (if q < 12882804223 then 8039 else 229)))) else (if q < 12884800127 then (if q < 12883309567 then (if q < 12883263487 then 367 else 55163) else (if q < 12883329023 then 163 else (if q < 12884800063 then 1237 else 2837))) else (if q < 12884803391 then (if q < 12884800507 then 97 else 41) else (if q < 12884803583 then 47 else (if q < 12884862943 then 19 else 37)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 14898050147 then (if q < 13807543423 then (if q < 12884877311 then (if q < 12884865023 then 31 else 84067) else (if q < 12884901881 then 23 else (if q < 13805943511 then 109 else 149))) else (if q < 14198069273 then (if q < 14196927103 then 29 else 17) else (if q < 14199707831 then 719 else (if q < 14896327871 then 89 else 49697)))) else (if q < 15963128641 then (if q < 14898134623 then (if q < 14898125183 then 17 else 163) else (if q < 14898138503 then 227 else (if q < 14898167807 then 31 else 7237))) else (if q < 15965069311 then (if q < 15965063167 then 41 else 61) else (if q < 15965089663 then 8537 else (if q < 15965093887 then 19 else 34123)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 17176722943 then (if q < 16374437887 then (if q < 16372470271 then (if q < 16371564511 then 223 else 73) else (if q < 16372563967 then 42017 else (if q < 16374437641 then 19 else 4133))) else (if q < 16374530047 then (if q < 16374529783 then 10267 else 19) else (if q < 16374531583 then 23 else (if q < 16374562807 then 47 else 10289)))) else (if q < 17179820023 then (if q < 17179733503 then (if q < 17177673727 then 23 else 73) else (if q < 17179737823 then 17 else (if q < 17179738111 then 59 else 61))) else (if q < 18930759031 then (if q < 18417611903 then 29 else 31) else (if q < 19323396083 then 103 else (if q < 19323418591 then 83 else 29)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 22342676143 then (if q < 20711446813 then (if q < 19323420671 then (if q < 19323420607 then 373 else 37) else (if q < 19864166911 then 317 else (if q < 20708832967 then 19 else 41))) else (if q < 20711460863 then (if q < 20711458303 then 271 else 43) else (if q < 20711473141 then 127 else (if q < 20711473147 then 29 else 31)))) else (if q < 23947626623 then (if q < 23942874271 then (if q < 23942768671 then 281 else 26111) else (if q < 23944059133 then 1459 else (if q < 23947603711 then 1487 else 89))) else (if q < 24556797961 then (if q < 23947640831 then 17 else 19) else (if q < 24556846591 then 47 else (if q < 24558752221 then 9403 else 47)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 25766526943 then (if q < 24561774583 then (if q < 24561656827 then (if q < 24561057727 then 223 else 37) else (if q < 24561656831 then 12161 else (if q < 24561773903 then 17 else 113))) else (if q < 25761415807 then (if q < 25759843261 then 11971 else 137) else (if q < 25764511753 then 29 else (if q < 25766518783 then 569 else 89)))) else (if q < 25769601023 then (if q < 25766633407 then (if q < 25766621183 then 19 else 17) else (if q < 25766633471 then 23 else (if q < 25769601007 then 181 else 139))) else (if q < 25769607103 then (if q < 25769606783 then 4241 else 37) else (if q < 25769607167 then 311 else (if q < 25769725951 then 3259 else 449)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 29791059967 then (if q < 28399575101 then (if q < 26352687103 then (if q < 25769754623 then 10667 else 17) else (if q < 27615243217 then 139 else (if q < 28399415657 then 146647 else 97))) else (if q < 29756807263 then (if q < 29754307447 then 19 else 67) else (if q < 29757298693 then 127 else (if q < 29786424103 then 41 else 49207)))) else (if q < 31930124287 then (if q < 30433442167 then (if q < 29792655743 then 281 else 131) else (if q < 31060889087 then 43 else (if q < 31926240901 then 7589 else 419))) else (if q < 31930138111 then (if q < 31930125823 then 821 else 2063) else (if q < 31930155007 then 15149 else (if q < 31930168573 then 23 else 37)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 34355412991 then (if q < 32749059583 then (if q < 32745062407 then (if q < 32745003007 then 31 else 163) else (if q < 32745127927 then 29 else (if q < 32748875647 then 251 else 103))) else (if q < 32749121533 then (if q < 32749121407 then 67931 else 2953) else (if q < 32749125631 then 2389 else (if q < 34355281951 then 353 else 53)))) else (if q < 36835223807 then (if q < 34359738367 then (if q < 34359670783 then 131 else 33773) else (if q < 35914153007 then 31 else (if q < 35916253831 then 2333 else 19))) else (if q < 37866099847 then (if q < 37866068101 then 17 else 23) else (if q < 38646791167 then 53171 else (if q < 38646792167 then 53 else 19)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 41414549503 then (if q < 39723559423 then (if q < 39481222271 then (if q < 38646841327 then 18911 else 23) else (if q < 39481241791 then 89 else (if q < 39723446143 then 4391 else 10837))) else (if q < 39728144383 then (if q < 39728133727 then 41 else 47) else (if q < 39728369341 then 107 else (if q < 41414426623 then 229 else 5563)))) else (if q < 44685400831 then (if q < 41422921711 then (if q < 41420849023 then 59 else 1061) else (if q < 41422942207 then 31 else (if q < 41456772703 then 19 else 1423))) else (if q < 47895247327 then (if q < 45650119573 then 149 else 1123) else (if q < 47895253247 then 59 else (if q < 47895281663 then 9013 else 8167)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 51519686527 then (if q < 49123547807 then (if q < 49113694207 then (if q < 49113693151 then 17 else 181) else (if q < 49117593611 then 23 else (if q < 49123313663 then 457 else 79))) else (if q < 49123590143 then (if q < 49123589351 then 19267 else 17) else (if q < 49123625983 then 47 else (if q < 49123688447 then 167 else 73)))) else (if q < 51533242363 then (if q < 51529056223 then (if q < 51522782473 then 151 else 131) else (if q < 51533119487 then 223 else (if q < 51533238271 then 151 else 23))) else (if q < 51533266937 then (if q < 51533242367 then 149 else 31) else (if q < 51533266943 then 5051 else (if q < 51539200511 then 93893 else 41)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 59501180383 then (if q < 52641555583 then (if q < 51539492863 then (if q < 51539213567 then 73061 else 119653) else (if q < 51539509247 then 1487 else (if q < 51539607527 then 211 else 1667))) else (if q < 55223537023 then (if q < 55220480401 then 37061 else 17) else (if q < 55230158881 then 40699 else (if q < 56733422593 then 347 else 29)))) else (if q < 59592671167 then (if q < 59592216427 then (if q < 59576257633 then 43 else 19) else (if q < 59592500543 then 27583 else (if q < 59592671101 then 19 else 151))) else (if q < 63859326463 then (if q < 62121778171 then 139 else 23) else (if q < 65496154111 then 31 else (if q < 65497750453 then 1571 else 83063)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 75732200287 then (if q < 68710694911 then (if q < 65498126263 then (if q < 65497751551 then 101 else 74381) else (if q < 65498242687 then 827 else (if q < 68710563871 then 2143 else 373))) else (if q < 68719476703 then (if q < 68719345663 then 17 else 20897) else (if q < 75723036127 then 17 else (if q < 75731775103 then 317 else 149)))) else (if q < 78962444543 then (if q < 75732353023 then (if q < 75732201463 then 17 else 13567) else (if q < 77293674463 then 19 else (if q < 78946242943 then 242161 else 9209))) else (if q < 79447081981 then (if q < 79446892543 then 17 else 19) else (if q < 79456267381 then 67 else (if q < 79456287583 then 29 else 307)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 95790563327 then (if q < 89370820543 then (if q < 82845892567 then (if q < 82845729653 then 127 else 47) else (if q < 82845892603 then 23 else (if q < 82845892607 then 19 else 41))) else (if q < 91282208161 then (if q < 89370820607 then 19 else 31) else (if q < 95771074687 then 41 else (if q < 95790414847 then 23 else 37)))) else (if q < 98246627327 then (if q < 98227263487 then (if q < 98227191847 then 491 else 41) else (if q < 98227387903 then 19 else (if q < 98235187223 then 29 else 13477))) else (if q < 98247180287 then (if q < 98247178751 then 761 else 71) else (if q < 98247363583 then 29 else (if q < 98247373823 then 31 else 3863)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 105283259383 then (if q < 103078903783 then (if q < 103066533631 then (if q < 103066517503 then 5209 else 103) else (if q < 103066533887 then 3527 else (if q < 103066632191 then 233 else 19))) else (if q < 103079011327 then (if q < 103078920143 then 1567 else 61) else (if q < 103079215103 then 109 else (if q < 105283109521 then 53 else 73)))) else (if q < 113597662631 then (if q < 110461190143 then (if q < 110460972871 then 557 else 193) else (if q < 110594883583 then 23 else (if q < 113597662603 then 97 else 137))) else (if q < 119017229791 then (if q < 113598300407 then 19 else 67) else (if q < 119160942583 then 733 else (if q < 119170613503 then 19 else 70901)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 130979512441 then (if q < 121733768671 then (if q < 119185001083 then (if q < 119184432823 then 167 else 25147) else (if q < 119185001087 then 17123 else (if q < 119185342447 then 23 else 1231))) else (if q < 127720551421 then (if q < 124243556351 then 617 else 59) else (if q < 127720620031 then 17 else (if q < 127720674271 then 31 else 271)))) else (if q < 137413787647 then (if q < 130995502591 then (if q < 130980511741 then 307 else 277) else (if q < 130996237303 then 43 else (if q < 130996477951 then 15641 else 48121))) else (if q < 137421651967 then (if q < 137421127807 then 19 else 619) else (if q < 137421914143 then 28627 else (if q < 137437642753 then 7817 else 89)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 158913335263 then (if q < 154568298263 then (if q < 143656612031 then (if q < 137438953471 then 31 else 223) else (if q < 147340895231 then 17 else (if q < 151464400501 then 59 else 911))) else (if q < 154587168767 then (if q < 154587167743 then 17 else 677) else (if q < 154587364831 then 809 else (if q < 158913335221 then 15583 else 367)))) else (if q < 165671322133 then (if q < 158913789877 then (if q < 158913477367 then 109 else 113) else (if q < 165657689983 then 198571 else (if q < 165657690103 then 17 else 43))) else (if q < 165691686911 then (if q < 165691686847 then 290441 else 29) else (if q < 165691768831 then 133187 else (if q < 165691785211 then 401 else 1109)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 206156801023 then (if q < 196494357503 then (if q < 196454776831 then (if q < 196454772607 then 79 else 1873) else (if q < 196470374447 then 17 else (if q < 196494221311 then 1483 else 47))) else (if q < 206132871211 then (if q < 196494715903 then 43 else 257) else (if q < 206132953087 then 257707 else (if q < 206133264383 then 2237 else 13103)))) else (if q < 206158036991 then (if q < 206156854271 then (if q < 206156808191 then 8329 else 1151) else (if q < 206158022647 then 103 else (if q < 206158024703 then 23 else 53))) else (if q < 206158430207 then (if q < 206158168063 then 113 else 29) else (if q < 210566518783 then 23 else (if q < 220920635527 then 19 else 1031)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 248487112703 then (if q < 238341359023 then (if q < 227196600863 then (if q < 227196600811 then 127 else 457) else (if q < 238321885033 then 23 else (if q < 238321885183 then 19 else 265819))) else (if q < 238368865711 then (if q < 238368802367 then 1103 else 467) else (if q < 238370684407 then 17 else (if q < 238370684413 then 3617 else 52069)))) else (if q < 261992505343 then (if q < 255441502207 then (if q < 255441108991 then 31 else 41) else (if q < 261961023487 then 124471 else (if q < 261992480767 then 1201 else 54493))) else (if q < 261993004927 then (if q < 261992970487 then 4451 else 47) else (if q < 274841993473 then 17 else (if q < 274842190087 then 4507 else 347)))))

private def factor63 (q : ℕ) : ℕ :=
  (if q < 315849778151 then (if q < 302928801151 then (if q < 274877120383 then (if q < 274875736063 then 23 else 79) else (if q < 287313224063 then 1511 else (if q < 302891277823 then 7591 else 887))) else (if q < 309174337343 then (if q < 309136547417 then 151 else 89) else (if q < 309174337531 then 743 else (if q < 315849778147 then 59 else 331)))) else (if q < 331315380223 then (if q < 317826670591 then (if q < 317788479487 then 31 else 15131) else (if q < 317826973693 then 245899 else (if q < 317827579903 then 29 else 1439))) else (if q < 331383373823 then (if q < 331342644271 then 47 else 1097) else (if q < 331383570367 then 317 else (if q < 331383570431 then 61 else 19)))))

private def factor64 (q : ℕ) : ℕ :=
  (if q < 412265938943 then (if q < 412229829247 then (if q < 392988391423 then (if q < 392909053951 then 17 else 193) else (if q < 392989007743 then 23 else (if q < 412229304961 then 157 else 109))) else (if q < 412232974333 then (if q < 412232188063 then 1487 else 17) else (if q < 412264300543 then 751 else (if q < 412265742431 then 179 else 23)))) else (if q < 412315940863 then (if q < 412266135551 then (if q < 412266004543 then 23 else 43) else (if q < 412313190403 then 211 else (if q < 412313616383 then 47293 else 97))) else (if q < 412316860223 then (if q < 412316049407 then 557 else 37) else (if q < 421132438087 then 1627 else (if q < 454393201631 then 4409 else 4027)))))

private def factor65 (q : ℕ) : ℕ :=
  (if q < 523983962113 then (if q < 510882480127 then (if q < 510882013183 then (if q < 486935074687 then 19 else 157) else (if q < 510882205663 then 401 else (if q < 510882479101 then 401 else 31))) else (if q < 510882701311 then (if q < 510882697183 then 168043 else 883) else (if q < 523920998527 then 61 else (if q < 523921547263 then 23 else 19)))) else (if q < 549655150591 then (if q < 523985911807 then (if q < 523984953343 then 16561 else 29) else (if q < 523985942527 then 223 else (if q < 523986010111 then 22643 else 47))) else (if q < 549751611391 then (if q < 549684511231 then 18719 else 19) else (if q < 549754732543 then 18583 else (if q < 605854200703 then 17 else 9463)))))

private def factor66 (q : ℕ) : ℕ :=
  (if q < 785978015743 then (if q < 635653340887 then (if q < 618348674687 then (if q < 618347594107 then 4793 else 101) else (if q < 631699556303 then 28409 else (if q < 635650139647 then 103 else 16451))) else (if q < 662766747647 then (if q < 635653947391 then 25469 else 257) else (if q < 785722182841 then 209717 else (if q < 785819107327 then 261823 else 184553)))) else (if q < 824633720447 then (if q < 824458609927 then (if q < 824364257407 then 383 else 757) else (if q < 824465948671 then 1777 else (if q < 824532271097 then 29 else 61))) else (if q < 952407949183 then (if q < 883688996863 then 179 else 31) else (if q < 953475462847 then 1699 else (if q < 953482737631 then 1063 else 94781)))))

private def factor67 (q : ℕ) : ℕ :=
  (if q < 1099369006081 then (if q < 1047746582527 then (if q < 1021640233087 then (if q < 1021639692481 then 7547 else 3137) else (if q < 1021764411391 then 23 else (if q < 1021764419581 then 173 else 107))) else (if q < 1047969923071 then (if q < 1047844093951 then 59 else 59) else (if q < 1047971881981 then 29 else (if q < 1047972019711 then 53 else 23)))) else (if q < 1271306682367 then (if q < 1099375247623 then (if q < 1099373215741 then 1171 else 23) else (if q < 1211717488543 then 61 else (if q < 1271150280703 then 2707 else 41))) else (if q < 1325370577087 then (if q < 1271310319021 then 971 else 31) else (if q < 1325534281663 then 167 else (if q < 1460803826431 then 227 else 29)))))

private def factor68 (q : ℕ) : ℕ :=
  (if q < 1649267441663 then (if q < 1648919316973 then (if q < 1571957817343 then (if q < 1532646637567 then 157 else 23) else (if q < 1648722224647 then 127 else (if q < 1648917219847 then 127 else 41))) else (if q < 1648929800173 then (if q < 1648919316991 then 938279 else 23) else (if q < 1648929800191 then 131 else (if q < 1649064542207 then 137 else 8713)))) else (if q < 1906729816063 then (if q < 1767374622721 then (if q < 1684532150143 then 577 else 17) else (if q < 1817562602111 then 95723 else (if q < 1906575080287 then 17 else 17))) else (if q < 1906960017343 then (if q < 1906950925183 then 5521 else 2333) else (if q < 2043529920511 then 123803 else (if q < 2043530805247 then 17 else 283)))))

private def factor69 (q : ℕ) : ℕ :=
  (if q < 2199023255551 then (if q < 2095944040447 then (if q < 2095923855391 then (if q < 2095688187871 then 37 else 19) else (if q < 2095943763967 then 2539 else (if q < 2095943770111 then 137 else 1427))) else (if q < 2198746431487 then (if q < 2198738044927 then 1187 else 3833) else (if q < 2199005886463 then 61 else (if q < 2199006478303 then 17 else 26627)))) else (if q < 2542613363551 then (if q < 2473391555203 then (if q < 2423430408703 then 13367 else 53) else (if q < 2473394698751 then 99233 else (if q < 2542600558591 then 1249 else 1021))) else (if q < 3064919093827 then (if q < 2651066990591 then 31 else 127) else (if q < 3143266141447 then 267913 else (if q < 3143272429663 then 39359 else 23)))))

private def factor70 (q : ℕ) : ℕ :=
  (if q < 3298534883327 then (if q < 3298129084391 then (if q < 3297838633951 then (if q < 3297457029631 then 31 else 31) else (if q < 3297859600351 then 7603 else (if q < 3298127249407 then 83 else 1063))) else (if q < 3298530689023 then (if q < 3298509709303 then 57557 else 53) else (if q < 3298534883263 then 113 else (if q < 3298534883323 then 31 else 74887)))) else (if q < 3813150160543 then (if q < 3534321127681 then (if q < 3369064300543 then 144899 else 1175857) else (if q < 3534745874437 then 421 else (if q < 3635125204223 then 67 else 59))) else (if q < 3813930950527 then (if q < 3813461744383 then 409 else 122693) else (if q < 4086560932351 then 29 else (if q < 4191887532031 then 29 else 1153)))))

private def factor71 (q : ℕ) : ℕ :=
  (if q < 6129334694407 then (if q < 4398012891133 then (if q < 4397509640191 then (if q < 4397492862967 then 151 else 41) else (if q < 4398011777023 then 503 else (if q < 4398012882943 then 17 else 2297))) else (if q < 4946789397503 then (if q < 4398012956671 then 4421 else 311) else (if q < 5085241278463 then 181 else (if q < 5301055259263 then 73 else 6733)))) else (if q < 6596258168777 then (if q < 6595719200767 then (if q < 6595668879391 then 17 else 337) else (if q < 6595727589343 then 89 else (if q < 6596258152447 then 129229 else 757487))) else (if q < 6597049843711 then (if q < 6596258168783 then 5843 else 17) else (if q < 7626300321151 then 19 else (if q < 7627861901311 then 19 else 373)))))

private def factor72 (q : ℕ) : ℕ :=
  (if q < 10170404962153 then (if q < 8794952179711 then (if q < 8383695421567 then (if q < 8174115290623 then 71 else 47) else (if q < 8383775055871 then 1394633 else (if q < 8383776161791 then 31 else 2157709))) else (if q < 8796075720703 then (if q < 8794985725951 then 13553 else 23) else (if q < 8796093022207 then 47 else (if q < 9893578795007 then 431 else 29)))) else (if q < 13191337758847 then (if q < 10604267962367 then (if q < 10170453454207 then 2087 else 1742249) else (if q < 12261173100541 then 281 else (if q < 12573064565791 then 127 else 173219))) else (if q < 14139023949823 then (if q < 13194139527167 then 37 else 29) else (if q < 16765503291661 then 43 else (if q < 16767518769151 then 1777 else 43)))))

private def factor73 (q : ℕ) : ℕ :=
  (if q < 20340906917887 then (if q < 17590021783423 then (if q < 17589988235263 then (if q < 17589837251071 then 1571 else 281) else (if q < 17590003961983 then 151 else (if q < 17590021781503 then 43 else 6947))) else (if q < 17592001495423 then (if q < 17590038560767 then 23 else 587) else (if q < 17592186036223 then 97 else (if q < 20340809924311 then 17 else 4432591)))) else (if q < 26382876802783 then (if q < 24522327864343 then (if q < 24519352750621 then 73 else 2731) else (if q < 26379555594367 then 1960901 else (if q < 26382709071583 then 521 else 41))) else (if q < 26385032609791 then (if q < 26384986542127 then 23 else 43) else (if q < 26388203556863 then 4996553 else (if q < 29081001633791 then 127 else 127)))))

private def factor74 (q : ℕ) : ℕ :=
  (if q < 56548976234623 then (if q < 40681813704703 then (if q < 35180043567103 then (if q < 33535100321791 then 43 else 41351) else (if q < 35184103653343 then 149 else (if q < 38774964729343 then 17 else 3079))) else (if q < 50292258263167 then (if q < 40681930208767 then 109 else 599) else (if q < 52765351035391 then 43 else (if q < 52765753606141 then 41 else 19)))) else (if q < 70368542851063 then (if q < 61015387910143 then (if q < 56549138042911 then 653 else 59) else (if q < 67070209261567 then 19 else (if q < 70368207306751 then 17 else 37))) else (if q < 84834035826751 then (if q < 81363239697247 then 19 else 211) else (if q < 105518222377471 then 79 else (if q < 105539946168511 then 263 else 19)))))

private def factor75 (q : ℕ) : ℕ :=
  (if q < 422123345145343 then (if q < 169633552552063 then (if q < 140736412516351 then (if q < 140719771615231 then 19 else 41) else (if q < 140737488355327 then 31 else (if q < 162726479394463 then 2351 else 19))) else (if q < 226196552171647 then (if q < 211063014424567 then 1501961 else 107449) else (if q < 226222657242103 then 4127 else (if q < 281474976579583 then 3691 else 19)))) else (if q < 650828941852657 then (if q < 536561674092511 then (if q < 422159986000351 then 4019 else 8803) else (if q < 562880697073663 then 677 else (if q < 562949953421311 then 308813 else 127))) else (if q < 844321043513341 then (if q < 844252057698271 then 31 else 277919) else (if q < 976366323359743 then 336653 else (if q < 1073123348185087 then 359 else 606041)))))

private def factor76 (q : ℕ) : ℕ :=
  (if q < 2603623670311423 then (if q < 1125896685617023 then (if q < 1125758172921853 then 137 else 79) else (if q < 1688639944001407 then 2339 else (if q < 2251516345843711 then 175129 else 175811))) else (if q < 6754016461520863 then (if q < 3377284174053367 then 43 else 37) else (if q < 6754568348106751 then 251 else (if q < 9007199254740991 then 110269 else 6361))))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 3719291977 then (if q < 100663103 then (if q < 7583231 then (if q < 866687 then (if q < 108307 then (if q < 30487 then factor0 q else factor1 q) else (if q < 393167 then factor2 q else factor3 q)) else (if q < 2311093 then (if q < 1499087 then factor4 q else factor5 q) else (if q < 3715021 then factor6 q else (if q < 5996531 then factor7 q else factor8 q)))) else (if q < 35072447 then (if q < 16777087 then (if q < 11990647 then factor9 q else factor10 q) else (if q < 22290131 then factor11 q else (if q < 26968063 then factor12 q else factor13 q))) else (if q < 58130431 then (if q < 46773283 then factor14 q else factor15 q) else (if q < 75482111 then factor16 q else (if q < 93540661 then factor17 q else factor18 q))))) else (if q < 698227967 then (if q < 249454591 then (if q < 161808287 then (if q < 127926247 then factor19 q else factor20 q) else (if q < 201301823 then factor21 q else factor22 q)) else (if q < 402522121 then (if q < 324005887 then factor23 q else factor24 q) else (if q < 475521961 then factor25 q else (if q < 591657823 then factor26 q else factor27 q)))) else (if q < 1610600423 then (if q < 931132823 then (if q < 805206847 then factor28 q else factor29 q) else (if q < 1073610751 then factor30 q else (if q < 1426564543 then factor31 q else factor32 q))) else (if q < 2302201487 then (if q < 1862266831 then factor33 q else factor34 q) else (if q < 2853134527 then factor35 q else (if q < 3070230143 then factor36 q else factor37 q)))))) else (if q < 82828221313 then (if q < 12884865017 then (if q < 6441658367 then (if q < 4966046167 then (if q < 4093628983 then factor38 q else factor39 q) else (if q < 6139211647 then factor40 q else factor41 q)) else (if q < 8187257983 then (if q < 7448167483 then factor42 q else factor43 q) else (if q < 9661710301 then factor44 q else (if q < 12278530111 then factor45 q else factor46 q)))) else (if q < 31930179583 then (if q < 19323420541 then (if q < 16371040351 then factor47 q else factor48 q) else (if q < 24558822527 then factor49 q else (if q < 25769754613 then factor50 q else factor51 q))) else (if q < 49112121661 then (if q < 38646841087 then factor52 q else factor53 q) else (if q < 51539202047 then factor54 q else (if q < 65497751287 then factor55 q else factor56 q))))) else (if q < 993948450751 then (if q < 227195325263 then (if q < 119184401183 then (if q < 103066435607 then factor57 q else factor58 q) else (if q < 137437904893 then factor59 q else (if q < 191581012927 then factor60 q else factor61 q))) else (if q < 392906556001 then (if q < 274844352511 then factor62 q else factor63 q) else (if q < 476737731583 then factor64 q else (if q < 605857089631 then factor65 q else factor66 q)))) else (if q < 7790961195007 then (if q < 2095680192511 then (if q < 1532333673601 then factor67 q else factor68 q) else (if q < 3143907131263 then factor69 q else (if q < 4397476024327 then factor70 q else factor71 q))) else (if q < 33535100223487 then (if q < 16767550128127 then factor72 q else factor73 q) else (if q < 134140418523127 then factor74 q else (if q < 1125758172397633 then factor75 q else factor76 q)))))))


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
    (done : smartWalk witness pick (fun t => front.contains t) 26 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 26 s done C ha Q fit

private def state0 : State := ⟨3145721,[37,61,4937,131071,262111,3145721],0,49208226867611755425632393827671183778404175648684769280,24615377939949928261462872170125601574218923719605713655⟩
private def state1 : State := ⟨524287,[37,61,4937,131071,262111,524287],1,15642903876315756899571034512163243852573169418240,7825035322569906314470632382886340388807184019055⟩
private def pick1 (s : State) : Option Offer :=
  if s.den=32820318727430603527501053755201073788902696522785833905 then some ⟨5055487,108755937,108755937,8664863083431711709348661550782,[(37,20460380973601014818427187151900),(61,85119641923893259356547862563745),(4937,9683841151963654045345842780442),(262111,17034264711101344030627543572184),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=39559364347792967964024193893460916313189664314940304785 then some ⟨5055487,51234731,51234731,13283269386968713213830462286677,[(37,17543753745367315198626134187014),(61,85119641923893259356547862563745),(131071,13283269386968713213830462286677),(262111,17543753745367315198626134187014),(524287,40564901414425672137713545389419),(5055487,13283269386968713213830462286677)]⟩ else 
  if s.den=165922694662381959535435719745720210925838326535888987090886735 then some ⟨7995391,77548087,77548087,8776035105055227563856594100942,[(37,17543753745367315198626134187014),(61,21279906488690295119593243647405),(262111,17543753745367315198626134187014),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(5055487,8776035105055227563856594100942)]⟩ else none
private def state2 : State := ⟨262111,[37,61,4937,131071,262111],1,29836471321708215521947926544500816064020480,14925098891580196179708122427003416809509265⟩
private def state3 : State := ⟨2096893,[37,131071,315967,499711,2096893],1,39513618931195553311521452428028026362975604940852348772679680,19765843733634026820224805302845585237596801816568059781850605⟩
private def state4 : State := ⟨786431,[37,61,8191,131071,315967,524287,786431],0,14829781432028925696599805116615611867512563551457771520,7418283226296269788683424888696947402957307745221678385⟩
private def state5 : State := ⟨536866807,[37,61,524287,2096893,10110943,536866807],1,15101906580578995057057160463627311113637983722427582977943418081104599535802677985280,7554405976973526099129183609036031437972032820399071680757283743051060625171933761035⟩
private def pick5 (s : State) : Option Offer :=
  if s.den=7554405976973526099129183609036031437972032820399071680757283743051060625171933761035 then some ⟨2046820351,8205166497,2147483646,116997753879479312464185968273,[(37,113698850019958761880799672302),(61,82943439854719248718585657101),(524287,105637751572628700745406681269),(2096893,94303442161569860437364944105),(10110943,113698850019958761880799672302),(536866807,82943439854719248718585657101)]⟩ else 
  if s.den=15462511893385450607927256388990576639516950945632747857681783456758365719736696896110408823285 then some ⟨2046820351,9233333579,2147483646,121615788839270360314739340674,[(37,113698850019958761880799672302),(524287,105637751572628700745406681269),(2096893,89685407201778812586811571705),(10110943,113698850019958761880799672302),(536866807,73707369935137153017478912300),(2046820351,73707369935137153017478912300)]⟩ else none
private def state6 : State := ⟨67108351,[37,61,524287,2096893,10110943,67108351],1,28129708068260750172987338907394906622049884153813403524740568578984677212160,14071285239606042731431491925027936096582020241007508740910636598643470661005⟩
private def pick6 (s : State) : Option Offer :=
  if s.den=14071285239606042731431491925027936096582020241007508740910636598643470661005 then some ⟨1023408223,5759871991,2147483646,121816506373178471630330869288,[(37,121816506373178471630330869288),(61,332498518417543057419157091566),(524287,121816506373178471630330869288),(2096893,118156225503845043164388827277),(10110943,525857181803535234774389123198),(67108351,118156225503845043164388827277)]⟩ else none
private def state7 : State := ⟨2096893,[37,61,131071,315967,524287,2096893],1,41456911665516646097333982875308093233285880593681152810680320,20737936354364388655633361078329281019357017223961486456866285⟩
private def state8 : State := ⟨3145721,[37,61,131071,315967,1048447,3145721],0,62192900107622204553304864851766434384379242285454516719452160,31110677505522455865028703059566255511126593287677221078319145⟩
private def state9 : State := ⟨10110943,[37,524287,1048447,4194271,7995391,10110943],1,6703606705063162940255372517681925542215196242762106001617229581343449415680,3353336407009803933635044848421300439963118583846888822023393383631192517135⟩
private def state10 : State := ⟨4194271,[37,61,315967,524287,1048447,4194271],1,82923392315085948197647186277601169549705629836043327016796160,41480669281148956466091494894286561989734133305305596309838895⟩
private def state11 : State := ⟨4194271,[37,61,8191,315967,1048573,4194271],1,82933357852176677379707625656064362523857197590819282962350080,41485654334594123239914804540226395006387055676008615637601805⟩
private def state12 : State := ⟨524287,[37,61,8191,131071,315967,524287],1,18857042226192379883575191646087152948395491983360,9432846907479829493856962516351653740706187504335⟩
private def pick12 (s : State) : Option Offer :=
  if s.den=9891028580316847251862076756658402617853509149983063955 then some ⟨6291437,120589985,120589985,7797193871150788735469861583627,[(37,7797193871150788735469861583627),(61,85119641923893259356547862563745),(8191,7797193871150788735469861583627),(131071,10141282475904666512092000695347),(315967,67309725823951608754827118468639),(1048573,5643625661300786519931561604088)]⟩ else none
private def state13 : State := ⟨315967,[37,61,8191,131071,315967],1,35966953709015617148542769710707002541342720,17991761969073865065998131779639117011686705⟩
private def state14 : State := ⟨1048447,[37,4937,131071,374783,524287,1048447],0,23450840345524498535395322394426356736171130908982640640,11730794419396363183384777500969650674832055027224683505⟩
private def state15 : State := ⟨524287,[37,61,8191,131071,473951,524287],0,28285563339288569825362787469130729422593237975040,14149285288169247638022329045714845670786627318255⟩
private def state16 : State := ⟨786431,[37,4937,8191,131071,499711,524287,786431],0,23453703346421278476615612386172715710256855622803783680,11732230673759396621712972983114186872930398461461070705⟩
private def pick16 (s : State) : Option Offer :=
  if s.den=865570813731467360482976076921794112411347517387390034133003620917630895055 then some ⟨16777183,188396729,188396729,3612402070111721137826916383796,[(37,7663464696611501935147188519388),(4937,6889941219380349251939572341383),(499711,10639974203868356764326386018562),(786431,3612402070111721137826916383796),(1048447,4385925547342873821034532561801),(4194271,20282570392060316055143472046468),(16777183,3612402070111721137826916383796)]⟩ else 
  if s.den=559785821606861140700083406803218729394746534667322556248378681845456984871942083621985255 then some ⟨134238148,4832573395,2147483646,140828638949595700227693947909,[(37,248345005214443327674457507033),(524287,140828638949595700227693947909),(786431,182724643386346418097419512335),(1048447,140828638949595700227693947909),(5055487,206449000777692609804731942607),(33554167,633830307042730286126058675436),(63963007,332499188997475576450043014592)]⟩ else 
  if s.den=559853095406607302884464887707124416148491586218205035421944246641686577383622564087413045 then some ⟨310377607,28556101273,2147483646,23832550786103136500343409987,[(37,324444003143503660909456256284),(8191,23832550786103136500343409987),(786431,147522735691718315354772551754),(1048573,316913557049165736464488099147),(5055487,130350002848632276569733193356),(33554167,633830307042730286126058675436),(63963007,332499188997475576450043014592)]⟩ else none
private def state17 : State := ⟨2096893,[37,4937,131071,499711,1048573,2096893],1,68750000956258898642753255092996506621354702438979613887382547333120,34390729709282613463118436320056443739568623146739523335004569235065⟩
private def pick17 (s : State) : Option Offer :=
  if s.den=4839988616594469862546348314241872899678378666288177981301062189320729630410916705 then some ⟨46763263,1163497701,1163497701,2016377205953365925821995364091,[(37,1637434211181485910380058979796),(4937,701140622501106117388310737362),(499711,10639974203868356764326386018562),(1048573,1052418446246240169033458596733),(2096893,584930020280183541958497788956),(33554167,1364051125559744353213142919102)]⟩ else none
private def state18 : State := ⟨524287,[37,4937,8191,131071,499711,524287],1,29822926008124387711354080691239313392965768970240,14918321726584273282351500618762722823655728807055⟩
private def state19 : State := ⟨131071,[37,61,4937,8191,131071],1,113831000952677540600765804482438103040,56941902062790940401998094040324201615⟩
private def pick19 (s : State) : Option Offer :=
  if s.den=31300230851976645641303841158669551913592812446735 then some ⟨1048573,9569823,9569823,124415641098532948707159141814784,[(37,71115707557169754020189215084076),(61,101362156704464512978519954217749),(4937,150861567002628030542479677841274),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=24615471849150845408336221106253654380958709085298252785 then some ⟨1048573,28912613,28912613,23538679601247971842833756148694,[(37,23538679601247971842833756148694),(61,85119641923893259356547862563745),(4937,134619052222056776920507586187270),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786431,23538679601247971842833756148694),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=32820576965149707250038892635269608058691756125710259155 then some ⟨1806941,25639641,25639641,73459421950586175694425875923165,[(37,32138212613057401878131954751491),(61,90714396543842375243984814414706),(4937,134619052222056776920507586187270),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,54086597546400927143401698345461)]⟩ else none
private def state20 : State := ⟨315967,[37,61,262111,315967],1,71925126423473369156180133471777602005893120,35979268651920866143646087379305785406765905⟩
private def state21 : State := ⟨8191,[37,61,4937,8191],1,868461616155071568304182468280320,434435550677044810842963691742065⟩
private def state22 : State := ⟨1048447,[37,61,6143,19751,524287,1048447],0,11732177907236817674678275884122432889429877063680,5868774260144949128326883685016697785664877028865⟩
private def state23 : State := ⟨524287,[37,61,6143,8191,19751,524287],0,11190042717652012951217681643841595281244160,5597587918268590714005461110591854224071295⟩
private def state24 : State := ⟨3145327,[37,61,823,24571,131071,3145327],0,2151866336505770644849070476675730300782086970020986880,1076425435727136881965158660196537569837275902409929835⟩
private def state25 : State := ⟨1685503,[37,61,131071,262111,786271,1685503],1,1208900855297769095605047192635875484908430002738871025008640,604726812898828015843499102717469656909765367233648243376205⟩
private def state26 : State := ⟨3897727,[61,131071,262111,786271,3897727],1,2795583227876091033586671632970462058850744381333639245332480,1398431225728883440557290154415420710267456679419441001712845⟩
private def state27 : State := ⟨786271,[37,61,823,131071,262111,786271],1,717234047084889205605591676220213944854731880042332160,358781214212509865508100016859934189918241241477261235⟩
private def pick27 (s : State) : Option Offer :=
  if s.den=1504825642116317966114524165815133034682571610132073957384685 then some ⟨10113023,100562957,100562957,9016250571618002537170699886267,[(37,17543753745367315198626134187014),(61,21279906488690295119593243647405),(823,6767548947888206259952650505927),(262111,17543753745367315198626134187014),(786271,9016250571618002537170699886267),(4194271,20282570392060316055143472046468)]⟩ else none
private def state28 : State := ⟨786431,[37,61,823,24571,131071,262111,786431],0,717379998419203008300965407789181470381746395503656960,358854223383996543229243612392133125743658837444346835⟩
private def state29 : State := ⟨31981567,[24571,262111,1948861,4194271,31981567],1,232368393826572925014855540903049869311083590004735178802104628798208081920,116237328711081285478701711409526355123471440000281650777624599676536172295⟩
private def state30 : State := ⟨4194271,[61,24571,262111,1948861,4194271],1,7265697348753285799334652413010202292491837486039933339169131069440,3634510113625179325287648082081980383371191286539576086988626907385⟩
private def pick30 (s : State) : Option Offer :=
  if s.den=3634510113625179325287648082081980383371191286539576086988626907385 then some ⟨47962591,353784339,353784339,4448795368777925882862709643346,[(61,1923671171441754879168772970653),(24571,2254059686545719842568887662878),(262111,3215633005700682399629484834281),(1948861,10912860698947974047769076886476),(4194271,1923671171441754879168772970653)]⟩ else none
private def state31 : State := ⟨1948861,[61,24571,131071,262111,1948861],1,1732290454399067537664379518784237715744672135245385454059520,866541554807779307843400696350326524769427461062858381584935⟩
private def state32 : State := ⟨262111,[37,61,823,24571,131071,262111],1,912195839461266846085822306047034543840721633280,456307321791735757147472076243348908859974794285⟩
private def pick32 (s : State) : Option Offer :=
  if s.den=456307321791735757147472076243348908859974794285 then some ⟨1685503,38539181,38539181,82716184965186604769353248372811,[(37,81659722923020468753577506280115),(61,85119641923893259356547862563745),(823,92945863473221064624281587679682),(24571,61543694220310546750954451651045),(131071,162260592151167408613834878265715),(262111,17659034680624814702905835359178)]⟩ else 
  if s.den=3225844695103825882984274919275802077599935005351133453216205 then some ⟨4194271,69463541,69463541,81951533910795405922891685036542,[(37,25958422335740094101639824807589),(61,85119641923893259356547862563745),(24571,62308345274701745597416014987314),(262111,17543753745367315198626134187014),(1685503,29440626602031459651409100578829),(4194271,20282570392060316055143472046468)]⟩ else none
private def state33 : State := ⟨316031,[37,61,8191,24571,131071,316031],0,1099846918632581048949283493409902717002925998080,550176296352171572605013706892353998939100969485⟩
private def state34 : State := ⟨365411,[61,8191,24571,131071,365411],0,1271697999668921837847609039255200016534633185280,636141614671799179565202982141758141151772529785⟩
private def state35 : State := ⟨524287,[37,823,8191,24571,131071,374783,524287],0,683836287102568317520930033453537897783014998912532480,342074863688566764780403399787741971683926874339339635⟩
private def state36 : State := ⟨124727221,[786271,1048447,5996527,67108351,124727221],0,90963970261439006496415230723576725974820249904510712385609887853466475291093348154081280,45502781949189256392594554163219412576342857566996423787439410934652978382644374692815135⟩
private def state37 : State := ⟨1048447,[37,823,131071,374783,786271,1048447],0,1075231380410652464134744283122066652433743331719141665013760,537861938249514135492483212828353365238249895880036764483885⟩
private def state38 : State := ⟨1048447,[24571,131071,374783,974431,1048447],0,1332541238243652199152134555587890262230268128858393343426560,666575959625132185419627468849220177321143835003809252093485⟩
private def state39 : State := ⟨374783,[37,823,8191,24571,131071,374783],0,1304314207272659907380924288661075397077589032960,652457268039388283097622866460053313707810558605⟩
private def pick39 (s : State) : Option Offer :=
  if s.den=635774588152889164087099747387536210529615550432028755 then some ⟨1048447,84466585,84466585,8057206691165233292274681341309,[(8191,8057206691165233292274681341309),(24571,8057206691165233292274681341309),(131071,162260592151167408613834878265715),(374783,113493168184691757682156170900208),(974431,349211710354708356129608701940384)]⟩ else none
private def state40 : State := ⟨3897727,[8191,131071,499711,524287,786271,3897727],1,2794314074729159742033898207449647641020400600690192508642383626240,1397796228318074866664300802556388353152202676568424479240782690515⟩
private def pick40 (s : State) : Option Offer :=
  if s.den=731243037964275626783739125091574897197819438259403186854633133349939879761160595 then some ⟨51539607551,495407184361,495407184361,1787490572695904742719610441,[(8191,1651126253310256454422423907),(499711,1373748212230111346773846983),(524287,1373748212230111346773846983),(786271,7017441159780014670215724517),(4194271,4951799117043592163441359179),(124727263,2664269149791499822837810741)]⟩ else none
private def state41 : State := ⟨786271,[37,823,8191,131071,499711,524287,786271],1,716908433510280794871755599018106866620862358966606317486080,358618299413497883937048644647608299183653107713399239926445⟩
private def pick41 (s : State) : Option Offer :=
  if s.den=1504142333299351183158528955834768708625319903742186743445530396595 then some ⟨16777183,151143091,151143091,10806171400411387875424695335969,[(37,6292705106520489165492444707456),(823,4502784277727103827238449257754),(8191,6292705106520489165492444707456),(499711,10639974203868356764326386018562),(524287,4502784277727103827238449257754),(786271,9016250571618002537170699886267),(4194271,20282570392060316055143472046468)]⟩ else none
private def state42 : State := ⟨974431,[8191,24571,131071,499711,524287,974431],1,888469281218573134371406525810930454416665161893782466068480,444438098461973233837521983963052945589785559180327564873645⟩
private def pick42 (s : State) : Option Offer :=
  if s.den=8172334903502463662262474660243751848107239128804857681182350363818849735 then some ⟨16777183,494014825,494014825,1377620061992829723129764809920,[(8191,1377620061992829723129764809920),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,1377620061992829723129764809920),(1948861,10912860698947974047769076886476),(9435263,1377620061992829723129764809920)]⟩ else 
  if s.den=14531524793039491725098466402873163086422005882477220678019462565474372135 then some ⟨16777183,204625235,204625235,3664870284719303432596937754315,[(8191,3325908135630861594009894306847),(24571,3325908135630861594009894306847),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1948861,10912860698947974047769076886476),(16777183,3380408316876509177339177084637)]⟩ else none
private def state43 : State := ⟨1685503,[37,24571,131071,499711,524287,1048447,1685503],1,1611267184354682059391018255867534552341178388163826921486816378880,806002149634486684850713379769713405095056851692307750202102564595⟩
private def pick43 (s : State) : Option Offer :=
  if s.den=7604842260366735741564596475746125411697401395668918700095140849928313485 then some ⟨16777183,591013925,591013925,1151520641145429740808136144785,[(37,5174271501731384188647372937428),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,1151520641145429740808136144785),(1048447,3597579592954363453421692186175),(1685503,2728212549922450476033816896038),(9435263,1151520641145429740808136144785)]⟩ else 
  if s.den=8151113441290107630168906871738567750854196557130787047025616671492833115 then some ⟨40452067,279226773,279226773,2437319052646419857907927814872,[(37,4385925547342873821034532561801),(24571,2437319052646419857907927814872),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,2437319052646419857907927814872),(1048447,4385925547342873821034532561801),(10113017,2437319052646419857907927814872)]⟩ else 
  if s.den=13522445562811166222803746052944979654832901196245706817458961710979635885 then some ⟨16777183,237804841,237804841,4465267340988271535767655777418,[(37,4385925547342873821034532561801),(24571,2861862403557532821321956245893),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048447,4385925547342873821034532561801),(1685503,3946721427669295179750434938674),(16777183,3380408316876509177339177084637)]⟩ else 
  if s.den=329729387051668000292803842092328949141593266360223925389012396311545075187798705 then some ⟨40452067,690933445,690933445,984993183883111819730696659016,[(37,4385925547342873821034532561801),(24571,984993183883111819730696659016),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524287,984993183883111819730696659016),(1048447,4385925547342873821034532561801),(40452067,984993183883111819730696659016)]⟩ else none
private def state44 : State := ⟨16777183,[24571,131071,499711,2096893,3897727,16777183],1,131082540012055906904996829805137784358090470458880083477781841211175650837135360,65571240418298889807237846941597687583078317471653874919835392228859390413114745⟩
private def state45 : State := ⟨63963007,[37,823,24571,2096893,16777183,33554167,63963007],1,302736833657540521533835227250152339159774515030492806561434122347024424564965017335632138076160,151437629752475098847078873793095255163654335526714982969203167514297376223874086613541958612065⟩
private def pick45 (s : State) : Option Offer :=
  if s.den=325209833433880932548810435189848921977239994304271557556247306857555254135776211989642964867760404401055 then some ⟨15530444543,313086855229,313086855229,24684363520202515520107803255,[(37,20208154300444700809566372114),(823,8174947302981345108692964347),(24571,3301845200252081841880526662),(2096893,6694503421337253454281280816),(16777183,14052740125778780676359081421),(33554167,2173725030212762829049550890),(63963007,8217061617378533313381076631),(2147483647,2173725030212762829049550890)]⟩ else 
  if s.den=1539303514752402015874289705822569681287727592153702056370193496731063342657278772910823037821318183888275466755435 then some ⟨56799150203,573054426525,573054426525,3047265773870948848019640630,[(823,2584288297316124420185588332),(24571,3301845200252081841880526662),(2096893,2584288297316124420185588332),(16777183,1187609243276976407484088782),(33554167,1187609243276976407484088782),(2147483647,1650586719831800835318141080),(4733262517,4493232280367829212457751008)]⟩ else none
private def state46 : State := ⟨4194271,[37,823,24571,499711,524287,2096893,4194271],1,8407576795399450969556711723370287698265181917929684796441090096847912960,4205711013806190937834654975721162128375040394348690607105523601828857095⟩
private def pick46 (s : State) : Option Offer :=
  if s.den=141119129710992236361990631442728819489571544023721820862150125558206976384764865 then some ⟨33554167,526416037,526416037,2694187138766278228241490172397,[(37,1660986905724568374656012461230),(823,1292826749200797860432107646568),(24571,2013123840740810946994812564478),(499711,10639974203868356764326386018562),(524287,1492018355616447350530635057687),(2096893,1292826749200797860432107646568),(33554167,1605729890702494627454880439825)]⟩ else none
private def state47 : State := ⟨2096893,[37,823,24571,131071,499711,524287,2096893],1,2004537806656185142393414571913859591906576854798564517618573639680,1002727533296296528725648623019628948242743588659075822021401001945⟩
private def state48 : State := ⟨4194271,[24571,499711,524287,1048447,3897727,4194271],1,15628089682920887383276571382296207976933383846111550923538689710117355520,7817620342435099542777555285154139051990187897591121146363496464524220205⟩
private def pick48 (s : State) : Option Offer :=
  if s.den=36880648073702441091093220917457006169979522121500698444839968189429861489934355 then some ⟨16777183,1681945849,1681945849,404629396509112539762122398070,[(499711,10639974203868356764326386018562),(524287,404629396509112539762122398070),(1048447,404629396509112539762122398070),(3897727,5456423262477107265665378069981),(4194271,20282570392060316055143472046468),(4717631,404629396509112539762122398070)]⟩ else none
private def state49 : State := ⟨1048447,[37,823,24571,131071,499711,524287,1048447],1,955955716720151396490912068952393202473075346106462471454720,478196805128490833211636751622342650885259089833899880452365⟩
private def state50 : State := ⟨1685503,[37,8191,24571,131071,499711,1048573,1685503],1,1611460822632621155979006661873592372427243685133165069103204925440,806099013158206954279965587926969788955225250441422613210462038105⟩
private def pick50 (s : State) : Option Offer :=
  if s.den=7605756193188143222060450953040584751847045462155688449787983681036696615 then some ⟨9435263,295229217,295229217,2305207935574604484104123118897,[(37,2728212549922450476033816896038),(8191,2305207935574604484104123118897),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,2305207935574604484104123118897),(1685503,2728212549922450476033816896038),(9435263,2305207935574604484104123118897)]⟩ else 
  if s.den=8152093023752170618151514750120440234190605196543364391581827169210512785 then some ⟨40452067,278978773,278978773,2439485723316579813499822134724,[(37,2439485723316579813499822134724),(8191,2439485723316579813499822134724),(24571,2439485723316579813499822134724),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,2439485723316579813499822134724),(10113017,2439485723316579813499822134724)]⟩ else 
  if s.den=329769013187055397240896490823360306422974052181120344773682308631324000283176595 then some ⟨40452067,345087183,345087183,1972153030794762745293699345721,[(37,2192960653778572032832510743144),(8191,2192960653778572032832510743144),(24571,1972153030794762745293699345721),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048573,1972153030794762745293699345721),(40452067,1972153030794762745293699345721)]⟩ else none
private def state51 : State := ⟨524287,[37,823,8191,24571,131071,499711,524287],1,911781716136757756694573377938050530377353331883376640,456100122494022905508468002314225374182251549037671795⟩
private def pick51 (s : State) : Option Offer :=
  if s.den=456100122494022905508468002314225374182251549037671795 then some ⟨3145721,45073117,45073117,83462824602007965543896272355232,[(37,82299699754581635131757241122190),(823,92305886641659898246101852837606),(8191,15099127354380149190186895990875),(24571,60797054583489185976411427668623),(131071,162260592151167408613834878265715),(499711,15099127354380149190186895990875),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=36885080306955325125839352811425513479149577851344275743457876234368583392469945 then some ⟨8751347,1680258865,1680258865,405035645410433187583122327323,[(8191,405035645410433187583122327323),(499711,10639974203868356764326386018562),(1048573,405035645410433187583122327323),(3897727,5456423262477107265665378069981),(4194271,20282570392060316055143472046468),(4717631,405035645410433187583122327323)]⟩ else none
private def state52 : State := ⟨63963007,[37,786271,2096893,10113017,33554167,63963007],0,461274723393950558986104217618334797591683288369482814251775340005619739805740336416739263498231480320,230742820877892825069205280888144685237145895369490558805966653719038636418587765650151286910715119065⟩
private def state53 : State := ⟨1048447,[37,823,131071,499711,786271,1048447],1,1433641840547536618846325710829422203244991108958855553351680,717149729375673278033113238235643795200345516525853765024045⟩
private def pick53 (s : State) : Option Offer :=
  if s.den=10630951241270389200908279752591457808424014117567158685540760873802875781258905 then some ⟨33554167,243212539,243212539,9720132535924267775195236024354,[(37,2798230455716252881709973081872),(499711,10639974203868356764326386018562),(786271,8312368607311737299146163748180),(1685503,4205994384328783357759045358046),(2096893,2798230455716252881709973081872),(4194271,2798230455716252881709973081872)]⟩ else 
  if s.den=356712713318443931402272970501172458077313376511206076250135175666647619044616768607135 then some ⟨33554167,1827161809,1827161809,10640429505796460311420372666850,[(37,3272874713893693964304309565302),(499711,10639974203868356764326386018562),(786271,7392071637439544762921027105683),(1685503,3750348316091303640290980271137),(2096893,372470971366431908016499711583),(33554167,1276231669623460840301855954259)]⟩ else none
private def state54 : State := ⟨786271,[37,823,8191,131071,499711,786271],1,1367394320507585134261618803058828099481320112164700160,684011427736140480189378421833095802840148826336337235⟩
private def pick54 (s : State) : Option Offer :=
  if s.den=165540110090594447520287944299566546441286798998911733327060165501676145410687062003935 then some ⟨15590881,129136095,129136095,9016250571618002537170699886267,[(8191,5270135618100244760589587402837),(499711,10639974203868356764326386018562),(786271,9016250571618002537170699886267),(4194271,20282570392060316055143472046468),(7795441,10912864898656899658411700692863)]⟩ else none
private def state55 : State := ⟨7795441,[24571,499711,2096893,4194271,7795441],1,925305525244635371987843444609366508936059386338734530748438898192271992613897031362774302720,462864350548229295317225392578404712225375411043490518962260846892161512929695703513084370435⟩
private def pick55 (s : State) : Option Offer :=
  if s.den=462864350548229295317225392578404712225375411043490518962260846892161512929695703513084370435 then some ⟨33554167,719596009,719596009,2254059686545719842568887662878,[(24571,2254059686545719842568887662878),(499711,10639974203868356764326386018562),(2096893,945759461322800258786245178944),(4194271,945759461322800258786245178944),(7795441,10912864898656899658411700692863)]⟩ else none
private def state56 : State := ⟨2096893,[24571,131071,499711,1948861,2096893],1,7260674361435336797215650513759596609661869112497192123255543266793226240,3631999729556122469665931919890557989276085301663803845053802712617964885⟩
private def pick56 (s : State) : Option Offer :=
  if s.den=520620438913268484248322854201612628497421846556055443356533138031547034133949206300722040035 then some ⟨15590881,485317241,485317241,1402308997800218119443956071744,[(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(2096893,1402308997800218119443956071744),(4717631,1402308997800218119443956071744),(7795441,10912864898656899658411700692863)]⟩ else none
private def state57 : State := ⟨499711,[37,823,8191,24571,131071,499711],1,1739085609696879876507899051548100529436785377280,869943604350332748110229706848015255351079750285⟩
private def pick57 (s : State) : Option Offer :=
  if s.den=847700016330699090073799243473618353287007992149962835 then some ⟨1048447,12048181,12048181,72129939592748575760153850011928,[(8191,56486928096604535317551190081187),(24571,72129939592748575760153850011928),(131071,162260592151167408613834878265715),(499711,56486928096604535317551190081187),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=912089762150293318757926005455681050427073510947057395 then some ⟨1685503,26388601,26388601,86659411401228967665092796585806,[(37,83373874155788202204763899381946),(823,91231712240453331173095194577851),(24571,57600467784268183855214903438050),(131071,162260592151167408613834878265715),(499711,25790102849403684830686902078043),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=6751189315756797904608754871482591422890520631279871308048123086312943345 then some ⟨4194271,68630149,68630149,87681145193419040354032838961038,[(24571,56578733992078111166274861062817),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(1048447,41018821754986629810187767681477),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=21239824175245958979774894956292508636120773717238613183806549910353815685217135 then some ⟨4194271,510177781,510177781,1333975643760693151250248616499,[(8191,1333975643760693151250248616499),(24571,1333975643760693151250248616499),(499711,10639974203868356764326386018562),(786431,1333975643760693151250248616499),(3897721,87302927588677089032402175485096),(4194271,20282570392060316055143472046468)]⟩ else none
private def state58 : State := ⟨786271,[61,8191,131071,524287,730823,786271],0,1048471697721322384956446741116500969941336435045408345948160,524476150079287356156910097290832181069247855537359739370885⟩
private def state59 : State := ⟨1048573,[61,24571,131071,730823,1048447,1048573],0,1465986199449284575552787241433197580409538279815932791281481154560,733328625749482266784284677850321689294775401055465677732595739985⟩
private def state60 : State := ⟨7995391,[8191,131071,524287,786271,786431,974431,7995391],0,8790152025669610216988810540324165174491822740807957899826588159804702720,4397086007475959405810758592067401905489552233971115285081509460770487245⟩
private def state61 : State := ⟨1048447,[37,61,823,131071,524287,786271,786431,1048447],0,1182910761910012137162023471652725678313300823922078101543311114240,591725987385880071184538662929927877986911938882047409078699861715⟩
private def state62 : State := ⟨155170303,[61,823,786271,786431,1048573,33554167,155170303],0,25835439211129824147054051260111223482405491245432445583823397580808590695122174298030080,12923626254648506366741266435546170293955894436851273739744070087399906571842686511951135⟩
private def state63 : State := ⟨1048573,[37,61,823,8191,131071,786271,786431,1048573],0,1183052921326598044645544270926917858979836003448210233838660485120,591797099682839880205852331500231547044695833446387941288285960185⟩
private def pick63 (s : State) : Option Offer :=
  if s.den=83286724358903303596315503975951959660450585295636586723324694979811353283512545 then some ⟨310377607,7435726733,2147483646,91526323959904044920036629709,[(37,173071315182379622420211960962),(61,672791422045870996709409491043),(823,91526323959904044920036629709),(8191,91526323959904044920036629709),(786271,422636723672830542761592812130),(786431,192377971590313213774627063707),(1048573,657206460677493675754740498624),(33554167,633830307042730286126058675436)]⟩ else 
  if s.den=25850334201385016514618900141054954786371185205809071328833489911838761143568216271579815 then some ⟨310377607,9552890501,2147483646,71241760153184543125828216260,[(61,332498518417543057419157091566),(823,71241760153184543125828216260),(8191,83134777852091154930720968748),(786271,422636723672830542761592812130),(786431,104886471518384330372005356210),(33554167,633830307042730286126058675436),(310377607,71241760153184543125828216260)]⟩ else 
  if s.den=83105041527539048465826774771477143631572185583662010710656270733174241442010455813345215 then some ⟨536866807,38174918137,2147483646,17827536169154429401854704359,[(61,332498518417543057419157091566),(8191,83134777852091154930720968748),(786271,422636723672830542761592812130),(786431,78179359526369273510018600259),(1048573,316913557049165736464488099147),(3897727,17827536169154429401854704359),(536866807,17827536169154429401854704359)]⟩ else none
private def state64 : State := ⟨2096893,[61,131071,524287,786271,974431,2096893],1,3073398117254566002966758805809903209509957291869323988409885821302210560,1537401782948329966924576079085612332343841546062918806586518334370411495⟩
private def state65 : State := ⟨33554167,[786271,974431,1048447,15990781,16777183,33554167],1,442459924839684984895904872167987159226129471910207706788263759875761653350944892592233807999758499840,221331121177053249240954838661164033049482821772046029974770660092862726590127090247667815429053909215⟩
private def state66 : State := ⟨4194271,[61,524287,786271,974431,1048447,4194271],1,6147505628826990328741173082646006118744079381448625091929257570237153280,3075159158606793421840174313044342426052324379568659214285346386686454765⟩
private def state67 : State := ⟨1048447,[61,131071,524287,786271,974431,1048447],1,1465690739376700015817088897106817611910739070200651052656875274240,733180845636057713447742006428373947713994727467218788267459681715⟩
private def pick67 (s : State) : Option Offer :=
  if s.den=733180845636057713447742006428373947713994727467218788267459681715 then some ⟨6290681,137353661,137353661,9016250571618002537170699886267,[(61,85119641923893259356547862563745),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(974431,4954835050533359477959231205811),(1048447,4954835050533359477959231205811)]⟩ else none
private def state68 : State := ⟨93545327,[61,8191,131071,786271,1048573,93545327],0,267237698513339236334674318064959203782331561159134319548852258918235640241848320,133679946190879805906690425325946933601049951764099697484400942479788477846651195⟩
private def state69 : State := ⟨1948861,[61,8191,131071,786271,1048573,1948861],1,2856772264600314794285336388632462796884218110381037089835766666168893440,1429039274093080094815323327972833251211468337313094191058853666520279285⟩
private def state70 : State := ⟨3897721,[61,8191,131071,786271,3145721,3897721],0,33404712314167404541834289758119900472791445144891789943606532364779455030231040,16709999789327454395615354779305926492948104039446685538743124622938100646622345⟩
private def pick70 (s : State) : Option Offer :=
  if s.den=560367112604028916005766180231701081412762422574160098093028660561370458353230598791720453545 then some ⟨37146013,2377344921,2147483646,286270926793242101416864286335,[(8191,286270926793242101416864286335),(786271,422636723672830542761592812130),(3145721,3380409156411872865108343529792),(3897721,1364107899065594847480142301873),(4194271,286270926793242101416864286335),(7995391,2659988498224531496395127078736)]⟩ else none
private def state71 : State := ⟨7995391,[8191,524287,786271,4194271,7795441,7995391],1,2776032162029140106761625639171385501953252212313569850870377678837987010264749031520007618560,1388651048406728942909083773733141658077555546786867992818949116820973725017433616101214342945⟩
private def state72 : State := ⟨3897721,[61,8191,131071,524287,786271,3897721],1,10619092314631555026742442516573270134103218639438510441674926253743800320,5311977695837442162103808563857356228650952846564169403053584416080796945⟩
private def pick72 (s : State) : Option Offer :=
  if s.den=22279874002297804374689303248938557366500060646711545366314960562419620283302095 then some ⟨7995391,76614521,76614521,9016250571618002537170699886267,[(61,21279906488690295119593243647405),(8191,8882973161731010847496510679269),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(3897721,8882973161731010847496510679269),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=41409208721216725965592675534844752896431012509173035295509437154077303817727745 then some ⟨7995391,62066283,62066283,10965127939784583634994691318370,[(61,21279906488690295119593243647405),(8191,10965127939784583634994691318370),(131071,10965127939784583634994691318370),(524287,40564901414425672137713545389419),(786271,10965127939784583634994691318370),(7795441,43651463794338544516201087742548)]⟩ else 
  if s.den=173681443272346398432432356808208836575666599267861695921931662481668967160884766748895 then some ⟨15590881,632309665,632309665,9016250571618002537170699886267,[(61,21279906488690295119593243647405),(8191,1076315564213108978694401602835),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(4194271,20282570392060316055143472046468),(7795441,10912864898656899658411700692863)]⟩ else none
private def state73 : State := ⟨974431,[61,8191,131071,524287,786271,974431],1,1397962263628429846608595654822001293255115246727211127930880,699301772656183587198725358962707650185459758544989673552845⟩
private def state74 : State := ⟨310377607,[61,131071,786271,1048447,1685503,310377607],1,825106599033044426322725700060917391057838864275111236952853388807747709708533760,412741938527443374490203532451019595108780741645968301843777521304994917091229745⟩
private def state75 : State := ⟨2046820351,[37,131071,786271,1048573,1685503,402603647,2046820351],0,2190670757541386586558030945860380708387808559836824848470188353008651320051334504377221120,1095836218530091917105008983864710533406229424413560607359218896027577721782057607618661895⟩
private def state76 : State := ⟨2046820351,[37,786271,1048447,1048573,1685503,402650111,2046820351],0,2190923580203535944395836311076218138477946568563770755899619590630308921064763138800353280,1095962687662791507853714663466828717671520461491463559589704624207742531295730198678624135⟩
private def state77 : State := ⟨402650111,[37,61,786271,1048447,1048573,1685503,402650111],0,1070403456787367308919467061795278718470523869680464637035043313185850577796464640,535446448501132529463361126932057124964320066745058252349624319427016744224139385⟩
private def state78 : State := ⟨465564191,[61,786271,1048447,1048573,1685503,465564191],0,1237653996910393450938133790200791018231543224318037236571768830871139730577162240,619109956287216641704572601498603553966981461329409762668677608853222529145572185⟩
private def state79 : State := ⟨1610283007,[61,131071,1048447,1048573,1685503,465567743,1610283007],0,1992988406302938964935728384772617204418746405784031019242422309356107150221703078414909440,996949848197553875707920656638522780503627307386067427290667201333195255079320740899142535⟩
private def state80 : State := ⟨511703623,[37,131071,786271,1048447,1685503,511703623],1,1360310879486911081234763991992323266338599208669777985246596127493854332222177280,680466440056469858838698133150387994521641455315650279488811632141121530949128305⟩
private def state81 : State := ⟨1610283007,[1048447,1048573,1685503,591654493,1610283007],1,2532736776281115738146868095771858578621950168498936098911052641087607310213921784662589440,1266947433215429407814782417577611857803954212550457729966644331363224540910604254945271285⟩
private def state82 : State := ⟨767557631,[37,131071,786271,1048447,1048573,1685503,767557631],0,2040472157068035235386793128853225804961976424860435735982999916528933798978519040,1020702581003120064039756760145187355466256086432815594406921264599845719635262585⟩
private def state83 : State := ⟨1610283007,[37,61,131071,1048447,1048573,1685503,1610283007],1,4280769945915623752782427265348986901503954719388873768803068773931441329023221760,2141363664444325292759641762033592564645586512178244761451755478113515383902618745⟩
private def pick83 (s : State) : Option Offer :=
  if s.den=4598543451674183908149818185545405497237187385626546974381060868691440696613800795363163015 then some ⟨2147483647,18518375517,18518375517,158544844505051487914133472975,[(37,84777485442517298231850883715),(61,70432517331222080599750036937),(131071,60269027024535963372670112648),(1048447,79237910696394224121581550991),(1048573,69858181020210247154843217812),(1685503,104329798220150809965516011755),(1610283007,36750779419993599157056623525),(2147483647,36750779419993599157056623525)]⟩ else none
private def state84 : State := ⟨1685503,[37,61,131071,786271,1048447,1048573,1685503],1,2658396023958804484126076840120880727509952535864350230293847063889182720,1329805788880392310293840020652712858594791413692316732900700279273030535⟩
private def state85 : State := ⟨67108351,[37,61,786271,1048573,2096893,10113023,67108351],0,2244522586116689785869376965076149173088530679189748214610960113159530961477939924828160,1122774450907752916799594829244462278541335009105959742566151076970047980494314940941205⟩
private def pick85 (s : State) : Option Offer :=
  if s.den=1122774450907752916799594829244462278541335009105959742566151076970047980494314940941205 then some ⟨1496727403,11846779041,2147483646,57447237893653639802595286277,[(37,68521850136572626829228258368),(61,332498518417543057419157091566),(786271,422636723672830542761592812130),(1048573,316913557049165736464488099147),(2096893,57447237893653639802595286277),(10113023,57447237893653639802595286277),(67108351,57447237893653639802595286277)]⟩ else none
private def state86 : State := ⟨3897727,[61,131071,786271,1048447,1048573,3897727],1,6147540805404735369541552692779536682366765239186309907554521335243735040,3075176922304739225278553750529448201630077521378907437351845589969303815⟩
private def state87 : State := ⟨4194271,[37,61,823,786271,1048447,1048573,4194271],1,6615253365285245719526295138052171131444733232614600718310389362678824960,3309140272033423812172659839385082443716347213560988616229192746050747495⟩
private def state88 : State := ⟨1048573,[37,61,823,131071,786271,1048447,1048573],1,1577211340915716891876896667181377633936171338581427412983800135680,788966729148742132344967656926574950382640323803823981862209844345⟩
private def state89 : State := ⟨255852511,[786271,2096893,67108351,124727221,201326143,255852511],0,57648081140601450724076210384603078799866199517722626348279062909634970875301863590691636813138303663485680315279605760,28837220445236082686778644663140295801107706365951398478162028178452063415552296553777707764916123889324252310298316155⟩
private def state90 : State := ⟨7995391,[37,131071,786271,1685503,2096893,3145721,7995391],0,133707931978844396152223568472923627220935581044728079130260519592813190921101959495680,66884537283001728816395725445620541030743069311851315281006194799975007510309126820785⟩
private def pick90 (s : State) : Option Offer :=
  if s.den=4488511004460266351017498898104334680301007686197046525689427353811097595229461001192753875535 then some ⟨201326143,1608728831,1608728831,423045028302769894801959457681,[(37,730899272941004641907049529079),(786271,423045028302769894801959457681),(1685503,423045028302769894801959457681),(2096893,423045028302769894801959457681),(3145721,730899272941004641907049529079),(7995391,2659988498224531496395127078736),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=903654608341041221203037178662095712766139956475405715008602825021484629444122583339055537309763611505 then some ⟨201326143,4135351869,2147483646,164572388372467399079928019268,[(37,164572388372467399079928019268),(786271,422636723672830542761592812130),(1685503,164572388372467399079928019268),(2096893,164572388372467399079928019268),(7995391,2659988498224531496395127078736),(67108351,1267660295320767004035539524237),(201326143,164572388372467399079928019268)]⟩ else none
private def state91 : State := ⟨511705021,[786271,2096893,33554167,100663097,124727221,511705021],0,164968061730957282351980771088326206050674473764244880015126227738234963226185562520969722012180849085848420238122313042024287636029440,82521746762960248376625952692839621944028110852070562574176218611721832311209918575894242802446825443273899645082338746208177764564345⟩
private def state92 : State := ⟨124727221,[786271,2096893,7995391,16777183,33554167,124727221],1,12517575372219226993214967134416783331186196492268671847790256787347251962656700206501047699987047309136363520,6261649621336593439713924976681049777356129454737573123111425742982125198517176803038782478854663172247141835⟩
private def pick92 (s : State) : Option Offer :=
  if s.den=6261649621336593439713924976681049777356129454737573123111425742982125198517176803038782478854663172247141835 then some ⟨201325001,1862770959,1862770959,365350732227019289131374747218,[(786271,422636723672830542761592812130),(2096893,365350732227019289131374747218),(7995391,2659988498224531496395127078736),(16777183,365350732227019289131374747218),(33554167,633830307042730286126058675436),(124727221,682053133379343866008845161075)]⟩ else none
private def state93 : State := ⟨33554167,[37,786271,1685503,2096893,7995391,16777183,33554167],1,100359610127604918461304037817957521183196050756816117076593406268178184571902837750215006792879964160,50202751020457622796822555492365614217894981038161454131263180657108725275913722178086389649094027135⟩
private def pick93 (s : State) : Option Offer :=
  if s.den=50202751020457622796822555492365614217894981038161454131263180657108725275913722178086389649094027135 then some ⟨150964031,2925736401,2147483646,2104196661889649438733282328934,[(37,1461795299308918884557485050111),(786271,422636723672830542761592812130),(1685503,232613140954620445632808468060),(2096893,232613140954620445632808468060),(7995391,2659988498224531496395127078736),(16777183,232613140954620445632808468060),(33554167,1276231669623460840301855954259)]⟩ else 
  if s.den=4061610547552499440194191975179783060967408704893702742123657138517558276270238234758172734524022991775920305 then some ⟨80904143,4805370093,2147483646,141625872861126354649485519838,[(37,141625872861126354649485519838),(786271,422636723672830542761592812130),(2096893,141625872861126354649485519838),(7995391,2659988498224531496395127078736),(16777183,141625872861126354649485519838),(33554167,633830307042730286126058675436),(80904143,141625872861126354649485519838)]⟩ else none
private def state94 : State := ⟨7995391,[37,524287,786271,1685503,2096893,4194271,7995391],1,178276222525948460524540646308245397333651200385677351625425275988656266482235924807680,89178879841700183876597103099902474583586962755339055178441169343971056150647743922535⟩
private def pick94 (s : State) : Option Offer :=
  if s.den=1496170386839215016031319015976931098241687270560507555775805152817792355742692768325507518905 then some ⟨80904143,1399920573,1399920573,4508279482523078369935011862862,[(37,3216037575683883907712331884161),(786271,1766237527556323543035094654066),(1685503,2240387524161017044355301907914),(2096893,486145247786052021200455073864),(4194271,486145247786052021200455073864),(7995391,2659988498224531496395127078736),(16777183,2252537151229939984743342306413)]⟩ else none
private def state95 : State := ⟨4194271,[37,61,524287,786271,1685503,2096893,4194271],1,22297371101498020425332572350204392396726914751106306185541031132514361582551040,11153785955145931434322236786156233583021388541891078895133605016186332369567385⟩
private def state96 : State := ⟨2096893,[37,61,131071,524287,786271,1685503,2096893],1,5316148094710600653780339555995508254287493694044236088060343042252472320,2659290721831262556549692851548274678250735000645184561306030300900044935⟩
private def state97 : State := ⟨2096893,[37,61,823,131071,524287,786271,2096893],1,3154040628032090492683695533202833250047163159532244413576202158080,1577743096174413546905400258289824864299105371301732812879022049145⟩
private def pick97 (s : State) : Option Offer :=
  if s.den=1577743096174413546905400258289824864299105371301732812879022049145 then some ⟨4194271,37260003,37260003,48319419373562964610281295428306,[(37,28546133690581926267999376959921),(61,85119641923893259356547862563745),(823,39538151290338137164860580010787),(131071,18265289292700189179446636514322),(524287,40564901414425672137713545389419),(786271,18265289292700189179446636514322),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=6149611865022608390938945032543224198849959081567789131544511974547793415 then some ⟨4194271,44064849,44064849,27046557375925016624867351931841,[(61,85119641923893259356547862563745),(131071,15444617405630436335473411354787),(524287,40564901414425672137713545389419),(786271,15444617405630436335473411354787),(2096893,27046557375925016624867351931841),(3897727,15444617405630436335473411354787)]⟩ else 
  if s.den=6617482113734553681792460046737522023408672984795090186806908689089448295 then some ⟨5846591,95794953,95794953,44096989548080398272650836153894,[(37,7104390289140565964124949410055),(61,85119641923893259356547862563745),(823,23198892320057229325385558394002),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(2096893,26090627234686298338344476693735),(4194271,20282570392060316055143472046468)]⟩ else none
private def state98 : State := ⟨1048447,[37,61,823,131071,524287,786271,1048447],1,1504148816312169567314177794968574114879990671694536974008320,752419458777540650336187997332159945356823343538145633982765⟩
private def pick98 (s : State) : Option Offer :=
  if s.den=752419458777540650336187997332159945356823343538145633982765 then some ⟨3897727,51598505,51598505,66070219041421957847660880722606,[(37,14937582774045786438588527933898),(61,85119641923893259356547862563745),(823,35395902539015283756891843742510),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(786271,13189621169099316480714881465336),(1048447,43863937671505990571483918445432)]⟩ else 
  if s.den=1268205255027921098763595878067347584378761816003575080514852355795 then some ⟨4194271,83582445,83582445,67064313423814158875209941241986,[(37,8142436295586674054901710698503),(61,85119641923893259356547862563745),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(1048447,41121881684167319586061211457490),(1685503,33211053759202184861781451295235)]⟩ else 
  if s.den=33461368503830840725394020023040794943888205785460638227662528100779607494003045 then some ⟨6290681,128628073,128628073,5290950241024577324786240207949,[(37,5290950241024577324786240207949),(61,85119641923893259356547862563745),(524287,40564901414425672137713545389419),(786271,5290950241024577324786240207949),(1685503,5290950241024577324786240207949),(4194271,20282570392060316055143472046468),(6290681,5290950241024577324786240207949)]⟩ else 
  if s.den=42529056008914228754923166370388224188638601376102192710091153599144570634098995 then some ⟨7995391,134760309,134760309,35630992782410364225989603606672,[(37,5050186801232972291023384451156),(524287,40564901414425672137713545389419),(786271,9016250571618002537170699886267),(1048447,5050186801232972291023384451156),(1685503,31664929012025333979842288171561),(4194271,20282570392060316055143472046468),(7995391,42559820961946629678273931281873)]⟩ else none
private def state99 : State := ⟨786271,[37,61,823,8191,131071,524287,786271],1,1434643221516154894963009891733852432242696511123619840,717651401336968535687724794226279387853485530063174995⟩
private def pick99 (s : State) : Option Offer :=
  if s.den=717651401336968535687724794226279387853485530063174995 then some ⟨1685503,15973027,15973027,108173126317961695085187050160780,[(37,87302793198120766688929546979898),(61,85119641923893259356547862563745),(823,87302793198120766688929546979898),(8191,42607123486479859260661690164522),(131071,162260592151167408613834878265715),(524287,108173126317961695085187050160780),(786271,42607123486479859260661690164522)]⟩ else 
  if s.den=752509882854109108371684650656232456559692882714933594032135 then some ⟨3897727,25797347,25797347,57719972603723689529101892236076,[(37,26381190819423289027617809492718),(61,85119641923893259356547862563745),(823,33647940934068813799018197273948),(8191,26381190819423289027617809492718),(131071,162260592151167408613834878265715),(786271,26381190819423289027617809492718),(1048573,50453222489078164757701504454846)]⟩ else none
private def state100 : State := ⟨1048447,[61,24571,131071,524287,786431,974431,1048447],0,1465988995601391054036090380338494551720252467919547444959316541440,733330042204800257982834409328936908616322600625957639129468828115⟩
private def state101 : State := ⟨1948861,[61,8191,24571,131071,524287,786431,1948861],0,2724989933640693837320385151011055549778944368375565667232236175360,1363119279640543809627653710487226643466875368786886156907784322745⟩
private def pick101 (s : State) : Option Offer :=
  if s.den=5313058641759820058205708048093983520000352929303390698388766018233964145 then some ⟨4194271,304841977,304841977,2232516468169595051952931058650,[(61,85119641923893259356547862563745),(8191,2232516468169595051952931058650),(24571,7094745444750553785009829690844),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(786431,2232516468169595051952931058650),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=173716786087894187202143040754442785702433460383027914530207319432004242192961164788095 then some ⟨15590881,210610361,210610361,3231392466213364151285744270025,[(61,21279906488690295119593243647405),(8191,3231392466213364151285744270025),(24571,7094745444750553785009829690844),(524287,40564901414425672137713545389419),(786431,3231392466213364151285744270025),(4194271,20282570392060316055143472046468),(7795441,10912864898656899658411700692863)]⟩ else none
private def state102 : State := ⟨1685503,[37,61,24571,131071,786431,1048447,1048573,1685503],0,2658936986073484148055938481250692473211696451971929154682413635673784320,1330076393959583661328848324918423324906502219033211628779174891772644135⟩
private def state103 : State := ⟨1685503,[37,61,24571,131071,524287,786431,1048447,1685503],0,2535764749148352093467832009234152738110706971536514499389088071680,1268463324880178739419046957072538893244916871818377574836635018995⟩
private def pick103 (s : State) : Option Offer :=
  if s.den=6262923818069544108059004762144673601666547848284782687879422817933226205716682760003348392129624026847603435 then some ⟨124727221,1838160097,1838160097,370242360800130526893245477118,[(24571,370242360800130526893245477118),(786431,370242360800130526893245477118),(2096893,370242360800130526893245477118),(7995391,2659988498224531496395127078736),(16777183,370242360800130526893245477118),(33554167,633830307042730286126058675436),(124727221,682053133379343866008845161075)]⟩ else none
private def state104 : State := ⟨1048447,[37,61,823,24571,131071,524287,786431,1048447],0,1504454898444828427264386206875897498974020216823285200977920,752572570253614938341282665811059899178415506717209981137165⟩
private def pick104 (s : State) : Option Offer :=
  if s.den=25798387408749280627758824880772143593854432335971160045054057490638421268671865 then some ⟨4194271,124391805,124391805,5471138021044689615419192726270,[(61,85119641923893259356547862563745),(24571,7094745444750553785009829690844),(524287,40564901414425672137713545389419),(786431,5471138021044689615419192726270),(2096893,5471138021044689615419192726270),(3897727,5471138021044689615419192726270),(4194271,20282570392060316055143472046468)]⟩ else none
private def state105 : State := ⟨786431,[37,61,823,8191,24571,131071,524287,786431],0,1434935159821782699060312201345128703544687210832855040,717797437785233720294190040899597117621029490968270195⟩
private def state106 : State := ⟨124727101,[24571,1048447,1048573,31981567,33554167,124727101],1,133365715532660891103561318889307138675559159953725911213725933332589041845505365016756405594174008191373803520,66713348706623698457214345833685759550379152998681666381501386331036227348047121441679650209567041176163272905⟩
private def pick106 (s : State) : Option Offer :=
  if s.den=71632346929487789987488702019561532613522784866782940236620196904358033044526660227101670354589069704700442930106971415 then some ⟨1073733343,7581823691,2147483646,151413815382803109559945812208,[(24571,130343641935938780556778546231),(1048447,89762669455073315938803622975),(1048573,316913557049165736464488099147),(31981567,110832842901937644941970888952),(124727101,89762669455073315938803622975),(1073733343,89762669455073315938803622975)]⟩ else none
private def state107 : State := ⟨4194271,[61,24571,1048447,1048573,1948861,4194271],1,15977406963167533001608336652254073027081977987254110516540200592619819101061120,7992357020973863288786095578533677480317775424521399337834221234074576122480395⟩
private def state108 : State := ⟨255852511,[24571,1048447,6291437,67108351,124727101,255852511],0,25591593132384822101184269287762205133604872396587179108612187142968922182473922379774917624090864238365221649236623360,12801647440517931491949095161260454937405952278522003995846709124402580521224634688063731845678555044582917193652539565⟩
private def pick108 (s : State) : Option Offer :=
  if s.den=277195863596886605516104820174530498872564640327954423476453072118961555340203822913246288001104525423397579904209210185154681845917166318324513245039717943351919800065 then some ⟨31930137853,520559005627,520559005627,1307372894302643217552238709,[(24571,3301845200252081841880526662),(1048447,4952369417443509103303116746),(67108351,1307372894302643217552238709),(511705021,2597645012740773797751782678),(12884862973,1307372894302643217552238709),(31930137853,2664272610489461641550590185)]⟩ else none
private def state109 : State := ⟨6291437,[61,24571,131071,1048447,1948861,6291437],0,23966224724943164747677964216623066099995085064624808920346760185326762176020480,11988593650473405158610525359072693263200690671519470030864891500392427903750065⟩
private def state110 : State := ⟨7995391,[24571,131071,1048447,1048573,1948861,7995391],1,30457164393261569116355658861117971711931660641815222568078891282355498327736320,15235548536153538427629199332553370567384753815201634699599928556578427874234795⟩
private def state111 : State := ⟨1948861,[61,24571,131071,1048447,1048573,1948861],1,3809339728841508848641274731885312403936124788104851215309879901117480960,1905541397056571520721025317280089312378188110525380772447517395531804245⟩
private def pick111 (s : State) : Option Offer :=
  if s.den=11987153061177230390540860263932829515680532761307912843000921177241405859740845 then some ⟨7995391,375900701,375900701,1810490728086928805505870059188,[(61,21279906488690295119593243647405),(24571,7094745444750553785009829690844),(131071,10141282475904666512092000695347),(1048573,1810490728086928805505870059188),(1948861,10912860698947974047769076886476),(6290681,1810490728086928805505870059188)]⟩ else none
private def state112 : State := ⟨4194271,[61,24571,974431,1048573,2096893,4194271],1,17191021630379278238210048467306383010213158833003681542084584430021696227901440,8599442182270027012297204529188186624256928053489166555084848876437231875026635⟩
private def state113 : State := ⟨2096893,[61,24571,131071,974431,1048573,2096893],1,4098690220944010841025581666450431209567037815621800765921853525479915520,2050282917405677175436972129170524895567532010566119012120306216846081685⟩
private def state114 : State := ⟨3897721,[61,24571,131071,2096893,3145721,3897721],0,93402456470421387821483126954771822251777969739802445212264002920956992889070383267840,46722593067718107832294914507721364043620444367093688262465327948421678749918244507845⟩
private def state115 : State := ⟨255852511,[24571,524287,2096893,33554167,62363527,255852511],1,4155678023180201655258229890382341645825585527809478806983647483826526266623141546180571199302520517659102175665280495124480,2078789114489326458548927031354590402449137502693881377050370731586273186636150703081855861309781997039591755567046501803555⟩
private def pick115 (s : State) : Option Offer :=
  if s.den=1063726827484332199747634336106768340331634357247860126615068873264139284279388414879665818230495084300566237113862397113364649149655 then some ⟨1023410041,6029506277,2147483646,140878728659370945058362179220,[(24571,140878728659370945058362179220),(524287,112872381680394248128709463630),(2096893,112872381680394248128709463630),(33554167,633830307042730286126058675436),(62363527,112872381680394248128709463630),(511705021,112872381680394248128709463630)]⟩ else none
private def state116 : State := ⟨33554167,[24571,524287,2096893,7795441,7995391,33554167],1,260448301993787539810817926165924178260459313700530476094140476263159170004304979296656957842546119860551680,130283699278354105781489536802348958287133536389872761300154765293126263740526006743500284003453557170860315⟩
private def state117 : State := ⟨7795441,[61,24571,524287,2096893,4194271,7795441],1,970812354355027275528229187786876337244390175830803442096722778431236188971957541101927137280,485628216620965903400129573691101599441487976309824105763464988032183968592589259207350779395⟩
private def state118 : State := ⟨7995391,[24571,524287,2096893,3897721,4194271,7995391],1,995713306764561937416787838611035624637204568607681154514728033238766753112508251419998945280,498084389647400473604028994937383338320446270120674489974878405740949282129063747613909149645⟩
private def pick118 (s : State) : Option Offer :=
  if s.den=78845331373379355966614557306999327635575473965017728559263248596387690737692588936492061139078448308884205 then some ⟨49113698,3143276769,2147483646,216514415960383705850736434105,[(2096893,216514415960383705850736434105),(3897721,1364107899065594847480142301873),(4194271,216514415960383705850736434105),(7995391,2659988498224531496395127078736),(9435263,1127029951523239253461369667482),(16777183,216514415960383705850736434105)]⟩ else 
  if s.den=902579787381959265755585288621462728038323737635514828137845870383357459291970130253221100904383536403551385376327064240815 then some ⟨255852511,4865972437,2147483646,139862019905205831096397806181,[(24571,139862019905205831096397806181),(3897721,1364107899065594847480142301873),(12581357,139862019905205831096397806181),(16777183,139862019905205831096397806181),(33554167,633830307042730286126058675436),(255852511,1329994249112265748197563539368)]⟩ else none
private def state119 : State := ⟨7795441,[61,131071,524287,2096893,4717631,7795441],0,1091950028252964050949673964787542865276006638097153666749711624485991763207573089810047303680,546224774032432333490958662628601091745084274041065016041405310948019354957136880164308282595⟩
private def state120 : State := ⟨7995391,[24571,131071,524287,2096893,7795441,7995391],1,1850625169638819379987802274673099115124889195721259659486223241813329792492446257292330926080,925735955668415606753179609120076053326091230727766724373378852755969133331983276655971813795⟩
private def state121 : State := ⟨3897721,[61,24571,131071,524287,2096893,3897721],1,29691897907832093179716175477290053682994864053404097759517211921764540187934720,14852745385785359805365737936619733295998101664799163136993181514960061222822445⟩
private def pick121 (s : State) : Option Offer :=
  if s.den=115783700342912011026500093506380870344688737639943653083805263902161774618900223473245 then some ⟨12581357,170955049,170955049,3980957203796168236755319317089,[(61,21279906488690295119593243647405),(24571,7094745444750553785009829690844),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(2096893,3980957203796168236755319317089),(7795441,43651463794338544516201087742548)]⟩ else 
  if s.den=1045158761411135893159129301540169055916469840622176951913946474395580741454411937125322219885 then some ⟨16777183,143187659,143187659,7275242410274775183004910079540,[(61,21279906488690295119593243647405),(24571,7094745444750553785009829690844),(2096893,4752956634634811139183085707572),(3897721,7275242410274775183004910079540),(4194271,20282570392060316055143472046468),(16777183,4752956634634811139183085707572)]⟩ else none
private def state122 : State := ⟨4194271,[61,24571,524287,1948861,2096893,4194271],1,31950943659316577509908229153203924764537397598648470034036746458963261490462720,15982785643709066620266345133775348566800767388871304736731933462126471069917195⟩
private def state123 : State := ⟨4194271,[61,24571,524287,1048447,3897721,4194271],1,59390649227704752421951001219653596243340023121340092497763728391384209932943360,29708926131177578854148093880404954087375585624883506583196914876406688822514415⟩
private def pick123 (s : State) : Option Offer :=
  if s.den=231594180828953076480359071107157875695845222579227507442423141301050634721270593782015 then some ⟨7995391,109150657,109150657,35635137012349429432537454797374,[(61,21279906488690295119593243647405),(24571,36494787290958409494113359442182),(524287,40564901414425672137713545389419),(1048447,6235095166141573723433925046036),(4194271,20282570392060316055143472046468),(7795441,43651463794338544516201087742548)]⟩ else 
  if s.den=1092575886898274731149112844986332316276865993241663645163106126519216806930742512614441206465 then some ⟨7995391,142963065,142963065,4760423497089104286668372805687,[(61,21279906488690295119593243647405),(524287,40564901414425672137713545389419),(1048447,4760423497089104286668372805687),(4194271,20282570392060316055143472046468),(4717631,4760423497089104286668372805687),(7795441,43651463794338544516201087742548)]⟩ else 
  if s.den=1456885113051259368106541681791447012640215320619917475745409848942834507879037220163239902215 then some ⟨7995391,63913905,63913905,10648148221296710425168814436601,[(61,21279906488690295119593243647405),(24571,10648148221296710425168814436601),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6290681,10648148221296710425168814436601),(7795441,43651463794338544516201087742548)]⟩ else 
  if s.den=1851686029052183967113374593898530114917679630002952399957583002150148535394734414089378692865 then some ⟨9435263,134688513,134688513,5052878814111467151818278778262,[(24571,5052878814111467151818278778262),(524287,40564901414425672137713545389419),(1048447,5052878814111467151818278778262),(4194271,20282570392060316055143472046468),(7795441,43651463794338544516201087742548),(7995391,42559820961946629678273931281873)]⟩ else none
private def state124 : State := ⟨1948861,[61,24571,131071,524287,1048447,1948861],1,3632876391023913284747928836577401694049370657774130595751830487040,1817271088476025532529471307462703419197507575080972686162544139065⟩
private def pick124 (s : State) : Option Offer :=
  if s.den=3810623024527758606982320678319390560791319251634266058805435667396425045 then some ⟨4717631,89329657,89329657,45778953103059480473662371716575,[(61,85119641923893259356547862563745),(24571,26350971200248358452988442522981),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1948861,10912860698947974047769076886476),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=7083215684245862714676303433994835833777928423052183939282157704260570865 then some ⟨6290681,70152265,70152265,36064962151653919463325407119778,[(61,85119641923893259356547862563745),(24571,36064962151653919463325407119778),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,9701251040745112462537727254616),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=7622127425533428086347918150222900532740949294442446389363660168700296615 then some ⟨4717631,34466959,34466959,62252866420976226656506097679922,[(61,85119641923893259356547862563745),(24571,36064962151653919463325407119778),(524287,40564901414425672137713545389419),(1048447,45933328687005251804765055019554),(1948861,19745424417682944611584364459410),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=22281820325461579504674255914689668973867738776892139113662608415604267242018665 then some ⟨4194271,90338429,90338429,7533501981110131181567804492854,[(61,85119641923893259356547862563745),(24571,7533501981110131181567804492854),(131071,10141282475904666512092000695347),(1048447,7533501981110131181567804492854),(3145721,7533501981110131181567804492854),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=33415997891684493564501084045620491369341602244372097569659624932508501190420815 then some ⟨4717631,78588517,78588517,8659849553362572383529634677590,[(61,85119641923893259356547862563745),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1048447,8659849553362572383529634677590),(3897721,87302927588677089032402175485096),(4717631,8659849553362572383529634677590)]⟩ else 
  if s.den=44558250323787447907822643162466067877665972550254335515347423109195592189609065 then some ⟨6290681,73785953,73785953,9223499950483487377695714181039,[(61,85119641923893259356547862563745),(24571,9223499950483487377695714181039),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(3897721,87302927588677089032402175485096),(6290681,9223499950483487377695714181039)]⟩ else none
private def state125 : State := ⟨1048447,[61,24571,131071,524287,974431,1048447],1,1864101404318988868759270197980873809458735743102451890257920,932478554640903344327518128518505639549207242117817887557165⟩
private def pick125 (s : State) : Option Offer :=
  if s.den=932478554640903344327518128518505639549207242117817887557165 then some ⟨3145721,20044343,20044343,81672008358954291332632474092132,[(61,85119641923893259356547862563745),(24571,62587870826542860187675225931724),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(974431,33952957891504696708031249258883),(1048447,53037095423916127852988497419291)]⟩ else 
  if s.den=8201090608159877292565424180470207247618361385892223579173647305850171495 then some ⟨4194271,66623317,66623317,80545661613712074349559556544387,[(61,85119641923893259356547862563745),(24571,63714217571785077170748143479468),(524287,40564901414425672137713545389419),(974431,10215113333998019446055938866922),(2096893,27046557375925016624867351931841),(4194271,20282570392060316055143472046468)]⟩ else none
private def state126 : State := ⟨3897721,[61,8191,24571,131071,1048573,3897721],1,14161643940929434318672711122071369904558662119000290799963427569076797440,7084066929159735307856549277831179825715580988209320709358613215956190035⟩
private def pick126 (s : State) : Option Offer :=
  if s.den=7084066929159735307856549277831179825715580988209320709358613215956190035 then some ⟨4717631,210433297,210433297,70547147142047261501272624464166,[(61,85119641923893259356547862563745),(8191,3234111443123361446581095076715),(24571,35974713668891808764327866925430),(131071,10141282475904666512092000695347),(1048573,37626047950754592785530772226755),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=186934299735728294818771686658328222620201361528914022151089858242499331359918834639945 then some ⟨6291437,305204077,305204077,2229867767598258285805104808163,[(61,85119641923893259356547862563745),(8191,2229867767598258285805104808163),(24571,7094745444750553785009829690844),(3897721,87302927588677089032402175485096),(4194271,20282570392060316055143472046468),(6291437,2229867767598258285805104808163)]⟩ else none
private def state127 : State := ⟨1048573,[37,61,823,24571,131071,1048447,1048573],1,2005936038566446333936470670685688456330851586450270915133440,1003428498760277477288323818284757991052245757256498054566695⟩
private def pick127 (s : State) : Option Offer :=
  if s.den=1003428498760277477288323818284757991052245757256498054566695 then some ⟨2096893,128439733,128439733,103157005989265361522718796433376,[(37,84300795231989033983051507697198),(61,85119641923893259356547862563745),(823,90304791164252499394807586262598),(24571,41102873196231789997588903590480),(131071,162260592151167408613834878265715),(1048447,19619491861764530679211149773822),(1048573,33927274983675609600345745357738)]⟩ else 
  if s.den=1691281744945943968801901660690414448192533380593099240466328122585 then some ⟨4194271,31365485,31365485,94771467754651046810288473979072,[(37,21697886509386892213742246130215),(61,85119641923893259356547862563745),(24571,49488411430846104710019226044784),(131071,21697886509386892213742246130215),(1048447,32813213826438095342263347524862),(1048573,43915541128309674296316692910954),(1685503,33647960897217849102915945889117)]⟩ else 
  if s.den=2104082195050934520183545196294581038131516762670849975134520778635 then some ⟨4194271,28742125,28742125,88607584303306746865632680047221,[(37,23678302625219148790381685935314),(61,85119641923893259356547862563745),(823,31963813558715879881775364275684),(24571,55652294882190404654675019976634),(131071,23678302625219148790381685935314),(1048573,44979826362132892075460001669004),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=3546436852004935286572925978990105223513785898032005645639160175951628405 then some ⟨6291437,100201441,100201441,52617770580374154966000011832660,[(37,13941754565978665249981165476858),(61,85119641923893259356547862563745),(24571,19512153722933683960650802406896),(131071,10141282475904666512092000695347),(1048573,6791965535125157800143305472659),(1685503,19945770461391165965634992657426),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=7093693975656169355970720880285645298034945174753598944409946521042710535 then some ⟨4717631,77155509,77155509,85892184091410725219512424320618,[(37,20794211816120416853178022369313),(61,85119641923893259356547862563745),(24571,26644706856256226058453084327503),(1048447,22294011016570753241758728378859),(1048573,35754333221237374575885122509343),(1685503,27661199387519894542909223824370),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=8825090932318478180904758294007668705384914943684228596057441600726200085 then some ⟨4717631,34684123,34684123,66777325682016299223031626570274,[(37,19656306837626308566248443938110),(61,85119641923893259356547862563745),(823,29970071834840420253861181890630),(24571,27195698213976549106057145533105),(1048573,41430381750627476032076647347743),(2096893,27046557375925016624867351931841),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=14874717241695591929349512818824807625932390292324598351340605990348812421867755 then some ⟨7995391,142864421,142864421,52955813096205457130827037868431,[(37,12589584502653456590673061333774),(61,21279906488690295119593243647405),(24571,19174111207102381795823776371125),(1048573,4763710440137344811181149258034),(1685503,18593600398065957306326888514343),(2096893,27046557375925016624867351931841),(4194271,20282570392060316055143472046468)]⟩ else none
private def state128 : State := ⟨524287,[37,61,823,8191,24571,131071,524287],1,1824614410173775608139435070476695637441873182720,912727801657403790407791708235811047149755656845⟩
private def pick128 (s : State) : Option Offer :=
  if s.den=912727801657403790407791708235811047149755656845 then some ⟨1048573,10593101,10593101,112115078791935444778818419004128,[(37,87302793198120766688929546979898),(61,85119641923893259356547862563745),(823,403775690471964392167288567360666),(8191,64246034644801076372891112325233),(24571,72129939592748575760153850011928),(131071,162260592151167408613834878265715),(524287,104231173843987945391555681317433)]⟩ else 
  if s.den=889390264496825632890854882047929594485183554455130195 then some ⟨1048573,78550969,78550969,123955645407123146896407202472035,[(61,85119641923893259356547862563745),(8191,8663989031655063694080581168433),(24571,72129939592748575760153850011928),(131071,162260592151167408613834878265715),(524287,92390607228800243273966897849526),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=956946725464300031841677993124711384951019869152169715 then some ⟨2096893,14173065,14173065,121747738279922978010682880151775,[(37,87302793198120766688929546979898),(61,85119641923893259356547862563745),(823,87302793198120766688929546979898),(24571,69092478964360332652996054571994),(131071,162260592151167408613834878265715),(524287,94598514356000412159691220169785),(1048447,54093097553990739230635576349738)]⟩ else 
  if s.den=957061729167308864719269374879949097142960738364932185 then some ⟨1048573,85034929,85034929,95374593100613924718520031646476,[(37,84073642814791037136638673381782),(61,85119641923893259356547862563745),(823,403775690471964392167288567360666),(8191,8003355113542541170661166952507),(24571,48885286084883226801787668377379),(131071,162260592151167408613834878265715),(1048573,35243504660035904300294927608566)]⟩ else 
  if s.den=932590617814229944357262376233643678678112375245679233961735 then some ⟨1948861,20043065,20043065,81668217122067224197356239668652,[(61,85119641923893259356547862563745),(8191,33955122823873341074668430944247),(24571,62591662063429927322951460355204),(131071,162260592151167408613834878265715),(974431,33955122823873341074668430944247),(1048573,53031677882510637949073210257695)]⟩ else 
  if s.den=1612936576610254096569243782445680413469098842515589511141645 then some ⟨2096893,17945573,17945573,127997964049015848306116791529427,[(37,37923822986419933591797220120168),(61,85119641923893259356547862563745),(24571,64045302308963172940734671897143),(131071,162260592151167408613834878265715),(524287,88348288586907541864257308792133),(1048447,54093097553990739230635576349738),(1685503,37923822986419933591797220120168)]⟩ else 
  if s.den=2006614889999012486668591692037255430124098906486100610195495 then some ⟨2096893,34109897,34109897,130071770636318341389578747550457,[(37,82228491897041841300580260903494),(61,85119641923893259356547862563745),(823,92377094499199692077278833056302),(24571,59897689134358186773810759855082),(131071,162260592151167408613834878265715),(524287,86274481999605048780795352771103),(2096893,27046557375925016624867351931841)]⟩ else 
  if s.den=3382155416938005543317371302703870139240459079179042036786337408985 then some ⟨3145721,22830177,22830177,76493492760431817042391320067116,[(37,32254385957833498947812848288561),(61,87564152389220636826338476733685),(24571,70210896890392711947706994126680),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1685503,33647960897217849102915945889117),(2096893,29809875492506121478022234118621)]⟩ else 
  if s.den=6150815852048247646662042767362469247515928498910556532789312373070376335 then some ⟨4194271,86647721,86647721,7854387005076301163497989922477,[(61,85119641923893259356547862563745),(24571,7854387005076301163497989922477),(524287,40564901414425672137713545389419),(730823,58201921861186006161782806714926),(2096893,7854387005076301163497989922477),(4194271,20282570392060316055143472046468)]⟩ else none
private def state129 : State := ⟨7995391,[131071,786271,786431,1948861,2096893,7995391],0,71834145304791033169202776667908920097546893587756306338033529190473031206701482639360,35933497252495624119297721544729178584725103529621587006225448376427180615039946541685⟩
private def state130 : State := ⟨1948861,[61,131071,786271,786431,1048447,1948861],0,4284643478584731519337985253290080177175380148744071817674474891058872320,2143302696687588417303824684347061466923236514909819349162109902999347495⟩
private def state131 : State := ⟨786271,[37,61,823,8191,131071,786271],1,2736364787132558622289676459758477081761734983680,1368814029981610331150161637092431030816109363885⟩
private def pick131 (s : State) : Option Offer :=
  if s.den=1368814029981610331150161637092431030816109363885 then some ⟨974431,48962221,48962221,55572506095145140459453038350477,[(37,77428719201692512714210657664347),(61,95308197236591887818474557237517),(823,413964245784663020629215262034438),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(786271,13899792941212305849580418642846)]⟩ else 
  if s.den=1048953325891687405303356334935638572085520532403616290241485 then some ⟨1048447,30277697,30277697,22477427323546996554155001117276,[(61,85119641923893259356547862563745),(8191,22477427323546996554155001117276),(131071,162260592151167408613834878265715),(786271,22477427323546996554155001117276),(786431,22477427323546996554155001117276),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=2725353777620145209565524101093498942594120164273559090577698365145 then some ⟨2096893,16680369,16680369,54093097553990739230635576349738,[(61,85119641923893259356547862563745),(131071,162260592151167408613834878265715),(786271,40800340438624404947321561942877),(1048447,54093097553990739230635576349738),(1948861,174605855177354178064804350970192)]⟩ else 
  if s.den=22274599536564592750773382008640180508724655377843247684735203853899032968068685 then some ⟨4194271,27004951,27004951,27046557375925016624867351931841,[(61,85119641923893259356547862563745),(131071,25201480048672442580130925431546),(786271,25201480048672442580130925431546),(2096893,27046557375925016624867351931841),(3897721,87302927588677089032402175485096)]⟩ else 
  if s.den=93425706872826311001379023730761258542509069036281976309902008203496950906014411503635 then some ⟨4194271,33807063,33807063,27046557375925016624867351931841,[(61,85119641923893259356547862563745),(786271,20130844665266454140862494173586),(2096893,27046557375925016624867351931841),(3897721,87302927588677089032402175485096),(4194271,20282570392060316055143472046468)]⟩ else none
private def state132 : State := ⟨131071,[37,61,823,8191,24571,131071],1,3480175800654936996725912228539840006717440,1740893445111940197654703832511221997016435⟩
private def pick132 (s : State) : Option Offer :=
  if s.den=1740893445111940197654703832511221997016435 then some ⟨786431,12668509,12668509,73403165302013182967871375907292,[(37,190338648863154239786570428802318),(61,86392867633157866564265388459109),(823,508084771846262472472646975078450),(8191,649117583396643152748686355676436),(24571,72129939592748575760153850011928),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=1369092572932828241581786389705632826335631993485 then some ⟨974431,48959341,48959341,13900610587096687574425260643593,[(37,87302793198120766688929546979898),(61,85119641923893259356547862563745),(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(24571,13900610587096687574425260643593),(131071,162260592151167408613834878265715),(786431,13900610587096687574425260643593)]⟩ else 
  if s.den=2725908365802106929167964587714746527499089391456405424035873004345 then some ⟨2096893,16678121,16678121,40805839809045451038923942023418,[(61,85119641923893259356547862563745),(24571,40805839809045451038923942023418),(131071,162260592151167408613834878265715),(786431,40805839809045451038923942023418),(1048447,40805839809045451038923942023418),(1948861,174605855177354178064804350970192)]⟩ else 
  if s.den=5715938170891877405023800768226937990287148051319196338822853851700000085 then some ⟨2096893,133168129,133168129,5110567663242283196204920885114,[(61,85119641923893259356547862563745),(24571,7094745444750553785009829690844),(131071,162260592151167408613834878265715),(786431,5110567663242283196204920885114),(1948861,174605855177354178064804350970192),(2096893,5110567663242283196204920885114)]⟩ else none
private def state133 : State := ⟨499711,[37,823,24571,196583,499711],0,2608309978459559888026648156353239398794563420160,1304759432475539689342061069659218156134318884805⟩
private def state134 : State := ⟨524287,[37,823,24571,374783,524221,524287],0,716876532169062431389702186503927425461064106111462549749760,358603242049296277113353305301211435491655108752557652129735⟩
private def state135 : State := ⟨524287,[37,823,24571,499711,524221,524287],1,955835376225416575186269582005236567281418808148616732999680,478137975008727428759017600972759350453383600776580946583495⟩
private def pick135 (s : State) : Option Offer :=
  if s.den=465912465125729277133078279933486866621641035488324548360301616345 then some ⟨1048573,12051301,12051301,116001944107101372904211263311670,[(24571,72129939592748575760153850011928),(499711,56472304014469220122105423710149),(524221,56472304014469220122105423710149),(524287,100344308528822017266162837009891),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=488543231294281325311263291224696124194054005505098936647806546755725685 then some ⟨1048573,112832269,112832269,88649085375610542366245913134417,[(24571,55610793809886609154061786889438),(499711,10639974203868356764326386018562),(524221,6031649809700068399109737081185),(974431,349211710354708356129608701940384),(1048573,39069941375424001611293863326164)]⟩ else 
  if s.den=713932992929612587166369314618523008964907297439256992728547517471960073025195 then some ⟨3145721,73531673,73531673,9255395750915077465009523377274,[(499711,10639974203868356764326386018562),(524221,9255395750915077465009523377274),(524287,40564901414425672137713545389419),(786271,9255395750915077465009523377274),(1948861,174605855177354178064804350970192)]⟩ else none
private def state136 : State := ⟨499711,[37,823,24571,262111,499711],1,3477746637946079850702197541804319198392751226880,1739681455698591350794000340972756190120826608685⟩
private def pick136 (s : State) : Option Offer :=
  if s.den=1739681455698591350794000340972756190120826608685 then some ⟨524287,25612057,25612057,865385010543693560681496401286239,[(37,189206287760578354547806248601056),(823,509217132948838357711411155279712),(24571,865561109850149346823291254738877),(262111,26572045105236058428526424678172),(499711,26572045105236058428526424678172)]⟩ else 
  if s.den=912092371363847363533734056767583424649877820187632595 then some ⟨786431,12882145,12882145,117823056777258309684659339259310,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(24571,72129939592748575760153850011928),(262111,52830078674155346561209271814868),(499711,52830078674155346561209271814868),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=717297715704041845951198007997787400230828064007980089318445 then some ⟨786431,50028109,50028109,13603646978579120928331494897470,[(37,191960288409483591958002851572386),(823,506463132299933120301214552308382),(24571,13603646978579120928331494897470),(262111,17543753745367315198626134187014),(499711,13603646978579120928331494897470),(524287,649039583206376793321535588270083),(786431,13603646978579120928331494897470)]⟩ else none
private def state137 : State := ⟨524287,[37,61,823,24571,524221,524287],1,1912772509416256914355207763682354170565083104165232640,956828997177823639581713432309393530367319512231231545⟩
private def pick137 (s : State) : Option Offer :=
  if s.den=956828997177823639581713432309393530367319512231231545 then some ⟨786431,12670045,12670045,117380861832931420987514519073118,[(37,190975261717786543390429191750000),(61,85119641923893259356547862563745),(823,507448158991630168868788212130768),(24571,72129939592748575760153850011928),(524221,53714468562809123955498912187253),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=752326892440004570917553402135339160515442680201562658118695 then some ⟨974431,16323285,16323285,108173126317961695085187050160780,[(37,87302793198120766688929546979898),(61,85119641923893259356547862563745),(823,403775690471964392167288567360666),(524221,41692878231426880491687133739535),(524287,649039583206376793321535588270083),(786271,41692878231426880491687133739535)]⟩ else 
  if s.den=768699058081542875649750154098134814455121133940416852975034572631323285 then some ⟨1048573,13163477,13163477,54086597546400927143401698345461,[(61,85119641923893259356547862563745),(524221,51700985525471494114112040068406),(786271,51700985525471494114112040068406),(974431,349211710354708356129608701940384),(1048573,54086597546400927143401698345461)]⟩ else none
private def state138 : State := ⟨262111,[37,61,823,24571,262111],1,6959501949014792221724108169914509154058240,3481375146231704626862327107013366105850835⟩
private def pick138 (s : State) : Option Offer :=
  if s.den=1825239731292381723703768891954716675538216729645 then some ⟨786271,28457473,28457473,865385010543693560681496401286239,[(37,188542063970441047166108443377785),(61,85119641923893259356547862563745),(823,509881356738975665093108960502984),(24571,64278668126493837739775528688201),(262111,23915149944686828901735203785085),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=684068822212952699554869616633464579808239480586542035 then some ⟨786271,13002625,13002625,52340564604599219536574285181918,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(24571,52340564604599219536574285181918),(262111,52340564604599219536574285181918),(374783,113493168184691757682156170900208),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1435133068762992270278286070446127035192109206234703795 then some ⟨786431,5697595,5697595,119447720282308048734027114047864,[(37,207047725259880184412977975283983),(61,119447720282308048734027114047864),(823,491375695449536527846239428596785),(262111,119447720282308048734027114047864),(524287,649039583206376793321535588270083),(786271,119447720282308048734027114047864)]⟩ else none
private def state139 : State := ⟨24571,[37,61,823,8191,24571],1,26551634221305366491133973911589355520,13282064263734466034856709970254457485⟩
private def pick139 (s : State) : Option Offer :=
  if s.den=13282064263734466034856709970254457485 then some ⟨524287,2403715,2403715,865385010543693560681496401286239,[(37,288889053554517617628653966493419),(61,283130376871582915165379096466735),(823,409534367154899094630563437387350),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877)]⟩ else 
  if s.den=6637193615295013756744281395945825204286835 then some ⟨524287,2828955,2828955,865385010543693560681496401286239,[(37,267609400562357629427193390594984),(823,430814020147059082832024013285785),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(499711,240571070887262938762457944669865)]⟩ else 
  if s.den=6963613626640551994016919900174798751438195 then some ⟨786271,3156399,3156399,865385010543693560681496401286239,[(37,255131010831590238213323680327923),(61,215614291425728156334718524135744),(823,443292409877826474045893723552845),(8191,649117583396643152748686355676436),(24571,215614291425728156334718524135744),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1368928057565879632639828164736062462953974687685 then some ⟨786271,5064449,5064449,134380805067219933881602759720463,[(37,214514267652336126986765798120283),(61,134380805067219933881602759720463),(823,483909153057080585272451605760486),(24571,134380805067219933881602759720463),(196583,216373353300063944699770139840366),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2200717778040840287221161212972141824215764204045 then some ⟨524287,7765865,7765865,87635406209337520923522262473471,[(37,87635406209337520923522262473471),(61,87635406209337520923522262473471),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(316031,87635406209337520923522262473471),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2609844005833225997973643290947211600460261036685 then some ⟨786271,3662491,3662491,185820179173649007445137534771700,[(37,240233954705550663768533185645901),(823,458189466003866048490684218234867),(8191,649117583396643152748686355676436),(24571,185820179173649007445137534771700),(374783,185820179173649007445137534771700),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3479794328982176877482189060236248858879931861645 then some ⟨786271,22968289,22968289,865385010543693560681496401286239,[(37,189970932468590559154334280017747),(823,508452488240826153104883123863021),(8191,649117583396643152748686355676436),(24571,67612694622176032378969147514781),(499711,29630623937284876854638550344936),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=5475287449832293456887677626830339189092061020845 then some ⟨786271,7105081,7105081,865385010543693560681496401286239,[(37,195216685330197143059863148961611),(61,95785640422941966027797461403120),(823,503206735379219569199354254919157),(8191,649117583396643152748686355676436),(524287,649039583206376793321535588270083),(786271,95785640422941966027797461403120)]⟩ else 
  if s.den=1076348432750381744635350330915188568809284631660772635 then some ⟨786271,38044381,38044381,17888705663048557076713883578854,[(37,190975261717786543390429191750000),(61,85119641923893259356547862563745),(823,507448158991630168868788212130768),(196583,216373353300063944699770139840366),(524287,649039583206376793321535588270083),(786271,17888705663048557076713883578854)]⟩ else 
  if s.den=2052044656310496438652734484016355012305489905575351635 then some ⟨786271,8572869,8572869,79385878151395632772033401520954,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(8191,649117583396643152748686355676436),(374783,113493168184691757682156170900208),(524287,649039583206376793321535588270083),(786271,79385878151395632772033401520954)]⟩ else 
  if s.den=2736061366843145195634798274581015626520382904787475795 then some ⟨786431,4426707,4426707,153740632447974742156358940147504,[(37,224194181342713531124143888333803),(823,474229239366703181135073515546965),(8191,649117583396643152748686355676436),(499711,153740632447974742156358940147504),(524287,649039583206376793321535588270083),(786271,153740632447974742156358940147504)]⟩ else 
  if s.den=2151723476787821519348270041877022700180051248194919376937645 then some ⟨786431,10494249,10494249,64851208870866026423305680555468,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(8191,649117583396643152748686355676436),(499711,64851208870866026423305680555468),(524287,649039583206376793321535588270083),(786271,64851208870866026423305680555468),(786431,64851208870866026423305680555468)]⟩ else none
private def state140 : State := ⟨524287,[6143,8191,31231,60901,524287],1,1077586193652931977851661118726420503456770949120,539041433661230244677892590835907125201877493395⟩
private def state141 : State := ⟨60901,[6143,8191,31231,60901],1,2055332553201545673087427365734902388490240,1028141902548089585814434824506247771167085⟩
private def pick141 (s : State) : Option Offer :=
  if s.den=1028141902548089585814434824506247771167085 then some ⟨786431,10051241,10051241,258909710430678819501634400935830,[(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(31231,67709523017294772548658341279802),(60901,206713230276204989668417236808771)]⟩ else none
private def state142 : State := ⟨262111,[37,823,6143,31231,131071,262111],1,1159437589860584654767719447438587940470186311680,579989986849444443916515421153230628489108005385⟩
private def pick142 (s : State) : Option Offer :=
  if s.den=579989986849444443916515421153230628489108005385 then some ⟨524287,3413367,3413367,865385010543693560681496401286239,[(37,247014981521075647652592890215094),(823,451408439188341064606624513665674),(6143,432762391750938840960004740452178),(31231,199382232804698975213256943910086),(131071,199382232804698975213256943910086),(262111,199382232804698975213256943910086)]⟩ else 
  if s.den=304042930896202615834359630592367713297188687690930085 then some ⟨524287,4167053,4167053,865385010543693560681496401286239,[(37,228984061646329351909224762544554),(823,469439359063087360349992641336215),(6143,432762391750938840960004740452178),(31231,163320393055206383726520688569005),(131071,163320393055206383726520688569005),(524221,163320393055206383726520688569005)]⟩ else 
  if s.den=304081210235334679167658120610163826518668968819285495 then some ⟨524287,27779569,27779569,872492502544043313815959928975199,[(37,189172385327393436435631089372014),(823,509251035382023275823586314508754),(6143,432762391750938840960004740452178),(31231,35481612104471281666013349191385),(131071,162260592151167408613834878265715),(262111,24498750640871243428101754021581),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=113960819241106613046342401519191707428228088113372444246645 then some ⟨524287,36173821,36173821,18813736426734597014972491152194,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(6143,432762391750938840960004740452178),(131071,162260592151167408613834878265715),(262111,18813736426734597014972491152194),(374771,18813736426734597014972491152194),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=159405756110777380847948907644380691301443165503414661474395 then some ⟨786431,35651329,35651329,186749695900213776254878568944108,[(37,188496224400318373472453776040873),(823,509927196309098338786763627839896),(6143,432762391750938840960004740452178),(31231,28374120104121528531549821502425),(131071,162260592151167408613834878265715),(524221,19089463224270739722683247372449),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=119481468652540410372914168082492036500157614600925935605502451485 then some ⟨974431,40016821,40016821,17006966491463100652766725644287,[(37,87302793198120766688929546979898),(823,403775690471964392167288567360666),(6143,432762391750938840960004740452178),(131071,162260592151167408613834878265715),(524221,17006966491463100652766725644287),(524287,649039583206376793321535588270083),(749543,17006966491463100652766725644287)]⟩ else 
  if s.den=125361628183954766397633307387677951440885250090015895637969934245 then some ⟨974431,43953565,43953565,15483720918698561241317950315601,[(37,87302793198120766688929546979898),(823,403775690471964392167288567360666),(6143,432762391750938840960004740452178),(31231,15483720918698561241317950315601),(131071,162260592151167408613834878265715),(524221,15483720918698561241317950315601),(524287,649039583206376793321535588270083),(786431,15483720918698561241317950315601)]⟩ else 
  if s.den=58213145825326635919587564335544386398681839498314827850076682073392895 then some ⟨1048573,63212929,63212929,10766226855931275181486199047406,[(6143,432762391750938840960004740452178),(131071,162260592151167408613834878265715),(374771,10766226855931275181486199047406),(524221,10766226855931275181486199047406),(524287,40564901414425672137713545389419),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=122156256712919226975612221351082413900493255130464279202402680996289595 then some ⟨1048573,8118945,8118945,83824281829951665755433644994952,[(6143,432762391750938840960004740452178),(31231,83824281829951665755433644994952),(131071,162260592151167408613834878265715),(524221,83824281829951665755433644994952),(524287,83824281829951665755433644994952),(786431,83824281829951665755433644994952),(974431,349211710354708356129608701940384)]⟩ else 
  if s.den=61040732957500226606109691098014783879225012488266473983238456751743808088835 then some ⟨1572607,30714897,30714897,22157480581552232681319075068477,[(6143,27047617235871534684335614133289),(131071,162260592151167408613834878265715),(374771,22157480581552232681319075068477),(524221,22157480581552232681319075068477),(974431,349211710354708356129608701940384),(1048573,22157480581552232681319075068477)]⟩ else 
  if s.den=122081628789750520587300714822329623031627189765197194310174753620403684240055 then some ⟨1048573,18725373,18725373,36344522154078155181568303865752,[(6143,432762391750938840960004740452178),(131071,162260592151167408613834878265715),(524221,36344522154078155181568303865752),(749543,36344522154078155181568303865752),(974431,349211710354708356129608701940384),(1048573,36344522154078155181568303865752)]⟩ else 
  if s.den=128089752570235852587498633778768539990881914011916320636100986420322369497935 then some ⟨1048573,20687269,20687269,32897756288753093843694361728634,[(6143,432762391750938840960004740452178),(31231,32897756288753093843694361728634),(131071,162260592151167408613834878265715),(524221,32897756288753093843694361728634),(786431,32897756288753093843694361728634),(974431,349211710354708356129608701940384),(1048573,32897756288753093843694361728634)]⟩ else none
private def state143 : State := ⟨31231,[37,823,6143,8191,31231],1,33748194693138906326350979700747141120,16882184242427703745659920600749540585⟩
private def pick143 (s : State) : Option Offer :=
  if s.den=4425006193966967856478667448583062832274935 then some ⟨374771,3521113,524286,865385010543693560681496401286239,[(37,243964434995619762569761469769551),(823,454458985713796949689455934111218),(6143,432762391750938840960004740452178),(31231,193281139753787205047594103018999),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=1160123803408993438534277922750910211775427085545 then some ⟨524287,3211673,3211673,865385010543693560681496401286239,[(37,253275612672396307493532899681344),(823,445147808037020404765684504199424),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(31231,211903495107340294895136962842586),(131071,211903495107340294895136962842586),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=228060617645550157127383956888142182161448782757692735 then some ⟨524287,9772353,9772353,69641849188407022027013270484963,[(37,190975261717786543390429191750000),(823,507448158991630168868788212130768),(6143,432762391750938840960004740452178),(31231,69641849188407022027013270484963),(131071,162260592151167408613834878265715),(196583,216373353300063944699770139840366),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=366635085715147605373426386204892905137599997271871895 then some ⟨524287,3874983,3874983,175630379240857812002465356586994,[(37,175630379240857812002465356586994),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(31231,175630379240857812002465356586994),(131071,175630379240857812002465356586994),(316031,175630379240857812002465356586994),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=434780757927391879952929871387281370977288584276785195 then some ⟨524287,3678609,3678609,185005999235547166585725532358437,[(37,239826864736499743338827184439270),(823,458596555972916968920390219441499),(6143,432762391750938840960004740452178),(8191,649117583396643152748686355676436),(131071,185005999235547166585725532358437),(374771,185005999235547166585725532358437),(524287,649039583206376793321535588270083)]⟩ else none
private def state144 : State := ⟨131071,[61,8191,36857,60901,131071],0,317924499917230459461902259813800004133658296320,159035385016279149589186178256908587887381872645⟩
private def pick144 (s : State) : Option Offer :=
  if s.den=52758902071044081394148491700791709524788275792370867854006758319011792565 then some ⟨67108351,1401013621,1401013621,485765965184628941538855470460,[(60901,5456511457527026460438885122452),(589711,2254032915427611065069013098291),(1048447,485765965184628941538855470460),(7995391,2659988498224531496395127078736),(67108351,1267660295320767004035539524237)]⟩ else none
private def state145 : State := ⟨262111,[61,36857,60901,262111],0,635771381548348313831162453646200154750682398720,318033156090988427478017092790140968480819937445⟩
private def state146 : State := ⟨524287,[823,8191,36857,72223,131071,524287],0,197671426740586154283393837795163298577902773123153920,98881251446179123924362087934030949665746012004342145⟩
private def state147 : State := ⟨72223,[823,8191,36857,72223],0,2876497844999338184183490197685944419614720,1438925311359813369640210322870231693056385⟩
private def pick147 (s : State) : Option Offer :=
  if s.den=754409834716902472128556949546665163657452922495 then some ⟨524287,2516733,2516733,270415945530128514596800381631082,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(36857,1154066802058430291035846797347063),(72223,270415945530128514596800381631082),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=197739116187482023872088190602625952711418642968086945 then some ⟨524287,22980949,22980949,29614300690623216949254324304168,[(823,403775690471964392167288567360666),(36857,1154066802058430291035846797347063),(72223,29614300690623216949254324304168),(262111,29614300690623216949254324304168),(524287,649039583206376793321535588270083)]⟩ else none
private def state148 : State := ⟨36857,[37,61,823,8191,36857],0,39827451331958049736700960867384033280,19923366674879378724785876007230822495⟩
private def pick148 (s : State) : Option Offer :=
  if s.den=19923366674879378724785876007230822495 then some ⟨131071,1041727,524286,653304305102850292760722545219176,[(37,653304305102850292760722545219176),(61,1361919380924690174154508044392821),(823,653304305102850292760722545219176),(8191,2596485192636209709384415760037910),(36857,1154066802058430291035846797347063)]⟩ else 
  if s.den=2611375593443115048836409554143751135242145 then some ⟨499711,1662405,524286,409385639385033687294461466888957,[(37,409385639385033687294461466888957),(61,409385639385033687294461466888957),(823,409385639385033687294461466888957),(8191,649117583396643152748686355676436),(36857,1154066802058430291035846797347063),(131071,409385639385033687294461466888957)]⟩ else 
  if s.den=636145180123978198843875867581538500642489794565 then some ⟨524287,6548549,6548549,103926035193731760566615476934438,[(61,103926035193731760566615476934438),(8191,649117583396643152748686355676436),(36857,1154066802058430291035846797347063),(60901,103926035193731760566615476934438),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=684470268172968328565560144646172753809453868095 then some ⟨524221,4146653,524286,164123869019635095323083270981087,[(37,229385799628543707707506053750595),(61,164123869019635095323083270981087),(823,469037621080873004551711350130174),(36857,1154066802058430291035846797347063),(131071,164123869019635095323083270981087),(262111,164123869019635095323083270981087)]⟩ else 
  if s.den=1304933109175052464169091054710728023542987520095 then some ⟨499711,3710549,524286,183413487826700827000734720081459,[(37,239030609032076573546331778300781),(823,459392811677340138712885625579988),(8191,649117583396643152748686355676436),(36857,1154066802058430291035846797347063),(131071,183413487826700827000734720081459),(499711,183413487826700827000734720081459)]⟩ else 
  if s.den=179325721533252028337009185398734272083595962397460616676415 then some ⟨524287,3123457,3123457,217888299356090679950692202538257,[(37,256268014796771500021310519529180),(823,442155405912645212237906884351589),(36857,1154066802058430291035846797347063),(131071,217888299356090679950692202538257),(262111,217888299356090679950692202538257),(499711,217888299356090679950692202538257),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=188121352277382149976396941790174478540465907302339155901565 then some ⟨524287,3098307,3098307,219656971966263164665977004494241,[(37,257152351101857742378952920507172),(61,219656971966263164665977004494241),(823,441271069607558969880264483373597),(36857,1154066802058430291035846797347063),(131071,219656971966263164665977004494241),(524221,219656971966263164665977004494241),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=94006309067882911546855292178909878845934759003959201934726947715 then some ⟨524287,7485869,7485869,90913257210602660416145301883260,[(37,192780493724027490254037069201681),(823,505642926985389222005180334679087),(36857,1154066802058430291035846797347063),(131071,162260592151167408613834878265715),(499711,90913257210602660416145301883260),(524221,90913257210602660416145301883260),(524287,649039583206376793321535588270083)]⟩ else none
private def state149 : State := ⟨39503,[37,61,6143,8191,39503],0,42686625357254077725287176680914288640,21353684612360205599077962392859950105⟩
private def state150 : State := ⟨8191,[37,61,823,6143,8191],1,1080564635410441416699250118492160,540558555359345001622103698272535⟩
private def pick150 (s : State) : Option Offer :=
  if s.den=4314930271489246265002202519383253870021485 then some ⟨131071,1068073,524286,865444440095649442427159967548951,[(61,1361919380924690174154508044392821),(6143,637189343651489108821914995382841),(8191,2596544622188165591130079326300622),(60901,637189343651489108821914995382841),(131071,637189343651489108821914995382841)]⟩ else 
  if s.den=5117111525225658576989771474317609632921655 then some ⟨131071,983573,524286,1166769733471641617835455194989313,[(823,986711688677764852837421477679537),(6143,691931085788118347013133966531754),(8191,2596485192636209709384415760037910),(72223,698535205826419898342805249087045),(131071,691931085788118347013133966531754)]⟩ else none
private def state151 : State := ⟨6143,[37,61,823,6143],1,131904862721001149499420180480,65994207710822244124295409385⟩
private def state152 : State := ⟨113647,[61,823,16381,113647],1,2326115175202627175473524988100533718876160,1163596565898345922048775249978593257106645⟩
private def state153 : State := ⟨131071,[61,823,7103,16381,131071],1,2682744687492597750454613079335431821066240,1341995525520797718803444180576206998884485⟩
private def state154 : State := ⟨262111,[61,19751,113647,131071,262111],0,96354543999337977809371011355690647190748606905712640,48199548462248698917936383568478558975759801846522895⟩
private def state155 : State := ⟨19751,[61,7103,8191,19751],0,24678205284662513684931649018653573120,12345057969573158305608354637303873985⟩
private def pick155 (s : State) : Option Offer :=
  if s.den=96411049763752698702412766850559183894320265958727215 then some ⟨524287,9086565,9086565,74897910689229310187815661348765,[(61,85119641923893259356547862563745),(8191,649117583396643152748686355676436),(19751,538395058028701857129436067901366),(113647,74897910689229310187815661348765),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state156 : State := ⟨262111,[823,28411,31231,262111],1,290596916607713807777556529713423476431760916480,145365619158095166098202952062944523343887653485⟩
private def state157 : State := ⟨31231,[823,8191,28411,31231],1,1108674599437316138816828415766632113111040,554595645196482276967402940215956306083635⟩
private def pick157 (s : State) : Option Offer :=
  if s.den=554595645196482276967402940215956306083635 then some ⟨524287,6369169,6369169,865385010543693560681496401286239,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(28411,748572550010313949212725309204792),(31231,106852987233009035704147466469101)]⟩ else 
  if s.den=290767287033128103544408785317003083847670743245 then some ⟨909151,27886621,27886621,288374755384606104711748542720662,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(28411,210673245344189068898455570762206),(31231,28374120104121528531549821502425),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=217942584624671938114986794172862442476434671904087035 then some ⟨909151,30265429,30265429,22486538480649883632138477695576,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(28411,22486538480649883632138477695576),(524287,649039583206376793321535588270083),(749543,22486538480649883632138477695576)]⟩ else 
  if s.den=228668408308749967598532945445636052233407550280908595 then some ⟨909151,34203469,34203469,19897535359406875569456104433838,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(28411,19897535359406875569456104433838),(31231,19897535359406875569456104433838),(524287,649039583206376793321535588270083),(786431,19897535359406875569456104433838)]⟩ else 
  if s.den=264351369773455448465502791579738670683193703891934995 then some ⟨909151,33188689,33188689,106681695107216607661512762742284,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(31231,28374120104121528531549821502425),(524287,649039583206376793321535588270083),(909151,20505923986388161548856274945466)]⟩ else none
private def state158 : State := ⟨262111,[61,28411,39503,131071,262111],0,48177271999668988904685505677845323595374303452856320,24099748130501691490602944456026271671208805865269155⟩
private def state159 : State := ⟨39503,[61,8191,28411,39503],0,1402314337095662677632556023835970638970880,701488641804509602223538098278983124434755⟩
private def state160 : State := ⟨262111,[61,823,56821,131071,262111],1,69297512899078353775365527633316296510134636259573760,34665007430403681041631013010046547923695809383349585⟩
private def state161 : State := ⟨56821,[61,823,8191,56821],1,2017069290766751333243142425739356106915840,1009019216666431413005180828856291930068785⟩
private def pick161 (s : State) : Option Offer :=
  if s.den=34649266799360139213241956228131729436434011443216070002895 then some ⟨524287,3083677,3083677,865385010543693560681496401286239,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(56821,220699098460012811629346787897545),(131071,220699098460012811629346787897545),(499711,220699098460012811629346787897545),(524287,649039583206376793321535588270083)]⟩ else none
private def state162 : State := ⟨31231,[823,7103,8191,31231],1,39021350113941860439843320278988881920,19520454936344453801957091979020671785⟩
private def pick162 (s : State) : Option Offer :=
  if s.den=290773298942839398909290712062190782634167087545 then some ⟨131071,1161085,524286,1307466116469830261384753887887386,[(823,846015305679576209288122784781464),(8191,2596485192636209709384415760037910),(31231,768356776087049218643114074326497),(113647,586145487920244363613989686253407),(131071,586145487920244363613989686253407)]⟩ else none
private def state163 : State := ⟨7103,[61,823,7103],1,152514997521157579108704583680,76307481258338010746356876585⟩
private def pick163 (s : State) : Option Offer :=
  if s.den=2327540130368804345822883377959258717130035 then some ⟨131071,964399,524286,1252150057697468590615218035591967,[(61,1361919380924690174154508044392821),(823,901331364451937880057658637076884),(8191,2596485192636209709384415760037910),(28411,939694162543970633251255516440632),(131071,705687929831819534162467210006996)]⟩ else none
private def state164 : State := ⟨16381,[61,823,14207,16381],1,40935435294992031104348954457632931840,20478824336922627821849074953717049915⟩
private def state165 : State := ⟨823,[37,61,823],2,21468890416829614176337920,10742993278662256897980695⟩
private def state166 : State := ⟨524287,[61,3547,8191,79103,131071,524287],0,3655503438516999533016937138489419306031550300160,1828587975985372885559883556024329709903762399085⟩
private def state167 : State := ⟨1816063,[61,79103,131071,1048447,1816063],0,13275635634296820005189790470443519818892950990005207040,6640857513564526055880297451876291341526135729257588755⟩
private def state168 : State := ⟨79103,[61,3547,8191,79103],0,53194576154302915281979034458191298560,26609710983742166424669695859942858605⟩
private def state169 : State := ⟨210943,[61,3547,131071,196583,210943],0,3655057210069914938347379406905131046838919495680,1828373392348628353855398393804135884106352140965⟩
private def state170 : State := ⟨499711,[3547,131071,210943,262111,499711],1,2435301264744609778228594210911169127570626852033658880,1218212610917697647484014272934540595859012437449619955⟩
private def state171 : State := ⟨524287,[61,3547,131071,210943,524221,524287],1,1339423999587618441613167333174845799232345337313352105328640,670019874636008464301483166672714227419415371711846063256935⟩
private def state172 : State := ⟨262111,[61,3547,131071,210943,262111],1,4873409613426553251129839209206841395785225994240,2437834290055047112198879498219051803660540667405⟩
private def state173 : State := ⟨499711,[3547,8191,131071,210943,499711],1,9291071239564040479751381893660607402830190346240,4647697391249118302871738587600446359973493815405⟩
private def pick173 (s : State) : Option Offer :=
  if s.den=4647697391249118302871738587600446359973493815405 then some ⟨524287,7908345,7908345,865385010543693560681496401286239,[(3547,374747521748639048075863717683393),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(210943,268858494662798156421155991384522),(499711,86056530644765362022869413874020)]⟩ else none
private def state174 : State := ⟨262111,[61,103,3547,131071,262111],1,23102859590348875773332444673500272090152960,11556839004162485184143960682359935165710835⟩
private def state175 : State := ⟨131071,[61,103,3547,8191,131071],1,88141174728165348298942607257585582080,44091392593834235053637431021055717485⟩
private def pick175 (s : State) : Option Offer :=
  if s.den=3485766778590070702583472198228445207970598282245 then some ⟨524287,8895289,8895289,76508445520081126866901032092779,[(3547,374747521748639048075863717683393),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(150791,76508445520081126866901032092779),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4876273130200909100775678760077875453474954827885 then some ⟨786431,8794945,8794945,284254381879980793348063505076351,[(61,85119641923893259356547862563745),(3547,374747521748639048075863717683393),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(210943,253462607445615519494248477692694),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=11551591293220569005170663207014573703471663681645 then some ⟨524287,3294911,3294911,865385010543693560681496401286239,[(103,206550263069890788226677204593246),(3547,374747521748639048075863717683393),(8191,649117583396643152748686355676436),(131071,206550263069890788226677204593246),(499711,206550263069890788226677204593246),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3834852354057031145032117822966803670751762200248428435 then some ⟨786431,10412201,10412201,65362235500628246316676869267462,[(61,85119641923893259356547862563745),(3547,374747521748639048075863717683393),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(210943,65362235500628246316676869267462),(524287,649039583206376793321535588270083),(786431,65362235500628246316676869267462)]⟩ else none
private def state176 : State := ⟨210943,[61,3547,8191,210943],1,141852203078141107418610758555176796160,70959789945305788808504097869662673005⟩
private def state177 : State := ⟨8191,[61,103,3547,8191],1,672463796449015413657704217968640,336393196007005630945345889030035⟩
private def state178 : State := ⟨4194271,[61,16381,56767,79087,1048573,4194271],0,20829573981091637227095960409081104469723497292197819571141093286215680,10419549473413006887082170530025867920887643735312888940210123394483985⟩
private def state179 : State := ⟨2530783,[61,16381,131071,524287,1816543,2530783],0,21773373038895099590521579800126713864477195385741272559429126727925760,10891667477372428044378555807464418674422538052937464806801244649831355⟩
private def state180 : State := ⟨524287,[61,16381,56767,79087,131071,524287],0,4736141961298074544439583416865800261343583683777983938560,2369156678472781608959063070045026228389632895789183148795⟩
private def pick180 (s : State) : Option Offer :=
  if s.den=2484233725816240030051031640546323287381202534436351141881419535 then some ⟨7995391,235376041,235376041,2891393410095961835498580821417,[(61,21279906488690295119593243647405),(16381,20286125313283573620623992977273),(56767,23415507024358169126480265129281),(79087,2891393410095961835498580821417),(131071,10141282475904666512092000695347),(1048573,2891393410095961835498580821417)]⟩ else 
  if s.den=18050779162807056609011396727862323548873567232683352722334180053640635 then some ⟨7995391,73282657,73282657,9286845779102645349318450815226,[(61,21279906488690295119593243647405),(16381,20286125313283573620623992977273),(79087,9286845779102645349318450815226),(524287,40564901414425672137713545389419),(1816543,9286845779102645349318450815226),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=25148100013039235044875728042292197199839966960227241222854104306197435 then some ⟨4194271,324309649,324309649,2098502884327924905270854937972,[(61,85119641923893259356547862563745),(16381,20286125313283573620623992977273),(56767,23415507024358169126480265129281),(524287,40564901414425672137713545389419),(2530783,2100896053105368702645234387916),(4194271,20282570392060316055143472046468)]⟩ else none
private def state181 : State := ⟨16381,[61,887,4943,16381],0,15350788235622011664130857921612349440,7679218684284669559027110096852991115⟩
private def state182 : State := ⟨16381,[61,887,6143,13183,16381],0,251507314452431039105119976187696733224960,125811746813146477646742450446095923047045⟩
private def state183 : State := ⟨262111,[61,13183,24571,56767,262111],0,5613254110364871866566987924154555005182870615490560,2807920481183302440859050358159955811766213435698515⟩
private def state184 : State := ⟨56767,[61,8191,13183,24571,56767],0,21415479300317695742915196267834189221336186880,10712715151913893124893844051413163933471748365⟩
private def pick184 (s : State) : Option Offer :=
  if s.den=5616537288851479284771218816183253479188102535040755 then some ⟨786271,34871665,34871665,19516267257152101195246892136167,[(61,85695577115155805930466428477726),(8191,649117583396643152748686355676436),(13183,20092202448414647769165458050148),(24571,19516267257152101195246892136167),(56767,374648499094365518070459815882890),(524287,649039583206376793321535588270083)]⟩ else none
private def state185 : State := ⟨262111,[6143,13183,31231,56767,131071,262111],0,935155685661930154839780176989888944987120711180925009920,467793815532512940600997213239147499840438580464282019465⟩
private def state186 : State := ⟨13183,[61,887,6143,8191,13183],0,15352662339911551648462945683536609280,7680345938169005411558662502050907945⟩
private def pick186 (s : State) : Option Offer :=
  if s.den=188713780046750631967407896337892859116595 then some ⟨131071,2237437,524286,304171573922249845214300655108295,[(61,1361919380924690174154508044392821),(887,749284623832005477268998107274071),(8191,2596485192636209709384415760037910),(13183,304171573922249845214300655108295),(24571,865561109850149346823291254738877)]⟩ else 
  if s.den=24734903864507652082600120380903954937271223245 then some ⟨499711,3678289,524286,185022094197023922515808087636273,[(61,185022094197023922515808087636273),(887,749284623832005477268998107274071),(8191,649117583396643152748686355676436),(13183,185022094197023922515808087636273),(24571,865561109850149346823291254738877),(131071,185022094197023922515808087636273)]⟩ else 
  if s.den=12360303545036983329848188755661896225658740238982195 then some ⟨499711,12468925,524286,54580866742070942517237790335858,[(887,749284623832005477268998107274071),(8191,649117583396643152748686355676436),(13183,54580866742070942517237790335858),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(499711,54580866742070942517237790335858)]⟩ else 
  if s.den=1028687517452043995627483811326688418533382597432215975648837880154555 then some ⟨1048573,15491809,15491809,43930617388961929941606510567200,[(6143,432762391750938840960004740452178),(13183,43930617388961929941606510567200),(31231,43930617388961929941606510567200),(56767,374648499094365518070459815882890),(131071,162260592151167408613834878265715),(1048447,324558791698321576374343177838218),(1048573,43930617388961929941606510567200)]⟩ else none
private def state187 : State := ⟨24571,[61,103,887,16381,24571],0,468752861857185641147679615813416575303680,234492940221939020121224967754761657072665⟩
private def state188 : State := ⟨6143,[61,103,887,6143],0,142149900602243957227530485760,71126199561967594821688977065⟩
private def state189 : State := ⟨887,[61,103,887],1,23136377051146477413335040,11578414384171837021274455⟩
private def pick190 (s : State) : Option Offer :=
  if s.den=13053454773587189426465 then some ⟨4513,18043,8190,110805069007143752348868318929263501,[(37,47913597144598488237591468238773334),(61,37719045271954604385454149246995313),(103,51628336659222950002029222793471130)]⟩ else 
  if s.den=25467290263268606571033215 then some ⟨7103,26919,8190,25281947094686909875060337117409132,[(37,31483283816280334721735321916794226),(103,57829673380816374848704207592856224),(1951,43609171718690050424628297761344126)]⟩ else 
  if s.den=1281445615438738879908535012551295 then some ⟨8191,42351,42351,23953425800432103580414937873558230,[(37,23953425800432103580414937873558230),(103,51628336659222950002029222793471130),(1951,43609171718690050424628297761344126),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=9102108206461362263990324194151848385 then some ⟨8191,91069,91069,7473066947499993707263165455462742,[(103,51628336659222950002029222793471130),(1951,43609171718690050424628297761344126),(6143,27699012366376757302675995720941654),(7103,23955112067647903094922534842081536),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=9765897035258629003782945330653419195 then some ⟨8191,44837,44837,15178641163366793650930017950878436,[(1951,43609171718690050424628297761344126),(6143,27699012366376757302675995720941654),(7621,44656478598548354785219764754825225),(8191,41548518549565135954013993581412481)]⟩ else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [state1] ⟨checked1,True.intro⟩ (fun _ => none) state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state5] ⟨checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state6] ⟨checked6,True.intro⟩ (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro (fun _ => none) state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ (fun _ => none) state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state4,state7,state8,state10,state11] ⟨checked4,checked7,checked8,checked10,checked11,True.intro⟩ pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state3,state12] ⟨checked3,checked12,True.intro⟩ (fun _ => none) state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16,state17] ⟨checked16,checked17,True.intro⟩ (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state2,state13,state14,state15,state18] ⟨checked2,checked13,checked14,checked15,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state19,state20] ⟨checked19,checked20,True.intro⟩ (fun _ => none) state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro (fun _ => none) state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro (fun _ => none) state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state25,state26] ⟨checked25,checked26,True.intro⟩ pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro (fun _ => none) state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29,True.intro⟩ pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [state30] ⟨checked30,True.intro⟩ (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state27,state28,state31] ⟨checked27,checked28,checked31,True.intro⟩ pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro (fun _ => none) state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [state36] ⟨checked36,True.intro⟩ (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro (fun _ => none) state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state35,state37,state38] ⟨checked35,checked37,checked38,True.intro⟩ pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state40] ⟨checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro (fun _ => none) state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state44,state46] ⟨checked44,checked46,True.intro⟩ (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state43,state47,state48] ⟨checked43,checked47,checked48,True.intro⟩ (fun _ => none) state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state41,state42,state49,state50] ⟨checked41,checked42,checked49,checked50,True.intro⟩ pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state52] ⟨checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53,True.intro⟩ pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state51,state54,state56] ⟨checked51,checked54,checked56,True.intro⟩ pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro (fun _ => none) state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro (fun _ => none) state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro (fun _ => none) state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro (fun _ => none) state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state62] ⟨checked62,True.intro⟩ pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state65] ⟨checked65,True.intro⟩ (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state64,state66] ⟨checked64,checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro (fun _ => none) state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state68] ⟨checked68,True.intro⟩ (fun _ => none) state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state71] ⟨checked71,True.intro⟩ pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state67,state69,state70,state72] ⟨checked67,checked69,checked70,checked72,True.intro⟩ (fun _ => none) state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro (fun _ => none) state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro (fun _ => none) state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro (fun _ => none) state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [state76] ⟨checked76,True.intro⟩ (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro (fun _ => none) state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state74,state75,state77,state78,state79,state80,state81,state82,state83] ⟨checked74,checked75,checked77,checked78,checked79,checked80,checked81,checked82,checked83,True.intro⟩ (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state84,state85,state86,state87] ⟨checked84,checked85,checked86,checked87,True.intro⟩ (fun _ => none) state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro (fun _ => none) state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state89] ⟨checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [] True.intro pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state91,state92] ⟨checked91,checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state94] ⟨checked94,True.intro⟩ (fun _ => none) state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state90,state95] ⟨checked90,checked95,True.intro⟩ (fun _ => none) state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [state88,state96,state97] ⟨checked88,checked96,checked97,True.intro⟩ pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state60,state61,state63,state73,state98] ⟨checked60,checked61,checked63,checked73,checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro (fun _ => none) state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro (fun _ => none) state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state102,state103] ⟨checked102,checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state100,state101,state104] ⟨checked100,checked101,checked104,True.intro⟩ (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state106] ⟨checked106,True.intro⟩ (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state108] ⟨checked108,True.intro⟩ (fun _ => none) state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro (fun _ => none) state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state107,state109,state110] ⟨checked107,checked109,checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro (fun _ => none) state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state112] ⟨checked112,True.intro⟩ (fun _ => none) state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro (fun _ => none) state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [state115] ⟨checked115,True.intro⟩ (fun _ => none) state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state116] ⟨checked116,True.intro⟩ (fun _ => none) state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro (fun _ => none) state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro (fun _ => none) state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state117,state118,state119,state120] ⟨checked117,checked118,checked119,checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro (fun _ => none) state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state114,state121,state122,state123] ⟨checked114,checked121,checked122,checked123,True.intro⟩ pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state111,state113,state124] ⟨checked111,checked113,checked124,True.intro⟩ pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state58,state59,state99,state105,state125,state126,state127] ⟨checked58,checked59,checked99,checked105,checked125,checked126,checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state129] ⟨checked129,True.intro⟩ (fun _ => none) state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state24,state32,state33,state34,state39,state57,state128,state131] ⟨checked24,checked32,checked33,checked34,checked39,checked57,checked128,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro (fun _ => none) state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state135] ⟨checked135,True.intro⟩ pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state134,state136,state137] ⟨checked134,checked136,checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state132,state133,state138] ⟨checked132,checked133,checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro (fun _ => none) state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state140] ⟨checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state141,state142] ⟨checked141,checked142,True.intro⟩ pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro (fun _ => none) state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state146] ⟨checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state144,state145,state147] ⟨checked144,checked145,checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro (fun _ => none) state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state23,state139,state143,state148,state149] ⟨checked23,checked139,checked143,checked148,checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ (fun _ => none) state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro (fun _ => none) state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro (fun _ => none) state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro (fun _ => none) state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state154] ⟨checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro (fun _ => none) state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state156] ⟨checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state158] ⟨checked158,True.intro⟩ (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro (fun _ => none) state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state152,state153,state155,state157,state159,state161,state162] ⟨checked152,checked153,checked155,checked157,checked159,checked161,checked162,True.intro⟩ pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro (fun _ => none) state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state21,state151,state163,state164] ⟨checked21,checked151,checked163,checked164,True.intro⟩ (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro (fun _ => none) state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro (fun _ => none) state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state166,state167] ⟨checked166,checked167,True.intro⟩ (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state170,state171] ⟨checked170,checked171,True.intro⟩ (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro (fun _ => none) state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state169,state172,state173,state174] ⟨checked169,checked172,checked173,checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro (fun _ => none) state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state168,state175,state176] ⟨checked168,checked175,checked176,True.intro⟩ (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro (fun _ => none) state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro (fun _ => none) state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state178,state179] ⟨checked178,checked179,True.intro⟩ pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ (fun _ => none) state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [] True.intro (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro (fun _ => none) state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [state183] ⟨checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [] True.intro (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state182,state184,state185] ⟨checked182,checked184,checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro (fun _ => none) state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [state186,state187] ⟨checked186,checked187,True.intro⟩ (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state177,state181,state188] ⟨checked177,checked181,checked188,True.intro⟩ (fun _ => none) state189 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state165,state189] ⟨checked165,checked189,True.intro⟩ pick190 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT61103.Search

namespace OMA.SuppliersT61103.Search

/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,61,103,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n73 : 73∉P) (n127 : 127∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n73,n127⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT61103.Search
#print axioms OMA.SuppliersT61103.Search.branch_impossible
