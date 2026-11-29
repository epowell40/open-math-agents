import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
This search addresses the six-unit abstract inequality of the parent reduction.
The earlier high-1024 certificate of @nocluetoday supplies a numerical route.
Here an independent search bounds the total reciprocal weight of missing primes,
checks the available factors of each shifted prime, and certifies every exclusion.
-/

namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,137,547}

def cost (p : ℕ) : ℕ :=
  if 81 ∣ p+1 then 4 else if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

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
def lower : ℚ := upper*((2:ℚ)^256/((2:ℚ)^256+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

structure Conditions (_a : ℕ) (P : Finset ℕ) : Prop where
  fixed : core⊆P
  rules : Divisors P
  closed : ∀p∈P, ¬547∣p+1
  left : ∑p∈P\core,cost p≤2
  interval : lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper
  no17 : 17∉P
  no43 : 43∉P
  no47 : 47∉P
  no61 : 61∉P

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

def lowNum : ℕ := 4374*2^256
def lowDen : ℕ := 2188*(2^256+1)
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
  (decide (547<q) || decide (q∉core ∧ q≠17 ∧ q≠43 ∧ q≠47 ∧ q≠61)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have n17 : p≠17 := fun h => C.no17 (h ▸ pP)
  have n43 : p≠43 := fun h => C.no43 (h ▸ pP)
  have n47 : p≠47 := fun h => C.no47 (h ▸ pP)
  have n61 : p≠61 := fun h => C.no61 (h ▸ pP)
  simp [keep,pc,no,n17,n43,n47,n61]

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

def initial : State := ⟨3,[11,13,31,37],2,∏p∈core,(p+1),∏p∈core,p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closed p pP) dv)
    · exact C.left
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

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

end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search


namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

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

end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search


namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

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

end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search

/-- A prime divisor of a shifted term has only one place in the squarefree
product on the right. This works directly with the abstract divisibility
hypothesis, without assuming an underlying unitary perfect number. -/
theorem ledger_facts {P : Finset ℕ} {a : ℕ}
    (pr : ∀ p∈P, p.Prime ∧ 3<p)
    (ledger : (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) :
    Divisors P ∧ (∀p∈P,¬547∣p+1) ∧ ∑p∈P,cost p≤6 := by
  let V := P.erase 547
  have vpr (p : ℕ) (h : p∈V) := pr p (Finset.mem_erase.mp h).2
  have cop (q : ℕ) (hq : q.Prime) (gt : 3<q) : q.Coprime (2^a*3^6) := by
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
    have cop2 : (q*q).Coprime (2^a*3^6) := (cop q hq gt).mul_left (cop q hq gt)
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
  have hd := ((Nat.pow_dvd_pow 3 (by omega : 7≤∑p∈P,cost p)).trans total).trans ledger
  have swapped : 2^a*3^6*(∏p∈P.erase 547,p)=3^6*(2^a*∏p∈V,p) := by dsimp only [V]; ring
  rw [swapped] at hd
  have wrapped : 3^6*3∣3^6*(2^a*∏p∈V,p) := hd
  have one := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^6) wrapped
  rcases Nat.prime_three.dvd_mul.mp one with two|some
  · have := Nat.prime_three.dvd_of_dvd_pow two
    norm_num at this
  · obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp some
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (vpr p hp).1).mp dv
    have := (vpr p hp).2
    omega

theorem ledger_mass {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (close : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) :
    lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper := by
  let n : ℚ := ∏p∈P,((p:ℚ)+1)
  let d : ℚ := ∏p∈P,(p:ℚ)
  have dp : 0<d := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
  have exactRatio : (∏p∈P,ab p)=n/d := by simp only [ab,Finset.prod_div_distrib,n,d]
  have high : 2188*n<4374*d := by
    have cast := (show ((2188*(∏p∈P,(p+1)):ℕ):ℚ)<((4374*(∏p∈P,p):ℕ):ℚ) by exact_mod_cast strict)
    push_cast at cast
    exact cast
  have low : (2:ℚ)^256*4374*d≤(2^256+1)*2188*n := by
    have cast := (show ((2^256*4374*(∏p∈P,p):ℕ):ℚ)≤(((2^256+1)*2188*(∏p∈P,(p+1)):ℕ):ℚ) by exact_mod_cast close)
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
    (pr : ∀p∈P,p.Prime ∧ 3<p) (base : core⊆P)
    (n17 : 17∉P)
    (n43 : 43∉P)
    (n47 : 47∉P)
    (n61 : 61∉P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^256+1)*2188*(∏p∈P,(p+1))<2^256*4374*∏p∈P,p := by
  by_contra! close
  obtain ⟨a,ledger⟩ := ledger
  obtain ⟨rules,ends,total⟩ := ledger_facts pr ledger
  have consumed : ∑p∈core,cost p=4 := by decide
  have split := Finset.sum_sdiff (f:=cost) base
  let C : Conditions 64 P := ⟨base,rules,ends,by omega,ledger_mass pr strict close,n17,n43,n47,n61⟩
  exact result C (by decide) core (start C)

end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search
#print axioms OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.finish

namespace OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
private def hintBlock0 (q : ℕ) : ℕ := (if q < 141 then (if q < 65 then (if q < 35 then (if q < 25 then 3 else 5) else (if q < 51 then 5 else (if q < 63 then 3 else 3))) else (if q < 87 then (if q < 77 then 5 else 7) else (if q < 95 then 3 else (if q < 123 then 5 else 3)))) else (if q < 175 then (if q < 145 then (if q < 143 then 3 else 11) else (if q < 147 then 5 else (if q < 155 then 3 else 5))) else (if q < 205 then (if q < 185 then 5 else 5) else (if q < 207 then 5 else (if q < 221 then 3 else 13)))))

private def hintBlock1 (q : ℕ) : ℕ := (if q < 381 then (if q < 287 then (if q < 255 then (if q < 253 then 13 else 11) else (if q < 261 then 3 else (if q < 285 then 3 else 3))) else (if q < 295 then (if q < 291 then 7 else 3) else (if q < 351 then 5 else (if q < 371 then 3 else 7)))) else (if q < 437 then (if q < 395 then (if q < 393 then 3 else 3) else (if q < 411 then 5 else (if q < 415 then 3 else 5))) else (if q < 495 then (if q < 465 then 19 else 3) else (if q < 507 then 3 else (if q < 511 then 3 else 7)))))

private def hintBlock2 (q : ℕ) : ℕ := (if q < 703 then (if q < 583 then (if q < 565 then (if q < 527 then 3 else 17) else (if q < 567 then 5 else (if q < 575 then 3 else 5))) else (if q < 621 then (if q < 591 then 11 else 3) else (if q < 623 then 3 else (if q < 681 then 7 else 3)))) else (if q < 805 then (if q < 765 then (if q < 763 then 19 else 7) else (if q < 767 then 3 else (if q < 785 then 13 else 5))) else (if q < 831 then (if q < 813 then 5 else 3) else (if q < 875 then 3 else (if q < 1015 then 5 else 5)))))

private def hintBlock3 (q : ℕ) : ℕ := (if q < 1363 then (if q < 1135 then (if q < 1047 then (if q < 1045 then 3 else 5) else (if q < 1055 then 3 else (if q < 1131 then 5 else 3))) else (if q < 1167 then (if q < 1145 then 5 else 5) else (if q < 1233 then 3 else (if q < 1235 then 3 else 5)))) else (if q < 1645 then (if q < 1527 then (if q < 1407 then 29 else 3) else (if q < 1561 then 3 else (if q < 1605 then 7 else 3))) else (if q < 1981 then (if q < 1647 then 5 else 3) else (if q < 1983 then 7 else (if q < 2031 then 3 else 3)))))

private def hintBlock4 (q : ℕ) : ℕ := (if q < 2815 then (if q < 2271 then (if q < 2263 then (if q < 2091 then 23 else 3) else (if q < 2265 then 31 else 3)) else (if q < 2727 then (if q < 2335 then 3 else 5) else (if q < 2793 then 3 else 3))) else (if q < 3963 then (if q < 3291 then (if q < 3211 then 5 else 13) else (if q < 3295 then 3 else 5)) else (if q < 4095 then (if q < 4063 then 3 else 17) else (if q < 4527 then 3 else 3))))

private def hint (q : ℕ) : ℕ := (if q < 525 then (if q < 247 then hintBlock0 q else hintBlock1 q) else (if q < 1023 then hintBlock2 q else (if q < 2047 then hintBlock3 q else hintBlock4 q)))

theorem excluded : impossible initial := walk_sound hint (fun _ => false) (by intro s h; contradiction) 13 initial (by decide +kernel)
end OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search
#print axioms OMA.SuppliersTB6_Y11_Y13_Y19_Y31_Y37_N17_N43_N47_N61.Search.excluded
