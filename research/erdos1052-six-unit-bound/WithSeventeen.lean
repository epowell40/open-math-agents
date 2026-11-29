import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-!
This search addresses the six-unit abstract inequality of the parent reduction.
The earlier high-1024 certificate of @nocluetoday supplies a numerical route.
Here an independent search bounds the total reciprocal weight of missing primes,
checks the available factors of each shifted prime, and certifies every exclusion.
-/

namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,17,23,137,547}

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
  left : ∑p∈P\core,cost p≤0
  interval : lower ≤ ∏p∈P,ab p ∧ (∏p∈P,ab p)<upper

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
  (decide (547<q) || decide (q∉core)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  simp [keep,pc,no]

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

def initial : State := ⟨3,[5,11,13,17],0,∏p∈core,(p+1),∏p∈core,p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closed p pP) dv)
    · exact C.left
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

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


/-- An upper endpoint below the next possible Mersenne prime. The finite
table needs only proper divisors for the excluded exponents, and larger
exponents are covered by an elementary power bound. -/
def merList : List ℕ := [0,1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951,618970019642690137449562111,162259276829213363391578010288127,170141183460469231731687303715884105727]

def merDivisor (e : ℕ) : ℕ :=
  match e with
  | 4 => 3
  | 6 => 3
  | 8 => 3
  | 9 => 7
  | 10 => 3
  | 11 => 23
  | 12 => 3
  | 14 => 3
  | 15 => 7
  | 16 => 3
  | 18 => 3
  | 20 => 3
  | 21 => 7
  | 22 => 3
  | 23 => 47
  | 24 => 3
  | 25 => 31
  | 26 => 3
  | 27 => 7
  | 28 => 3
  | 29 => 233
  | 30 => 3
  | 32 => 3
  | 33 => 7
  | 34 => 3
  | 35 => 31
  | 36 => 3
  | 37 => 223
  | 38 => 3
  | 39 => 7
  | 40 => 3
  | 41 => 13367
  | 42 => 3
  | 43 => 431
  | 44 => 3
  | 45 => 7
  | 46 => 3
  | 47 => 2351
  | 48 => 3
  | 49 => 127
  | 50 => 3
  | 51 => 7
  | 52 => 3
  | 53 => 6361
  | 54 => 3
  | 55 => 31
  | 56 => 3
  | 57 => 7
  | 58 => 3
  | 59 => 179951
  | 60 => 3
  | 62 => 3
  | 63 => 7
  | 64 => 3
  | 65 => 31
  | 66 => 3
  | 67 => 193707721
  | 68 => 3
  | 69 => 7
  | 70 => 3
  | 71 => 228479
  | 72 => 3
  | 73 => 439
  | 74 => 3
  | 75 => 7
  | 76 => 3
  | 77 => 127
  | 78 => 3
  | 79 => 2687
  | 80 => 3
  | 81 => 7
  | 82 => 3
  | 83 => 167
  | 84 => 3
  | 85 => 31
  | 86 => 3
  | 87 => 7
  | 88 => 3
  | 90 => 3
  | 91 => 127
  | 92 => 3
  | 93 => 7
  | 94 => 3
  | 95 => 31
  | 96 => 3
  | 97 => 11447
  | 98 => 3
  | 99 => 7
  | 100 => 3
  | 101 => 7432339208719
  | 102 => 3
  | 103 => 2550183799
  | 104 => 3
  | 105 => 7
  | 106 => 3
  | 108 => 3
  | 109 => 745988807
  | 110 => 3
  | 111 => 7
  | 112 => 3
  | 113 => 3391
  | 114 => 3
  | 115 => 31
  | 116 => 3
  | 117 => 7
  | 118 => 3
  | 119 => 127
  | 120 => 3
  | 121 => 2047
  | 122 => 3
  | 123 => 7
  | 124 => 3
  | 125 => 31
  | 126 => 3
  | _ => 1

private theorem merTable :
    (List.range 128).all (fun e =>
      let n := 2^e-1
      let d := merDivisor e
      merList.contains n || decide (1<d ∧ d<n ∧ d∣n))=true := by decide +kernel

def merLimit (x : ℕ) : List ℕ → ℕ → ℕ
  | [],bound => bound
  | p::ps,bound => merLimit x ps (if x<p then min bound (p-1) else bound)

theorem merLimit_le (x : ℕ) (ps : List ℕ) (b : ℕ) : merLimit x ps b ≤ b := by
  induction ps generalizing b with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [merLimit]
    apply (ih _).trans
    split <;> first | exact le_rfl | exact min_le_left _ _

theorem merLimit_mem {x p : ℕ} {ps : List ℕ} (hp : p∈ps) (xp : x<p) (b : ℕ) :
    merLimit x ps b<p := by
  induction ps generalizing b with
  | nil => simp at hp
  | cons r ps ih =>
    rw [merLimit]
    rcases List.mem_cons.mp hp with rfl|mem
    · rw [if_pos xp]
      have bound := merLimit_le x ps (min b (p-1))
      omega
    · exact ih mem _

def merFloor (x : ℕ) : ℕ := merLimit x merList (max x (2^127-1))

theorem merFloor_lt {x p : ℕ} (xp : x<p) (pr : p.Prime) (power : ∃ e : ℕ, p+1=2^e) :
    merFloor x<p := by
  obtain ⟨e,he⟩ := power
  by_cases small : e<128
  · have checked := List.all_eq_true.mp merTable e (List.mem_range.mpr small)
    have back : 2^e-1=p := by omega
    change (merList.contains (2^e-1) || decide (1 < merDivisor e ∧ merDivisor e<2^e-1 ∧ merDivisor e∣2^e-1)) =true at checked
    rw [back] at checked
    rcases Bool.or_eq_true_iff.mp checked with mem|bad
    · exact merLimit_mem (List.contains_iff_mem.mp mem) xp _
    · obtain ⟨lo,hi,dv⟩ := of_decide_eq_true bad
      rcases (Nat.dvd_prime pr).mp dv with v|v <;> omega
  · have exp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 128≤e)
    have gt : 2^127-1<p := by rw [←he] at exp; omega
    exact (merLimit_le x merList _).trans_lt (max_lt xp gt)

theorem mersenne_odd_exponent {p e : ℕ} (pr : p.Prime) (gt : 3<p) (shape : p+1=2^e) :
    Odd e := by
  have ident : mersenne e=p := by unfold mersenne; omega
  have pmer : (mersenne e).Prime := by rwa [ident]
  have ep : e.Prime := pmer.of_mersenne
  apply ep.odd_of_ne_two
  rintro rfl
  norm_num at shape
  omega

/-- Consecutive possible prime exponents above two are two or more units apart. -/
theorem tight_mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ r.Prime ∧ 3<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 3/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,pr,gr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 4*K<s ∧ s.Prime ∧ 3<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,ps,gs,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        obtain ⟨u,hu⟩ := mersenne_odd_exponent pr gr hj
        obtain ⟨v,hv⟩ := mersenne_odd_exponent ps gs he
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+2≤e by omega)
        rw [pow_add,← hj,← he] at le
        norm_num at le
        exact ⟨by omega,ps,gs,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (4*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      apply (add_le_add tail root).trans
      field_simp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {P Q F x b M} (D : Divisors P) (S : Prefix P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 3/(M:ℚ) := by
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
  have bm := tight_mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
      (D.prime p (sub (rt (Finset.mem_filter.mp hp).1))).1,
      (D.prime p (sub (rt (Finset.mem_filter.mp hp).1))).2,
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

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search


namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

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


/-- A prime successor has the form 2*j*q-1. A proper divisor rules out j
and improves the bound on every descendant of q, including at a tree root. -/
def excludedStep (q j : ℕ) : Bool :=
  let n := 2*j*q-1
  decide (3∣j ∨ 7∣j) || properFactor n (Nat.gcd n 6541380665835015)

def firstStep (q j : ℕ) : ℕ → ℕ
  | 0 => j
  | d+1 => if excludedStep q j then firstStep q (j+1) d else j

theorem firstStep_lo (q j d : ℕ) : j≤firstStep q j d := by
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih => rw [firstStep]; split <;> first | exact le_rfl | exact (Nat.le_succ _).trans (ih _)

theorem firstStep_le {q j d k : ℕ} (jk : j≤k) (valid : excludedStep q k=false) :
    firstStep q j d≤k := by
  induction d generalizing j with
  | zero => exact jk
  | succ d ih =>
    rw [firstStep]
    split
    next h =>
      apply ih
      by_contra! bad
      have same : j=k := by omega
      subst j
      simp_all
    next => exact jk

def scale (q : ℕ) := firstStep q 1 24
def tailWeight (q : ℕ) : ℚ := 1/((scale q:ℚ)*q-1)

theorem mult_pos (q : ℕ) : 1≤ scale q := firstStep_lo .. 

theorem tailBounds {q : ℕ} (h : 3<q) : 0≤tailWeight q ∧ tailWeight q≤pathWeight q := by
  have qs : (3:ℚ)<q := by exact_mod_cast h
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have big : (q:ℚ)≤(scale q:ℚ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by linarith) (by linarith)⟩

theorem successor_range {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pg : 3<p) (qg : 3<q)
    (dv : q∣p+1) (no3 : ¬3∣p+1) (no7 : ¬7∣p+1) : 2*scale q*q≤p+1 := by
  have cop := qp.coprime_iff_not_dvd.mpr (fun h : q∣2 =>
    (not_lt_of_ge (Nat.le_of_dvd (by decide : 0<2) h)) (by omega : 2<q))
  obtain ⟨m,hm⟩ := pp.odd_of_ne_two (by omega)
  have two : 2∣p+1 := ⟨m+1,by omega⟩
  obtain ⟨k,hk⟩ := cop.symm.mul_dvd_of_dvd_of_dvd two dv
  have eq : p+1=2*k*q := by rw [hk]; ring
  have pos : 0<k := by
    by_contra! h
    have zero : k=0 := by omega
    rw [zero] at eq
    omega
  have openK : excludedStep q k=false := by
    have cv : 2*k*q-1=p := by omega
    have kd : k∣p+1 := ⟨2*q,by rw [eq]; ring⟩
    have safe : ¬(3∣k ∨ 7∣k) := fun h => h.elim (fun d => no3 (d.trans kd)) (fun d => no7 (d.trans kd))
    unfold excludedStep
    rw [cv,decide_eq_false safe,Bool.false_or]
    apply decide_eq_false
    rintro ⟨lo,hi,dvd⟩
    rcases (Nat.dvd_prime pp).mp dvd with a|a <;> omega
  rw [eq]
  gcongr
  exact firstStep_le pos openK

theorem improved_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) (no3 : ¬3∣p+1) (no7 : ¬7∣p+1) : loss p+tailWeight p≤tailWeight q := by
  obtain ⟨qp,qg,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have bound : 2*(scale q:ℚ)*q≤(p:ℚ)+1 := by exact_mod_cast successor_range pp qp pg qg dv no3 no7
  have pq : (3:ℚ)<p := by exact_mod_cast pg
  have qq : (3:ℚ)<q := by exact_mod_cast qg
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have denom : 0<(scale q:ℚ)*q-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  have own : loss p≤pathWeight p := one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have double : 2*pathWeight p≤tailWeight q := by
    rw [pathWeight,tailWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) denom).mpr
    linarith
  linarith [(tailBounds pg).2]

def paidPrice (p credit : ℕ) : Prop :=
  unit*((scale p*p-1)+(p+1))≤(p+1)*(scale p*p-1)*credit
instance (p credit : ℕ) : Decidable (paidPrice p credit) := inferInstanceAs (Decidable (_ ≤ _))

theorem improved_price {p credit : ℕ} (pg : 3<p) (paid : paidPrice p credit) :
    loss p+tailWeight p≤(credit:ℚ)/unit := by
  have sc := mult_pos p
  have gp : (0:ℕ)<scale p*p := Nat.mul_pos (by omega) (by omega)
  have gt : 1<scale p*p := (by omega : 1<p).trans_le (Nat.le_mul_of_pos_left p (by omega))
  have convert := (show (((unit*((scale p*p-1)+(p+1)):ℕ):ℚ))≤(((p+1)*(scale p*p-1)*credit:ℕ):ℚ) by exact_mod_cast paid)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤ scale p*p)] at convert
  have den : (0:ℚ)<(scale p:ℚ)*p-1 := by exact sub_pos.mpr (by exact_mod_cast gt)
  unfold loss tailWeight
  rw [div_add_div _ _ (by positivity : (p:ℚ)+1≠0) den.ne']
  apply (div_le_div_iff₀ (mul_pos (by positivity) den) (by norm_num [unit])).mpr
  linarith only [convert]

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (paidPrice z.1 (payment s o z.1 z.2))

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+3*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

def offerOK (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m ≤ merFloor o.h ∧ 2*unit≤o.h*o.three ∧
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
    (pool s o:ℚ)/unit + 3/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+3*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+3*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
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

/-- Every remaining prime avoids both exhausted factors in its successor.
The shifted core primes have consumed all six factors of three, and 13 has
already used the single available factor of seven. -/
theorem exhausted_factors {a P Q s} {C : Conditions a P} (D : Divisors P)
    (H : Fits C Q s) {p : ℕ} (hp : p∈P\Q) : (¬3∣p+1) ∧ (¬7∣p+1) := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have notCore : p∉core := fun inCore => pQ (H.pref.init inCore)
  have hcost : cost p ≤ ∑ r∈P\core,cost r := Finset.single_le_sum
    (fun r _ => Nat.zero_le (cost r)) (Finset.mem_sdiff.mpr ⟨pP,notCore⟩)
  have zero := hcost.trans C.left
  constructor
  · intro div
    by_cases h81 : 81∣p+1 <;> by_cases h27 : 27∣p+1 <;> by_cases h9 : 9∣p+1 <;>
      simp [cost,h81,h27,h9,div] at zero
  · intro div
    have fixed : 13∈core := by decide
    have eq := D.single 7 (by norm_num) (by decide) p pP 13 (C.fixed fixed) div (by decide)
    exact notCore (eq ▸ fixed)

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
       else decide (paidPrice p (payment s o p (cost p))))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+tailWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith [(tailBounds (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2).2]⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · exact mh.trans_lt (merFloor_lt (by omega) (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).1 (bare_power hb))
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+tailWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have gp := (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have bound : loss p+tailWeight p ≤ (payment s o p (cost p):ℚ)/unit := by
      by_cases small : p≤o.h
      · apply improved_price gp
        simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · have ordinary := ordinary_price gp (far_payment s o (by omega) nthree ntick nz)
        exact (add_le_add_right (tailBounds gp).2 _).trans ordinary
    rwa [payment_quotient,sub] at bound
  have upperBound := priced_loss D S tailWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    (fun p hp => (tailBounds (D.prime p (Finset.mem_sdiff.mp hp).1).2).1)
    (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => improved_edge D (Finset.mem_sdiff.mp hp).1 hq (exhausted_factors D H hp).1 (exhausted_factors D H hp).2) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search


namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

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


/-- Check outputs while they are generated, without constructing the lists of
all shifted primes and advanced states. The membership theorem relates it
directly to the original exhaustive enumeration. -/
def testDoubles (cap : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | u,t+1 => if cap<u then true else test u && testDoubles cap test (2*u) t

theorem test_double {cap u t y fuel : ℕ} {test : ℕ → Bool} (size : t≤fuel) (pass : testDoubles cap test u fuel=true)
    (mem : y∈doubles cap u t) : test y=true := by
  induction t generalizing u fuel with
  | zero => simp [doubles] at mem
  | succ t ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    by_cases high : cap<u
    · simp [doubles,high] at mem
    · rw [testDoubles,if_neg high] at pass
      rw [doubles,if_neg high,List.mem_cons] at mem
      obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp pass
      rcases mem with rfl|mem
      · exact now
      · exact ih (by omega) later mem

def testAbove (x K u : ℕ) (test : ℕ → Bool) : Bool :=
  if K+1<u then true
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    testDoubles (K+1) test (2^j*u) (K+2)

theorem test_above {x K u y : ℕ} {test : ℕ → Bool} (pass : testAbove x K u test=true)
    (mem : y∈aboveDoubles x K u) : test y=true := by
  by_cases high : K+1<u
  · simp [aboveDoubles,high] at mem
  · rw [aboveDoubles,if_neg high] at mem
    rw [testAbove,if_neg high] at pass
    apply test_double _ pass mem
    have bound := Nat.log2_le_self (K+1)
    omega

def testProducts (test : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [],_,a => test a
  | s::ss,cap,a => testProducts test ss cap a &&
      (s==0 || decide (cap<s) || testProducts test ss (cap/s) (s*a))

theorem test_prod {test : ℕ → Bool} {ss : List ℕ} {cap a u : ℕ}
    (pass : testProducts test ss cap a=true) (mem : u∈limitedProducts ss cap) :
    test (u*a)=true := by
  induction ss generalizing cap a u with
  | nil =>
    have one : u=1 := by simpa [limitedProducts] using mem
    simpa [one,testProducts] using pass
  | cons s ss ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases excluded : s=0 ∨ cap<s
    · rw [limitedProducts,if_pos excluded] at mem
      exact ih left mem
    · have z : s≠0 := fun eq => excluded (Or.inl eq)
      have h : ¬cap<s := fun eq => excluded (Or.inr eq)
      simp only [beq_iff_eq, Bool.or_eq_true,decide_eq_true_eq,z,h,false_or] at right
      rw [limitedProducts,if_neg excluded,List.mem_append] at mem
      rcases mem with kept|extra
      · exact ih left kept
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp extra
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih right hd

def testShifts (F : List ℕ) (b x K : ℕ) (test : ℕ×ℕ → Bool) : Bool :=
  testProducts (fun d => (List.range (b+1)).all (fun v =>
    testAbove x K (2*3^v*d) (fun y => test (y-1,v)))) F.reverse ((K+1)/2) 1

theorem test_shift {F : List ℕ} {b x K : ℕ} {z : ℕ×ℕ} {test : ℕ×ℕ → Bool}
    (pass : testShifts F b x K test=true) (mem : z∈shifts F b x K) : test z=true := by
  obtain ⟨d,hd,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
  have prod := test_prod pass hd
  simp only [Nat.mul_one] at prod
  exact test_above (List.all_eq_true.mp prod v hv) hy

def testBranches (factor : ℕ → ℕ) (s : State) (k : ℕ) (test : State → Bool) : Bool :=
  testShifts s.free s.budget (massCut s) k fun z => !keep factor s z.1 || test (advance s z)

theorem test_branch {factor : ℕ → ℕ} {s t : State} {k : ℕ} {test : State → Bool}
    (pass : testBranches factor s k test=true) (mem : t∈branches factor s k) : test t=true := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,kept⟩ := List.mem_filter.mp hz
  have row := test_shift pass hit
  simpa only [kept,Bool.not_true,Bool.false_or] using row

def testOffer (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m ≤ merFloor o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
    testShifts s.free s.budget o.k o.h (auditRow factor s o)

theorem test_offer {factor : ℕ → ℕ} {s : State} {o : Offer}
    (pass : testOffer factor s o=true) : offerOK factor s o=true := by
  obtain ⟨funds,rows⟩ := Bool.and_eq_true_iff.mp pass
  exact Bool.and_eq_true_iff.mpr ⟨funds,List.all_eq_true.mpr (fun z hz => test_shift rows hz)⟩

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && testBranches factor s k (smartWalk factor pick stop d)
    | some o => testOffer factor s o && testBranches factor s o.k (smartWalk factor pick stop d)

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
        exact branch_sound factor ok (fun t ht => ih t (test_branch cont ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor (test_offer ok) (fun t ht => ih t (test_branch cont ht))

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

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
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^256+1)*2188*(∏p∈P,(p+1))<2^256*4374*∏p∈P,p := by
  by_contra! close
  obtain ⟨a,ledger⟩ := ledger
  obtain ⟨rules,ends,total⟩ := ledger_facts pr ledger
  have consumed : ∑p∈core,cost p=6 := by decide
  have split := Finset.sum_sdiff (f:=cost) base
  let C : Conditions 64 P := ⟨base,rules,ends,by omega,ledger_mass pr strict close⟩
  exact result C (by decide) core (start C)

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23,17,47,19,43,101,41,181,439,67,311,163,379,197,79,37,269] else [17,23,37,317,41,71,353,149,223,181,20411,83,89,2297,15263]) else (if r < 3 then [19,17,43,73,131,307,1409,8731,563,26399,347,7607,127,4951,193,653621] else (if r < 4 then [17,23,359,61,53,691,241,29,157,113,2609,19,283,937,97,3163,31] else [53,991,6113,37,61,41,17,47,233,151,17729,271,23,29,89]))) else (if r < 7 then (if r < 6 then [19,17,29,37,1373,919,163,71,8527,79,739,27127,347,62207,67,83,223] else [17,19,83,2851,41,1117,53,89,103,131,263,7879,797,1051,191,23]) else (if r < 8 then [23,17,61,43,109,4987,1283,29,827,125101,67,19,271,173,983,13241] else (if r < 9 then [17,277,5399,331,73,397,31,19,11677,23,94543,503,153407,151] else [17,19,29,41,47,5227,263,37,1181,2441,63977,23,49433,613,79,719,223,461,43,1933,17359,31])))) else (if r < 15 then (if r < 12 then (if r < 11 then [37,1069,239,101,4993,4861,3251,67,41,17,47,7727] else [17,23,61,643,1033,263,223,47,89,53281,109,827,25673,4877,1307,509549]) else (if r < 13 then [23,31,487,17,53,61,4787,43] else (if r < 14 then [17,29,373,211,31,47,41,19603,31721,103,23,43,19] else [29,41,23,31,47,37,1553,3331,547,83,107,19,229,2377,17,5779,467,1579,199]))) else (if r < 17 then (if r < 16 then [19,31,17,83,839,881,113,283,1867,73,47,29,163,23,109,211,691,7607,17198789] else [19,53,149,787,73,3361,139,43,179,3257,1123,5857,28927,10267,97,4391,61,514361,37,983]) else (if r < 18 then [19,23,31,29,17,353,1033,1361,1987,25087,251,43,283,37,395953,101] else (if r < 19 then [29,139,103,43,61,41,31,491,89,37,3449,97,137,929,2143,33179,23,109,107,593] else [107,293,367,103,3413,6427,1847,307,1051,1297,17,31,127])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [17,137,59,157,193,37,911,29,2699,4271,103,719,19,181,17989,3343,20903,32251,53] else [31,79,251,691,47,17,3797,73,131,557,607,19,373,167,49429,41,257,181,42641,23,372149,22567]) else (if r < 23 then [29,23,223,1013,1693,1531,457,47,163,43,41,2683,937,5347,37,6803] else (if r < 24 then [23,17,29,19,113,263,859,89,97,47,1009,709,67,6221,76079,10501,53,131,41,1871,223,163] else [29,43,79,149,3583,199,113,5413,1531,3433,151,419,769,19,53,6619,50153,89,331,5689,47,1039,3187,919,4129]))) else (if r < 27 then (if r < 26 then [103,23,31,19,127,41,29,43,467,17,36761,691,6689,1583,16273,383,7459,1627,14561,7549,332039,152981] else [29,191,2221,41,37,61,733,103,23,9043,433,311197,383,47,109,12457]) else (if r < 28 then [59,17,83,5801,3797,491,139,55663,43,53,29,23,19,433,179] else (if r < 29 then [47,37,31,83,19,773,41,61,71,79,283,6791,4817,251,17,9293,457,107,4643,8389,17977,211,370597,23,29,2833] else [17,613,47,101,421,32603,1091,83,9521,71,397,557,113,1367,5791,19,1901,223,503,31,107,239,53,9277])))) else (if r < 35 then (if r < 32 then (if r < 31 then [41,59,23,31,73,19,17,53,89,233,12973,139,1009,1511,8539,479,45497,74231,37,103] else [37,43,23,293,383,17,31,7919,103,569,769,137,131,29,30097,2803,110321,1747,431,53,1009,2683,59,197123,101,109,149,11342299]) else (if r < 33 then [17,31,19,877,101,677,127,3833,83,20743,1579,613,23,61,139,157] else (if r < 34 then [31,19,23,17,59,11471,71,2437,53,4021,947,127,239,1553,271,313,602197,709,131,1823,113] else [17,19,191,173,23,3511,9491,127,5653,73,613,251,89,5843,409,47,1013,743,39667,467,277,1423,31,37,2351,523]))) else (if r < 37 then (if r < 36 then [313,557,401,23,457,1901,31,37,127,971,17,83,4517,4201,173,60449,97,71,1231,93703] else [23,67,29,97,79,761,167,4337,829,73,163,47,1187,151,911,17,288577,2297,83]) else (if r < 38 then [17,23,53,31,59,229,3137,1427,227,101,107,10909,647,3607,1459,317,61,146317,1782863] else (if r < 39 then [19,23,41,71,31,37,6421,271,331,16703,2089,53,113,709,131,911,17,30829,233,59,389,313] else [19,61,41,37,29,17,43,883,139,131,67,17159,109,73,47,31,3691])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [43,47,19,37,107,31,6607,23,53,29573,23227,12037,27361,83,263,47059,6907,659,3373] else [31,89,19,59,17,71,29,257,43,5441,107,131,4021,5573,4493,23,401,1291,113,64679,47,1069,733]) else (if r < 43 then [53,83,757,29,107,61,101,103,359,199,97,691,23,42797,67] else (if r < 44 then [17,53,31,19,29,23,103,337,71,107,523,659,37,43283,109,27409,1979359,3052421] else [23,17,31,19,103,37,43,1301,1747,151,337,20173,83,107,79,1051,2753,3259,139,47,116741]))) else (if r < 47 then (if r < 46 then [17,31,29,23,2819,1013,1093,739,331,461,139,6131,2129,5303,137,599,5641,571,24799,8539,103] else [17,19,1973,73,109,1201,15683,29,43,53,149257,2999,13367,524047]) else (if r < 48 then [17,19,23,41,929,71,31,211,179,120431,101,887,89] else (if r < 49 then [23,17,31,103,53,83,439,197,71,587,281,61,1093,59,29,37,30763,19,1069,3467] else [17,19,101,109,23,107,15427,1483,53,2113,6389,29,71,73,977,271,27749,31,67,563])))) else (if r < 55 then (if r < 52 then (if r < 51 then [19,107,89,101,29,151,251,15443,31,167,167887,17] else [17,23,107,67,71,383,8641,79,3433,47,487,271,2251,31,293,13241,167,431,283,37]) else (if r < 53 then [31,29,19,17,2347,53,41,97,3371,43,367,61,293,140827,233] else (if r < 54 then [19,53,113,229,2129,373,563,31,131,76667,227,397,7523,47,109,857,23,431,212293,1731593] else [17,47,59,1531,421,31,139,61,37,19,71,97,29,159199,107,449]))) else (if r < 57 then (if r < 56 then [53,19,251,37,31,83,9613,347,1823,241,223,24749,79,43,277,229,17,61,877,62903] else [17,101,47,71,863,23,61,59,353,179,229,128113,19,5743,2659,8861,37,2467,29]) else (if r < 58 then [19,43,23,71,29,127,89,853,113,337,241,31,37,17,331,21139] else (if r < 59 then [67,37,103,683,73,17,47,223,79,281,971,439,389,43,151,431,61,5021] else [19,59,23,17,229,113,13229,137,24593,6221,7229,67,47,182453,179,95231,37])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [83,17,19,59,67,23,251,137,523,2647,6841,149,76157,65141,44497,50159,127,43] else [17,47,37,4013,19,79,479,61,53,41,277549]) else (if r < 63 then [17,19,47,881,107,23,2689,1301,31,73,421,149,127601,1109,863,55381,5563,41,163,1163] else (if r < 64 then [23,19,229,47,163,37,24337,181,449,29,1063,66629,43789,3761,103,83] else [59,89,19,139,1249,421,8059,157,103,113,11393,239,641,43573,197,5309,228559,149,1721,1087,97]))) else (if r < 67 then (if r < 66 then [29,17,53,83,2087,179,31,4483,23,71,331,1609,1097,137,127,73,2089,239,37,47,577007] else [29,41,23,17,233,139,37,127,1511,61,43,31,19,2251,349,73,42281,523]) else (if r < 68 then [17,43,269,37,23,97,41,181,7643,2039,1459,271,619,29,367,74381,101,166031,4787] else (if r < 69 then [17,467,19,83,53,101,97,877,47,599,8111,3109,179209,281,431] else [41,53,59,173,311,101,19,6653,107,5261,37,43,26113,2699,13757,61,23,491,17,182471,1181,13291,31])))) else (if r < 75 then (if r < 72 then (if r < 71 then [17,23,29,97,83,487,6389,491,1889,67,18199,1297,47,1447,79,101,2111,149,283,255419] else [17,37,61,277,1987,113,29,907,19,569,293,313,157,173,41,73,197]) else (if r < 73 then [29,19,37,31,17,277,211,599,313,193,101,61,3187,62081,25799,4139,701,2843,80909,1109,797,67,179,23,1001401,4861] else (if r < 74 then [29,83,17,43,31,911,467,19,641,457,167,1709,1699,23,823,20369,67,32479,811,271,73,193,103,463,80513,4231,53,22769] else [17,19,83,191,53,181,1307,13963,3083,1103,59,89,277,23,353,71,193,1109,677,199109,829,53149,3643]))) else (if r < 77 then (if r < 76 then [17,79,19,73,709,199,3331,97,661,59,172607,619,275897,227,1019] else [17,19,31,373,107,227,67,181,37,43,293,241,28627,149,59,2851,29,46643,586273]) else (if r < 78 then [17,29,31,787,109,3089,97,137,67,71,293,149,23,367,41,27827,61,709] else (if r < 79 then [29,23,31,37,71,229,67,18593,457,17,19,3343,73,4973,10331,181,761,2267,2693,787] else [19,223,6793,103,1723,31,53,17,41,7951,1399,4271,39451])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [41,347,31,17,181,241,79,97,4457,1297,7127,2579,331,193,37,83537,137,61,8221,43,73] else [71,31,19,17,431,647,601,1223,149,79,449,7699,14303,61,163,101,233,43,23,653]) else (if r < 83 then [17,29,43,109,431,769,353,3911,71,67,19037,6247,1259,5981,8861,3343,23,4421,3821,37] else (if r < 84 then [751,83,53,421,41,293,2351,89,30839,101,103,347,2081,449,20509,269,11925841] else [17,23,73,79,101,491,12511,61,229,19,23053,467,31,14669,43,315481]))) else (if r < 87 then (if r < 86 then [17,19,53,89,29,149,79,43,2333,97,163,269,61,77317,71,37,23,46663,3259] else [23,43,37,709,8111,17,157,109,163,20287,1637,2039,137,83]) else (if r < 88 then [17,47,89,19,331,29,83,43,2909,431,167,587,131,197,9931,67,113] else (if r < 89 then [23,29,107,89,211,281,79,173,223,719,17,1489,157,90931,43,99089,19,18041,99793,167] else [29,17,211,907,37,23,19,5189,8543,293,12161,691,67829,47,103,59,107,2689,227])))) else (if r < 95 then (if r < 92 then (if r < 91 then [17,53,31,103,883,167,1103,1249,109,71,23,2441,521359,1361,127] else [29,73,19,251,41,373,127,23,173,6421,167,59,89,67,14869,53]) else (if r < 93 then [31,59,17,9007,1583,37,163,22807,383,1031,41,151,53,83,10399,67931,127,347731,19] else (if r < 94 then [23,31,47,19,2017,157,17,1993,30119,71,809,149,6577,163,29,37,251,43,2521,89] else [17,41,89,43,19,307,571,7457,16097,1789,97,37171,37,263,36341,593,73,29,4547]))) else (if r < 97 then (if r < 96 then [41,17,19,67,2143,461,191,21187,6619,4733,113,97,233,2083,232777,857419,204511] else [23,67,8747,37,12503,47,2029,199,193,53,29,739,83,17,439,283,991]) else (if r < 98 then [61,31,19,107,1249,1091,1559,8431,641,419,257,283,37,17,23,1427,269,2621,59,421] else (if r < 99 then [743,37,19,83,337,8291,163,2729,23789,269,58199,257,89533,97,71,43] else [17,31,1447,257,61,41,23,739,25097,53,281,59,193,13411,2069,97,191,37243])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [71,17,317,19,263,6983,269,227,383,331,23,79,107,461,409,3613,47,211663,59,42283,2953,521] else [19,89,61,107,41,233,523,47,131,431,2741,223,23,43,37831,37,29,17509,151,337,137,2053,109,59,149,193]) else (if r < 103 then [17,47,157,31,109,7451,71,197,29,491,19,229,52627,563,2269,727,797,853,2141,1627,268043] else (if r < 104 then [19,23,43,17,797,79,37,349,1153,8731,6661,211,659,12479,271,11311,8539,137,593] else [29,61,17,223,41,67,19,42443,331,71,30223,2477,1051,28591,31,8923,210601,197,593,739,2543,19421,311,733,23,983579]))) else (if r < 107 then (if r < 106 then [23,29,19,97,47,181,103,61,4999,59,37,17,41,331,461] else [23,29,127,97,1123,19,1571,101,107,41,4519,31,17,37,69127,51263]) else (if r < 108 then [23,47,1613,41,103,3823,233,389,1567,19603,53,9689,4111,3061,2333,139,29,263,80527,251,19,3539,17,94261,43051,157] else (if r < 109 then [41,97,547,37,239,2383,401,9067,17491,2963,17,449,5903,283,1621,241,331,73,31,281] else [29,23,73,103,373,83,401,439,751,3581,17,61,3271,53,179,967,10859,79,58099,59,193,113167,47,89519,883,5279,75401,397,135017,199,37,127,1699,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [31,19,17,83,347,71,53,281,113,317,1871,4889,47,6337,107] else [19,3947,727,43,263,37,31,107,205033,109,83,101,3343,313,194723,659]) else (if r < 113 then [23,239,89,17,131,1787,1151,19,3671,162413] else (if r < 114 then [83,31,109,19,97,23,241,5927,139,6011,1787,131,199,11969,47,487,89] else [17,37,19,29,467,223,43,4211,67,1993,1567,23,109,547,24023,857,293]))) else (if r < 117 then (if r < 116 then [23,47,43,41,17,19,719,137,29,107,101,79,1181,9721] else [23,17,59,41,29,43,1811,571,107,97,52067,53,73,78437,647]) else (if r < 118 then [37,19,17,23,59,131,89,1217,101,1933,251,167,139,1181,3023,128717,8527,7817,106121,100361,53881,313,73,809] else (if r < 119 then [37,17,23,97,59,127,4159,31,29,19,11351,643,503,167,89,47] else [19,23,17,53,83,37,101,2503,73,139,47,24709,103,9851,29,421,41,4093,31,211])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [17,23,73,31,103,61,6229,149,19121,37,241,19,193373,41,5869] else [19,17,59,179,1039,8629,89,359,47,1619,41,331,31721,1033,29,1289,149,199,31]) else (if r < 123 then [29,23,41,373,313,107,53,2357,17,59,199,1583,251,149,283,40177,387641,1427,19,56101] else (if r < 124 then [19,31,1607,29,10099,227,23,47,1597,97,7817,5749,35419,1171,239,71,17,41,17327693] else [19,23,31,61,73,29,67,373,3359,283,281,10597,479,5843,173,89371,691,653,347]))) else (if r < 127 then (if r < 126 then [17,487,59,1327,79,19,3461,2633,8599,23,97,26203,281,2729,43,167,157,402559,41] else [43,61,31,4007,433,5563,73,271,23,503,79,463,37,107881,233,53]) else (if r < 128 then [41,31,73,19,2411,5281,2129,37,127,7907,9013,4871,359,8581,29,89,3907,17,277,53,47] else (if r < 129 then [17,43,19,41,151,137,461,163,5647,73,37,311,29,811,53,83,67,33199,1031] else [53,19,17,43,181,107,173,229,131,79,72421,224309,271,691])))) else (if r < 135 then (if r < 132 then (if r < 131 then [29,43,53,1571,281,37,5197,163,1949,19,521,137,347,112397,15017,317,941,19037,71719,229,23,401,17,79] else [19,43,37,29,41,67,23,17,167,353,12703,271,631,2131,2437,59,67763]) else (if r < 133 then [19,23,41,43,109,1453,1747,17,887,157,227,701,45757,101,58417,53,137,67,31] else (if r < 134 then [31,29,19,131,17,71,673,229,23,421,167,283,48259,101839,296921,2999] else [17,53,29,61,37,181,73,1657,157,947,23,421,28387,9973,40763,19,3299,409,5323,2719]))) else (if r < 137 then (if r < 136 then [17,19,101,199,241,3079,8689,43,107,61,3271,157,4799,110183,149,29,59,1423,82571,199931,557,103,389,1407011,4999,308813] else [19,23,31,41,347,599,1523,149,17,317,109,173,4603,601,14423,4217,2579,43,187067,12923]) else (if r < 138 then [41,31,19,79,557,23,101,29,503,977,83,38593,103,59,69313] else (if r < 139 then [23,41,809,1201,3257,9007,29,7823,137,367,17,709,61,109,307,521,103] else [23,17,199,139,29,109,4703,787,331,8009,2011,117413,37,27901,71,41])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [23,47,557,17,19,14033,53,163,29,109,227,131,73,43,40771,97,1364821] else [19,29,41,173,67,6091,6571,16061,89,241,17,4517,23,1931]) else (if r < 143 then [17,47,199,19,53,137,491,4463,311,23,11443,61,149,409,19009,67,277,421,17627,101] else (if r < 144 then [37,19,41,79,683,211,167,7529,54101,7297,2339,2477,17,191,31,3631,107,463,61,43] else [37,17,599,43,47,173,193,83,2791,113,569,2677,127,23,1567,19,31]))) else (if r < 147 then (if r < 146 then [17,443,43,19,97,2137,487,9967,317,557,269,79,227,9479,37,53,31,7648649] else [17,29,389,283,53,41,3821,19,181,20849,37,277,47,461,67,2801,563,191,43]) else (if r < 148 then [19,79,193,37,23,47,17,953,1949,239,43,6571,139,173,37747,821,389] else (if r < 149 then [17,19,37,139,601,29,661,653,181,487,3571,479783,947,96059] else [29,173,503,839,83,353,137,193,19,251,59,647,43,31,761,107,2267,191,17])))) else (if r < 155 then (if r < 152 then (if r < 151 then [29,19,17,31,73,2063,41,109,53,23869,293,43,4423,2819,71,154769,379,311] else [29,17,19,107,179,619,163,101,37,281,126943,23,117163,147997,2297,271,191]) else (if r < 153 then [59,17,97,101,5437,269,157,463,67,71,37,127,31,7949,223,20509,239] else (if r < 154 then [19,53,61,67,23,83,1093,113,2843,17,73,43,59,107,37,47,307] else [17,29,97,61,2017,83,863,53,109,47,397,71,19,151,41,23,1823]))) else (if r < 157 then (if r < 156 then [17,19,79,37,89,251,83,313,359,193,5477,487,127,53,10163,409,23879,61,32939,18251,11981,853,811,827,12347,3359] else [37,877,647,257,89,5171,761,83,1091,31,191,23,19,277,229,103,17]) else (if r < 158 then [17,47,19,37,53,109,227,743,3361,41,83,29,523,263,1553,22643,67] else (if r < 159 then [31,23,29,409,173,19,3449,211,43,17,97,79,263,47,2153,11117,23911,71,1627,61,81097] else [19,23,17,241,1237,89,16529,28643,109,47807,199,409237,37,131,41])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,19,29,937,1171,37,151,563,139,31,113,1579,1621,9041,8951,14029,823,197,163,211,61] else [29,17,53,31,41,97,79,103,4217,6113,19,39103,2531,2383,257,223,4597,23]) else (if r < 163 then [19,23,2099,6857,17,6967,28081,47,4733,2999,241,53,41,64279,2437] else (if r < 164 then [19,31,29,23,71,73,37,571,137,43,1579,307,7247,89,277,46549,37831,131,151,997,317353,2341567] else [23,41,37,53,73,19,1051,1499,29,1559,97,14713,499,43,557,170827,3613,283,17]))) else (if r < 167 then (if r < 166 then [23,17,12671,1607,181,271,37,43,127,593,353,241,70003,31,307,97,211,6263,59,230081,53,73,8641,103,4729] else [19,683,1831,563,3301,79,1151,29,157,733,277,23,349,83,179,178447,127]) else (if r < 168 then [19,17,47,37,53,311,223,367,29,443,523,139,8941,113,193,67,211,31139,423581,107,10369,101] else (if r < 169 then [17,109,23,107,43,113,67,2207,47,281,53,449,743,41,1511,147977,31,1657] else [23,89,19,157,17,683,5953,61,79,617,823,37,53,233,139,5477])))) else (if r < 175 then (if r < 172 then (if r < 171 then [53,73,19,47,17,2767,269,937,1249,23,523,149,239,151,89] else [109,149,457,433,2843,313,2341,37,31,179,349,22073,397,103,17,107]) else (if r < 173 then [19,31,113,37,829,151,179,41,409,23,199,9227,191,17,491,1327,227,2459,53,96697,67,167] else (if r < 174 then [19,37,103,23,347,6287,127,419,1951,29,6421,751,31,13669,53,196927,317,7019,17] else [19,4639,17,1409,811,131,31,229,199,967,3449,97,89,3761,29,233,421]))) else (if r < 177 then (if r < 176 then [29,41,37,1721,17,3049,67,223,10301,6961,179,2161,14419,151,16447,73,31,149,191,204143,62219,79,23] else [19,23,17,107,389,61,47,241,347,41,10177,1259,15331,29,71,31,14389]) else (if r < 178 then [37,23,19,59,13931,151,821,15289,68531,3691,173,31,251,29,34319,53,15823,953831,181] else (if r < 179 then [41,43,1699,163,17,23,11161,19,51059,103913,73,29629] else [19,41,23,17,59,191,239,53,37,4517,31,14143,2243,251,12163,977,306167,111539,1511,107,149])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [23,61,31,569,73,571,557,59,397,6199,107,479,947,7621,585551,343433,727,137] else [29,17,71,19,47,37,23,199,59,101,4079,41,137,43,293,2287,757,461,1889,401]) else (if r < 183 then [19,47,23,3851,677,5953,31,479,1013,13877,1033,11117,32531,727,29,9749,6661,679961,263,2311333,37] else (if r < 184 then [17,29,67,19,1619,109,71,227,43,113,14447,461,1091,251,4801,65437,1409,95087,499,587,677,353,103,23] else [19,41,1451,181,13217,307,139,36241,23,379,31,17,619]))) else (if r < 187 then (if r < 186 then [23,181,137,1213,2239,67,101,103,743,149,24371,2383,199,2273,234989] else [43,17,877,947,347,257,131,3041,97,7753,619,181,19,79,109,7853,407377]) else (if r < 188 then [19,37,269,167,41,277,101,719,191,23,29,139,40343,431,2860787] else (if r < 189 then [61,17,149,173,401,587,1733,43,101,113,79,19,41341,4621,89,139,29,23,135211,38767] else [17,311,23,107,19,37,193,3461,71,53,1093,61,4057,499,251,131731,347,27617,41,29])))) else (if r < 195 then (if r < 192 then (if r < 191 then [17,29,23,983,59,157,379,149,103,61,449,101,6761,97] else [23,53,113,541,73,17,463,563,151,31,43,68699,37,461011,2221]) else (if r < 193 then [17,23,67,19,101,37,137,461,41,211,139,547,59,107,61,983,1777,673,127,353,173,113,151009,88721,349,31,4637,503,3224453,4007] else (if r < 194 then [19,17,293,47,59,29,397,43,79,107,5059,137,139,191,48821,20357,14983,5081,173,476599,89] else [17,19,47,59,79,67,31,23,1601,1481,967,83,42017,71,1091,577,389,326147]))) else (if r < 197 then (if r < 196 then [23,19,83,73,43,41,179,29173,17,139,31,45757,47,101,10607,3779,59,15761,1153] else [29,23,17,47,41,241,233,197,43,269,5233,70183,601,149,37,1033,3389,277,86201]) else (if r < 198 then [71,43,79,233,83,61,59,173,503,2633,2113,571,53,41,2927,883,761,647,18043,107467,73,31,4703,17] else (if r < 199 then [53,17,23,19,181,31,29,71,1013,9173,317,227,461,41,5023] else [251,23,19,127,37,14591,439,59,409,181,71,6829,29,92369,977,2459])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [19,23,17,113,37,89,67,5273,683,36599,127,4591,401,281,4133,2267,3209,5471,149,59,1619,309121,61] else [19,17,23,31,593,1571,139,71,4703,79,43,2939,821,4789,4157,137,373,23603,101,491,853,241,2767]) else (if r < 203 then [31,19,317,2053,17,23,863,107,101,1423,349,2161] else (if r < 204 then [17,37,71,21839,167,211,6781,76379,443,331,31,7417,113,166561,293,4363309,701] else [17,19,47,73,307,1531,503,23,61,89,32183,6197,3907,42703,191,28087]))) else (if r < 207 then (if r < 206 then [43,31,17,23,19,79,257,14639,6079,463,139,3079,277,33479,37,5437,61,13829,839,137,53] else [29,19,157,523,17,2543,41,9649,373,5233,32203,1009,1949]) else (if r < 208 then [23,29,59,67,31,17,113,353,1733,47,73,15439,19,79,1429] else (if r < 209 then [19,23,71,17,523,547,89,67,131,103,31,47,2267,73,9623,43,179,59,3931,733099] else [19,37,227,107,857,113,613,293,211,59,89,17])))) else (if r < 215 then (if r < 212 then (if r < 211 then [43,487,1879,2953,29,6131,157,211,53,101,353,139,61,593,37,41,757,17,6911] else [23,19,17,89,449,29,13913,2473,283,18049,3623,2861,14519,43,173,54907,37549]) else (if r < 213 then [17,53,67,37,163,1181,419,19,1429,59,71,113,1789,1129,47,19427] else (if r < 214 then [47,23,19,17,29,137,271,83,541,43,67,211,4799,383,73,887,193,63317,199,9323,61,131,24767] else [19,2069,199,6607,349,2333,41,271,97,29,33533,71,79,31,419]))) else (if r < 217 then (if r < 216 then [43,17,349,73,191,419,67,1783,173,241,443,6389,61,57329,281,337,307,11777,604559,41] else [113,29,41,19,23,61,109,31,151,3359,281,59,239,167,419,283,569,773,271,433,43]) else (if r < 218 then [103,19,17,23,29,139,167,797,2297,3391,149,181,397,31,3187] else (if r < 219 then [17,23,79,41,1459,613,3301,229,127,67,109,1373,257,24821,71,104347,273073,61,31,2293] else [17,29,31,461,443,23,337,3793,281,47,19,79,53,13177,617,9437,303469,1427,103,2251])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [19,103,769,137,53,37,5197,67,101,41,43,3877,83,113,23] else [17,1163,41,167,53,191,113,127,367,233,1297,31,263,9721,59,34883,1429,23]) else (if r < 223 then [173,821,4349,179,19,59,31,53,41,2593,17,107,47,409,43,89,79,23,131,1489,61] else (if r < 224 then [17,19,23,199,4013,1181,887,1583,37,79,113,997,45343,5939] else [17,19,41,97,643,181,409,11243,6173,17807,37,81439,179,11119,210101,3739,903359,813577,4357]))) else (if r < 227 then (if r < 226 then [239,643,17,127,269,37,151,181,421,2381,61,23,26713,19,59] else [37,17,97,251,19,643,41,13147,59,73,271,149,1019,35951,21911,4481,1499,18671,29,47]) else (if r < 228 then [19,29,101,167,59,71,151,163,97,47,17,26597,58733,137,64901,988591] else (if r < 229 then [17,23,29,37,19,179,8287,419,151,1319,107,61,12841,193,1429,32831,353,71699,43,191] else [31,23,17,43,239,53,1483,601,79,8971,131,22621,283,401,463,5657,4957,585581])))) else (if r < 235 then (if r < 232 then (if r < 231 then [19,71,457,29,37,191,53,1153,41479,8117,17,12473,586909] else [17,47,29,31,701,41,971,353,1609,619,10289,101,43,23,40357,53,199,149]) else (if r < 233 then [41,67,167,2777,23,379,331,173,47,181,127,389,19,4241,17,487,59] else (if r < 234 then [19,29,41,43,23,67,31,59,283,4751,79,1069,35407,1619,829,619,167,59119,89,12799] else [47,43,29,17,19,1627,859,421,1097,709,79,137,131,383,271,349313,59,907,659,487]))) else (if r < 237 then (if r < 236 then [31,19,167,43,16187,84347,19571,34513,139,1367,349,67,23,17,1093,59] else [23,17,89,71,41,109,37,107,4621,2851,29,283,43,6529,12049,863,47,61,32029]) else (if r < 238 then [29,17,193,37,97,131,71,43,2729,151,41,73,631,6763] else (if r < 239 then [17,31,19,109,79,149,6151,41,277,173,8753,71,2311,36307,1801,113,3181,353179,23,73523,127] else [17,53,761,631,23567,101,23,61,2293,383,37,41,95467,151,229,107,97])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [23,31,1129,71,2161,83,19753,2333,659,79,189061,29,227,643,73,17,17659,5297] else [19,61,23,17,43,103,139,47,593,89,409,83,29,8017,210437,53,2539,41,59,2017,16411,67,9551]) else (if r < 243 then [17,83,281,19,109,487,97,313,4591,719,89,563,9697,59,32719,61,449,149,151] else (if r < 244 then [89,17,101,23,109,103,229,67,31,113,23531,397,19,29,8081,121369,59651,8117,935791,367] else [89,19,29,23,67,17,31,16103,37,2243,51679,197,113,467]))) else (if r < 247 then (if r < 246 then [29,23,17,19,43,397,3583,109,577,131,173,419,3671,13757,78787,727,18719,479951,37] else [19,17,43,29,23,59,71,109,1307,577,127,2711,31,10259,10159,523,211,103,457,179,7127]) else (if r < 248 then [191,1447,487,719,37,269,71,31,1361,293,17,643,16493,61,43133,59,131,163,62011] else (if r < 249 then [17,47,139,37,19,23,83,1201,79,8969,61,31,48121,1439,281,1392851] else [19,29,137,1721,499,17,25121,3593,283,809,6737,181,47,61])))) else (if r < 255 then (if r < 252 then (if r < 251 then [17,29,19,97,101,463,2053,11801,191,61,43661,4201,103,1033,23,1031,571,4231] else [29,19,17,719,659,4637,79,313,227,49207,4201,811,37,161839,787,67,631,1279,31]) else (if r < 253 then [29,37,53,139,47,12379,131,179,113,181,41,709,59,2069,28607,23,71,1223,75869,19] else (if r < 254 then [19,967,59,349,619,149,41,8287,157,11677,23,61,65851,53,29,43,17] else [23,29,67,53,1447,19,1033,43,971,31,1459,5939,293,103,2521,113,34687,719,19940117,6279227]))) else (if r < 257 then (if r < 256 then [31,1193,37,631,19,1663,409,41,12757,23827,23,251,1999,34607,151,347,17,1715537,565937] else [19,23,29,41,131,113,31,137,71,47,2099,18191,17,659,67,5119]) else (if r < 258 then [23,17,67,59,1733,61,3371,43,97,199,461,131,1031,211,227,271,157,113,19,233] else (if r < 259 then [23,29,47,83,1283,1997,31883,43,809,6047,491,166297,17,89,19,8779] else [43,31,101,661,37,9839,4703,3607,73,223,19,467,4799,47,67,277,523])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [17,19,23,269,9277,14747,12101,29,71,15971,2719,3617,337999,547] else [23,29,229,3259,73,419,211,5879,8293,41,26497,67,74887,521,83,173,37,100673,163,45959,149,3491,577]) else (if r < 263 then [17,19,37,29,47,499,331,151,6899,23,359,4243,107,15877,3137,199,137,59,73,181,14327,179,41,89,149,105337,256661] else (if r < 264 then [17,19,29,1583,709,71,43,1279,10711,31,2239,97,193,47,3301,2087] else [17,31,41,1601,2579,9521,67,4621,53,61,2833,19,3581,59,881,23957,107,163,39703,197759,317]))) else (if r < 267 then (if r < 266 then [17,131,223,587,61,23,10333,389,701,163,47,809,977,101,2333,859,3251,241,31,175811,92876519] else [19,47,113,59,547,73,3023,37,79,40993,24197,31,139,17,21433,3037,163,491,313,83]) else (if r < 268 then [29,23,53,113,71,139,1423,89,239,37,211,17,59,73,827,3203,19,31,397,541,277,4889] else (if r < 269 then [17,73,337,149,179,641,23,41,28961,1367,31,61,163,19,44203,757,439] else [23,19,67,349,17989,331,36073,41,83,29,1409])))) else (if r < 275 then (if r < 272 then (if r < 271 then [43,29,53,23,11969,20047,13903,20549,59,5647,257,4001,253109,47] else [47,239,23,19,31,137,37,1237,4751,163,593,43,683,6367,211,8059,727,59,29,367,1789,36353]) else (if r < 273 then [367,719,137,41,107,157,17,29,149,97,61,17029,317,59,1753,37,19,2011,109] else (if r < 274 then [43,31,71,251,1021,6043,59,19,3209,577,4049,32869,853,557,9719,547] else [17,37,29,31,61,9187,79,223,23,2557,331,4639]))) else (if r < 277 then (if r < 276 then [17,19,47,43,379,337,73,751,16447,31,23,1531,131,3697,59,107] else [17,23,547,181,37,10531,149,67,7607,85523,28081,5039]) else (if r < 278 then [17,19,211,79,2441,317,167,3433,1949,487,6269,31643,7069,29,47,283,10433] else (if r < 279 then [23,29,17,19,101,439,179,1481,433,2017,59,53,5527,114769,409,821,83,227,649813] else [29,23,17,79,43,19,53,71,4397,151,37,127,3167,47,1787,233,293,263,70379,4133,109,97])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [907,43,149,23,83,59393,29,117251,166349,4091,59,31] else [17,41,53,19,271,263,101,47,107,10271,37,241,71,17903,61,131,12809,23]) else (if r < 283 then [37,29,1103,1031,191,6637,23,17,43,1277,83,1979,59,1549,3089,19,71] else (if r < 284 then [41,17,43,59,29,53,37,709,23,347,151,47,83,647,677,317,251,997] else [19,23,47,59,17,29,1223,101,4243,157,28643,45413,45673,367,307,7297,31,1627,421,5851,311,41,113]))) else (if r < 287 then (if r < 286 then [17,23,19,271,43,3539,29,41,107,2543,139,12239,47,37,127,8093,2833,5477,73] else [59,499,127,577,43,23,31,419,173,19,17,53,672311,57283,73]) else (if r < 288 then [23,59,313,73,47,163,1049,43,29,41,95527,37,433,499,151,1217977] else (if r < 289 then [353,53,397,1493,47,20117,12227,10459,23,313,79] else [43,19,157,2459,29,41,307,911,9907,53813,12107,44249,33191,31,379787,2659])))) else (if r < 295 then (if r < 292 then (if r < 291 then [23,587,281,17,71,149,1181,5807,181,1373,1321,31,57839,19,631,89,75937,227,1129,10771] else [17,41,23,61,31,131,37,277,56239,53,73,5737,54629,77863,86243,3323,27961,742009]) else (if r < 293 then [17,19,47,71,113,37,31,64817,577,229,53,1907,61,67,829,9137,107,79] else (if r < 294 then [23,19,43,29,113,31,37,227,46573,89,857] else [17,337,233,97,23,59,257,2377,76163,74797,12011,31,199,443347,113,47]))) else (if r < 297 then (if r < 296 then [41,19,137,577,43,29,6089,113,283,89,36269,587,193,257,17,53,757] else [29,19,41,23,269,277,53,2383,139,379,863,853,167,97,179,12497,576943]) else (if r < 298 then [17,47,19,23,317,6529,5279,151,179,211,281,173,3413,23531,3527] else (if r < 299 then [23,17,19,269,9697,107,29,167,101,5693,6779,631,383] else [37,47,23,61,173,563,43,233,46747,127,19,1609,1291,31,168991,62791,529649,678593,797,67])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [19,41,17,53,181,89,137,23,3137,2797,21407,3947,97,563,211,5879,79,113,379,138497] else [17,43,29,103,1259,61,23,383,883,28123,20441,3469,647,547,71,34351,19,67073,53]) else (if r < 303 then [227,149,19,37,41,151,1307,257,71,97,191,71317,10529,13691,283] else (if r < 304 then [47,89,23,43,17,83,919,1051,14173,661,15091,29,73,137,109,19] else [19,17,67,1321,1123,389,73,3083,7069,29,47,1091,229,113,461,7793,359,68447,463,242413,5651,1609,41,15734063,8338021]))) else (if r < 307 then (if r < 306 then [37,31,491,797,29,167,43,17,149,47,103,50647,19,3923,61,313,67,53] else [17,19,23,103,131,10771,2473,199,163,5087,59,1609,149,107,53,127,401,29,109,24407]) else (if r < 308 then [17,337,67,53,29,197,19,131,38917,28759,2347,487,47,151,103,37,450707,193] else (if r < 309 then [887,821,401,9923,113,619,132151,4789,131,23,61,17,229] else [17,149,31,61,19,157,97,29,271,4751,23,89,263,10151,4049,7547,59,47,1231])))) else (if r < 315 then (if r < 312 then (if r < 311 then [29,17,79,223,53,23,103,43,25349,733,19,307,283,41,61] else [17,31,101,283,109,23,263,2591,41,1693,2221,5939,863,127,401,19,2791,353,137,67,103,379,2027411]) else (if r < 313 then [397,281,149,19,89,37,23,61,30763,29,233,41,17,311,97,197,101,109] else (if r < 314 then [19,43,47,11171,127,37,17,24623,15137,83] else [53,23,17,59,73,31,601,67,19,43,79,2221,499,41,563,2311,151,21701,157,2559229]))) else (if r < 317 then (if r < 316 then [19,17,47,1759,41,191,167,439,23,733,127,677,61,373,131,29,269,31,809,53,15823] else [17,31,113,137,23,1973,9439,19,919,443,29,9479,43]) else (if r < 318 then [31,19,23,89,17,227,109,11821,47,229,967,67] else (if r < 319 then [17,41,109,491,1987,47,2437,167,29,313,179,77017,23,389,16433,541,163,35171,10859,37,28559,43,19,95723,193] else [17,23,839,53,51427,61,223,194989,29,3851])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [17,19,59,79,107,97,157,83,23,67,31,331,733,4561,53,43,61,359,47,367,4211,57991,37,73] else [67,19,331,577,2803,2377,31,22921,47,17,53,167,547,211,48817,227,107,59]) else (if r < 323 then [37,31,43,461,557,271,4721,109,103,61,83,47,23,739,48487,929,41,3251,157,21859] else (if r < 324 then [17,3613,19,233,4673,257,37,691,145451,431,73,23,733] else [23,17,433,953,271,11689,67,3463,41,47,59,719,19,71,31,5021,127]))) else (if r < 327 then (if r < 326 then [19,31,61,17,43,673,79,18119,193,29,83,89113,457,79901] else [19,29,2213,12289,113,137,61,28879,409,31,287219,1201,173]) else (if r < 328 then [17,67,37,631,137,59,751,103,107,2953,1039,9587,1117,8803,242357] else (if r < 329 then [29,31,827,149,67,397,113,19927,109,41,271,2617,17,197,1721,2711,79,787] else [53,67,31,113,1801,23,103,821,1459,17,3511,1367,47,37,5273,293,73,71,193])))) else (if r < 335 then (if r < 332 then (if r < 331 then [23,31,17,137,19,1493,577,3691,43,20051,983,157,947,2347,20897,409,673,47,383107,105173] else [19,109,17,47,389,18289,12239,191,79,31,1723,43,103,56993,197,37]) else (if r < 333 then [17,29,31,97,101,19273,53,22303,1667,163,3623,1543,23,787,773,3257] else (if r < 334 then [17,19,149,53,29,283,59,37,229,46933,71,4363,139,23,15443,61,2371] else [19,41,43,227,67,787,181,877,239,89,743,79,17657,113,223,431,277,29,653,1741,257,376793,211,1316831,61,4651]))) else (if r < 337 then (if r < 336 then [29,67,17,41,43,193,73,103,1549,6781,367,19,37799,59,10061,257,33301] else [29,43,19,59,751,337,37,38149,33601,163,211,15727,17,1789,947,101]) else (if r < 338 then [17,547,19,4003,23,211,29,311,977,113,461] else (if r < 339 then [47,19,17,23,29,113,35869,1163] else [31,101,607,6763,137,163,503,2663,61,977,17,43,2437,8863,47,691,1021,353,71])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [19,17,47,23,61,67,2617,3041,73,139,2423,16661,53993,151,317,331] else [23,41,17,71,109,137,37,1049,41491,7253,3989,61]) else (if r < 343 then [19,29,79,67,47,379,1847,17,53,263,23,787,293,93179,97,71,587,1637] else (if r < 344 then [19,61,23,101,31,1567,17,8243,137,21991,4451,53,67,587,167,157,331,751,47,29,4337] else [23,17,29,751,191,1429,47,223,109,103,9007,2777,163,379,151,659,71,877,5711,46817,499507,107]))) else (if r < 347 then (if r < 346 then [29,17,19,131,9871] else [23,17,179,31,593,223,43,1823,1019,101,97,3203,3407,409,149,373,1523,191,1087,857,13691,67,19,19259,103,542797,29,59,421]) else (if r < 348 then [61,151,383,59,4751,19,191,67,21433,28949,307,36629,127,79,193,29,449,271] else (if r < 349 then [17,47,433,127,1109,59,1231,23,571,61,73,41,51871,2293,31,155579,19,101] else [31,17,173,41,71,349,47,2039,59,41131,43591,213589,283,67])))) else (if r < 355 then (if r < 352 then (if r < 351 then [53,19,47,239,617,349,541,229,3593,71,8429,43,113,56611,45137,191,31,150979,251,3359,701] else [23,67,59,967,211,19,47,41,73,719,31,71,61,53,1009,12569,43]) else (if r < 353 then [23,41,37,17,19,73,89,211,29,677,97,67,20477,1733,887,9241,4001,1009,113,109,2203,11617,181,31,631,1979,421] else (if r < 354 then [23,31,181,9041,19,89,37967,29,307,17,67,107,1949,157,1373,2441] else [59,17,23,19,41,457,887,31,349,1103,53,10289,1033,89,61,389]))) else (if r < 357 then (if r < 356 then [17,103,127,29,179,19,41,773,37,647,113,43,1121993] else [17,127,151,103,37,43,41,19,64693,3323,743,317,89,797,197,47,1117,82889,661,20333]) else (if r < 358 then [59,17,2767,349,191,541,937,599,373,41,83,31,43,32411,163,617,773,3449,29,15641,743,911,61,503] else (if r < 359 then [31,29,89,73,1759,1021,53,23,61,2777,43,911,17,174527] else [23,41,17,29,53,97,331,79,419,61,6301,19,761,27061,73,1523,37,1026331])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [17,47,23,19,317,2333,29,887,457,67,41,1237,41113,37,109,7283,31,223,1875833] else [17,101,29,61,233,71,37,859,9791,41,307,239,1303,257,1069,3769,103,23,173]) else (if r < 363 then [19,41,199,113,137,127,131,53,251,1439,17] else (if r < 364 then [37,23,43,283,19,439,787,2609,857,2423,6581,149,1303,2383,59,971,1009,641,41,4397,271,29] else [17,23,571,12107,1471,12251,15761,349,79,67,4813,29,967,43,32377,211,1303]))) else (if r < 367 then (if r < 366 then [257,739,67,9103,263,29,31,19,13523,27793,479,179,659,17,379] else [17,23,1367,2113,3719,157,37,149,179,997,19,1709,31,151,863,1291,101,4507,239,1187,523,53,269]) else (if r < 368 then [17,19,53,23,61,251,293,523,43,67,139,83843] else (if r < 369 then [17,23,67,31,659,3299,71,29,607,101,107,61253,15971,521,181,137,53,59] else [19,37,17,83,131,29,1429,7331,10069,283,3671,23,1249,1667,47,23561,41,139,36341,1721,1451])))) else (if r < 375 then (if r < 372 then (if r < 371 then [29,73,131,1063,9067,439,1571,61,83,42487,409,349,31,17] else [23,887,31,79,47,257,601,337,103,571,67,17,19,604001]) else (if r < 373 then [29,61,41,439,131,23,12263,1109,277,599,229,37,17,89,257,607,3733,28579,31,863] else (if r < 374 then [17,19,1289,359,83,20231,113,41491,3967,6947] else [17,59,43,31,2753,71,10247,131,373,10259,109,13177,1049,24133]))) else (if r < 377 then (if r < 376 then [19,41,53,673,199,67,103,19889,17029,29,599,47,1597,701,17,59,383] else [19,29,43,23,271,137,257,2971,1381,163,17,14843,1741,4013,61,491,173,217337,67,439,151,2557,56479,6823]) else (if r < 378 then [89,59,47,43,173,149,53,1697,19,23,29,103,3299,431,251,89227] else (if r < 379 then [23,17,37,149,239,677,271,419,3967,73,59,31,43,53,113,4423,1571,19,883,34919,331,36583,3259] else [37,43,17,29,97,173,3389,113,107,1231,233,139,1291,31,73,19,9689,353,479,1103,4457,1409,4099,12959,167,41,7109])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [23,317,461,17,491,157,31,41,3413,73,1423,359,103903,101,1402309] else [17,19,223,227,14639,523,383,14387,89,263,31,47,181,3389,131,21521,61]) else (if r < 383 then [61,23,53,211,859,43,113,19,69593,31,58427,83,182603,97,2399,37,2339] else (if r < 384 then [31,17,23,29,2707,59,2609,163,47,71,1451,61,14149,677,109,149,37,1637,2897,1171] else [31,677,283,4243,463,173,277,23,569,107,47,41,8573,19,79,347,182803,17,193]))) else (if r < 387 then (if r < 386 then [19,47,151,17,23,991,43,197,673,293,79,53,317,88747,83,109,97,71,9689] else [31,37,47,53,367,193,83,101,5717,179,6263,313,19,1151,61,43,271]) else (if r < 388 then [43,17,53,23,29,71,911,173,881,1259,79,229,557,239,64853,41,73] else (if r < 389 then [23,41,227,17,1009,89,113,577,2273,19,193,6263,60943,27551] else [23,31,41,29,113,71,227,421,1741,89,53,17,79,19,101,257,50329,107,827,991])))) else (if r < 395 then (if r < 392 then (if r < 391 then [17,47,23,19,29,71,61,43,15193,37,11071,41,151,1733,223,809,2358893] else [107,31,191,17,19,89,23,3697,1381,7901,1277,59,157,103,463]) else (if r < 393 then [23,37,31,17,113,73,139,281,3371,78191,22273,29,1979,13873,3301,9349,587] else (if r < 394 then [17,29,53,1567,137,23,71,139,31,929,8747,89,5839,467,65951,5153,149,1481] else [17,47,19,23,419,79,6473,1997,103,181,31,71,53051,67,233,53]))) else (if r < 397 then (if r < 396 then [17,29,47,1871,3769,2549,54101,36931,19,2297,89,23,4157,24841,73,77359,313,33749,71] else [17,307,41,8693,409,73,601,29,1009,31,107,43,11437,1753,23,38231,131]) else (if r < 398 then [53,19,23,37,1033,227,59,79,1667,67,2339,5273,62939,31,17,11839,223] else (if r < 399 then [67,61,29,17,23,19,193,31,577,523,6577,4057,5039,12323,41399,53,5309,587] else [19,31,17,37,199,43,229,3313,1997,23,439,127,71,293,89,257,151,557])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [43,17,19,181,7079,2971,463,4517,127,131,1949,443,67,31] else [17,59,109,181,29,4813,313,41,19,83,353,1493,1847,71,67,137,89,1471]) else (if r < 403 then [23,317,59,241,83,1307,67,41,857,10627,397,53,22259,12611,229,29,139] else (if r < 404 then [59,41,19,113,8237,521,31,43,157,97,563,17,191461,127,691,328579,29741] else [19,29,71,149,23,53,113,1103,109,1429,409,43,313,193,3623821,743]))) else (if r < 407 then (if r < 406 then [17,709,113,1069,31,43,139,239,6257,67,37,277,6269,29,1627,23,373] else [19,29,53,17,131,163,139,89,173,43,6337,337,30431,691,3593,42643,277]) else (if r < 408 then [41,181,179,3767,239,733,9719,71,89,6007,29,229,647,61,33773,317,23,53] else (if r < 409 then [19,17,43,673,47,181,1493,8779,313,191,29,109,317,162839,211663,41] else [17,73,757,109,41,47,479,103,1759,101,29,157,83,31,376283,23,20897,202799,43,31013,283])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,113,71,167,59,89,37,137,29,1879,104123,1109,2801,6863,383813,67,79] else [19,29,17,953,59,23,251,12689,157,421,521,17317,113,89,881539,6779]) else (if r < 413 then [23,37,31,67,43,811,631,17,443,271,457,307,1049,131,19,10939,41,18097,401,449,83,127] else (if r < 414 then [19,367,23,43,29,157,211,1699,4211,37,1987,21739] else [17,37,47,23,773,29,79,761,97,111973,89,103,44071,71,617,137,59,181,19,487]))) else (if r < 417 then (if r < 416 then [37,23,17,89,271,197,449,103,1699,1229,613,61,13627,647,593,373,239,1091] else [17,167,4051,89,53,4261,19,23,31,173,191,45853,37]) else (if r < 418 then [19,29,31,1171,23,211,1033,37,8233,71,631,587,17,6361,523,113,43,3373,180751,151,53] else (if r < 419 then [19,17,317,4451,1013,83,31,457,379,167,127,613,991,113,1987,193,41] else [19,251,1033,419,79,15919,7027,359,17183,397,13451,43,17,167,41,1493])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [101,17,19,73,409,37,29,109,127,61,179,167,14821,43,173,59,20681] else [37,41,151,29,2251,359,271,1987,31,547,433,61,71,467,113,157,40699,3727,173,19,159701]) else (if r < 423 then [17,29,19,53,173,43,269,23,188533,607,37,41,389] else (if r < 424 then [31,43,17,79,41,6269,101,22067,1543,7703,137,53,29,1213,19,3637,167,227] else [41,19,167,67,467,7583,5647,13417,64271,59,2069,17,439,157,31,47]))) else (if r < 427 then (if r < 426 then [17,19,89,409,59,29,5659,263,24611,53,3121,677,179,15173,1381,161411,12497,277331,61,1061] else [23,17,67,53,109,223,1297,2099,19801,47,379,35081,59,587,8081,43]) else (if r < 428 then [59,109,23,67,683,73,3037,677,17,2969,43,953,1013,19,110261,71,29,263,53] else (if r < 429 then [37,17,29,1129,2083,389,31,89,19,181,53,73,85847,41,10607,23,367,127,8233,331,219707,5510573] else [47,17,83,37,31,19,41,877,463,101,2411,43,223,23,311,383,66697,1091])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,53,17,1039,2843,41,73,29,167,47,173,499,331,109,163,23,357563,157] else [29,163,19,31,373,17,211,10837,659,3313,313,1097,587]) else (if r < 433 then [19,109,17,53,47,5749,11159,3947,223,83,827,59,73,193,127,89917,157523,197,227,23,38039,911,10663] else (if r < 434 then [19,41,241,31,29,113,61,647,53,17,2549,47,83,661,421,503] else [19,23,37,257,59,1289,179,14173,83,71,73,4297,733,43]))) else (if r < 437 then (if r < 436 then [17,31,29,19,229,281,191,4051] else [19,17,43,41,37,373,853,233,8527,97,79,619,269,47,83,10909]) else (if r < 438 then [23,17,97,19,29,277,101,59,41,22153,31,17341,6581,43,47,83,419] else (if r < 439 then [17,37,29,47,43,19,89,5471,1753,6659,79,2719,2063,61,157,10429,223,479,41,53,457,22037,1873,308801,359] else [23,19,17,47,31,71,127,1381,89,43,269,73,659,911,27823,383,983])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,29,37,23,17,199,43,107,59,1933,137,31,719,2251,11593,149,41,1801,13331] else [23,17,37,29,19,1217,313,271,557,79,42649,109,23039,83,439,73,4297,257,34457]) else (if r < 443 then [23,47,173,29,127,101,2819,17,389,37,211,647,257] else (if r < 444 then [29,19,17,59,277,23,101,53,13337,313] else [23,139,617,47,421,6221,73,397,17,67,4159,107,29753,6959,251,5569,163987,19,97,1341581]))) else (if r < 447 then (if r < 446 then [17,31,41,139,653,43,587,487,97,461,2671,2549,257,787,5749,33629,47] else [83,61,37,131,19,3539,73,6959,89,1499,757,30871,151,2333,101,71,181,1693,3833,257]) else (if r < 448 then [83,17,59,71,47,293,6779,67,223,3643,3989,251,37,239,31,149,881,73,2293,3793,13070221] else (if r < 449 then [19,787,2591,4877,1741,521,1721,2003,47,23,55787,40039,967,89,67,503,211,43093,97,293,491,223,991] else [283,31,29,107,571,151,499,2293,1493,1307,53,17327,4691,263,127,36629,23,13729,16529,373,401,9871,37,73,193,383])))) else (if r < 455 then (if r < 452 then (if r < 451 then [19,47,227,239,2851,23,79,53,107,61,135119,433,31,2039,823,67,59] else [19,113,31,263,439,29,2351,181,23,17,59,127,61,53,101,3229]) else (if r < 453 then [19,17,31,227,47,223,113,97,317,263,4397,59,631,18757,27551,3259,41,199,587] else (if r < 454 then [37,29,79,107,19,8923,809,47,487,2389,12703,104923123] else [197,23,109,1627,643,19,4421,727,50047,73,239,47189,17,89,1709,103,307]))) else (if r < 457 then (if r < 456 then [17,23,53,83,29,61,1873,197,73,50329,19,107,127,71,233,193,1901,179,3391,18583] else [19,17,43,31,179,29,23,37,491,487,61,2663,3191,23819,229,41,1019,57389,107,853,7207,59,26627]) else (if r < 458 then [31,23,47,29,193,353,89,17,1459,71,1187,64033,19,43,72823,431,4513,3109,7703,59,61,5416303] else (if r < 459 then [47,23,17,29,971,9311,83,25463,5647,877,341491,109537,299329,145177,61,14441533] else [41,23,691,67,53,17,103,997,71,6007,101,1723,8867,29,467,16553,107,73,1103,191,389,601,89,859])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [17,19,23,179,29,7951,691,14923,31,163,419,149,379,7039] else [19,17,37,29,811,53,677,1721,107,23,251,73,571,31,244379,41,43,6481]) else (if r < 463 then [17,101,911,2423,2693,79,3361,1279,229,43,113,41,6211,59,433,211,131849,5107,55823,227,701,2351] else (if r < 464 then [19,79,2003,157,101,71,23,109,3089,19381,3187,369659,379,131,539687,233341,29,61] else [19,71,17,79,23,17681,59,67,149,47,1237,19139,829,37,44129,366917,89,12799]))) else (if r < 467 then (if r < 466 then [47,19,709,157,41,179,457,137,31,29,71,31729,23,173,1103,997,17,3917] else [127,89,37,17,149,293,17713,1613,2053,107,191,541,31,311,19]) else (if r < 468 then [23,79,1447,1013,37,223,383,293,17,47,3217,2393,43,127,821,103,563,31,73,1321,191,1987693] else (if r < 469 then [29,17,79,337,163,5479,67,569,167,103,14947,2267,419,311,49547,6271,83] else [23,17,31,313,41,1069,311,293,19,53077,661,1187,1117,1879,43,29,604733,191089,317])))) else (if r < 475 then (if r < 472 then (if r < 471 then [31,17,23,19,73,97,59,479,151,83,39791,41,72649,53,89,251,165569,47,7351] else [19,17,79,23,127,251,331,5189,43,347,4211,353,281,3911,10159,113,53,67,271483,461,47]) else (if r < 473 then [31,37,41,127,67,449,43,467,4657,4507,19,17,347,69383,59,2179,123049,431,89] else (if r < 474 then [17,19,23,101,41,269,53,1459,113,37,1321,12401,223,2927,239,28439,619,691,181,107,929,559201,2791] else [29,53,23,59,1721,1223,211,137,31,71,3517,661,443,1031,41,431,83,347731,3019,17,79]))) else (if r < 477 then (if r < 476 then [29,23,37,17,337,773,353,199,45497,28649,71,269,857,47,61,113899,107,59,97,113,149] else [29,47,79,53,151,3109,23,15887,19,157,61,3853,193,197,277,17,44279,367]) else (if r < 478 then [59,17027,1931,67,2267,61,991,31,461,47,283] else (if r < 479 then [17,23,613,383,29,599,37,67,1321,19,97,113,28687,881,3313,227,1277,1889,49991,197,313,53] else [17,59,19,71,1667,601,487,12163,14537,2111,353,1171,89,107,179,23,31])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [37,17,29,19,89,73,1009,1627,241,109,2591,613] else [17,19,163,2251,53,83,7283,1607,29,607,41,9161,571,281,3259]) else (if r < 483 then [47,223,29,191,83,193,127,19319,499,1301,23,31,146647,69439,79,17,1392763] else (if r < 484 then [127,19,23,47,491,71,53,109,29,31,9281,10939,41,26111] else [17,19,23,43,83,59,157,337,109,97,79,3271,137,29,26399,215141,251,61,193]))) else (if r < 487 then (if r < 486 then [23,29,17,37,32707,53,151,317,223,102259,101,773,311,227,1543] else [17,83,61,41,487,8819,17737,353,37,23,59,223,101]) else (if r < 488 then [19,23,73,12919,83,97,1753,41,31,5881,17,15973,15161,47,863,233,139,71,3163,9172363] else (if r < 489 then [19,17,23,37,139,41,67,4973,29,53,353,113,13757,59,31,47,239] else [19,73,17,29,163,97,37,113,2689,59,193,10457,197,47,41,1453,421,251473])))) else (if r < 495 then (if r < 492 then (if r < 491 then [41,43,101,761,23,1129,3301,53,461,59,241,26557,151] else [19,23,43,17,499,137,73,317,3931,67,5399,1549,1511,31,61,19259,37,47,284701,449,103]) else (if r < 493 then [19,29,43,41,191,11731,499,1051,811,4219,239,521,151,197,89,73,311,37,49171,1768747,316321,149] else (if r < 494 then [17,41,19,83,157,163,977,1123,71,2917,22159,431,1223,257,92791,67,37,6971,9137,61,373,15361,53939,805061,137,20743,751] else [1181,47,241,149,97,7193,523,9067,19,31,23761,79,101,643,6563,267593,127,61,95189,1741,503,2398553,37]))) else (if r < 497 then (if r < 496 then [19,89,701,5821,23,163,73,2927,2543,269,1913,67,223,13963,61,541,59] else [17,19,631,71,3511,7573,419,83,16231,5099,43,83063,331]) else (if r < 498 then [17,23,149,37,31,41,229,73,1399,29,389,8741,19,127] else (if r < 499 then [17,19,29,241,3833,113,1777,349,12979,47,73,48497,23,61] else [23,47,101,881,971,41,29,397,113,19,10613,83,659,1907,17,96757,503,223,661,59,109,23459])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [17,19,23,43,47,137,2273,547,83,67,421,55819,11047,103,373,433,464753,29669] else [59,17,19,2731,1087,557,269,107,5683,12697,1667,67,2179,43,3167,109]) else (if r < 503 then [19,37,79,97,2647,17,107,127,1499,109,53,67,173,11981] else [23,19,83,2707,17,193,9497,2137,379,947,43711,1583,1487,1489,47389,349,653,37,443867,139,10243,29])) else (if r < 506 then (if r < 505 then [23,17,31,61,37,3229,71,277,59,17957,103,7993,41,47,19,29] else [71,23,73,19,79,37,241,113,11779,31,8101,7417,593,199,43,127,17,421,1801]) else (if r < 507 then [31,17,139,41,1109,97,4001,2953,197,4783,347,367,149] else (if r < 508 then [17,19,211,23,4027,2309,157,7537,179,37,89,653,31,53,47,109] else []))))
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

/-- Encode the audit ceiling by its small multiple of the standard bound. -/
private def quote (s : State) (start multiple cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Option Offer :=
  some (quoteOffer s (if start=0 then massCut s else start)
    (multiple*threshold s+1) cutoff scale three overrides)

/-- Decode a squarefree product of available primes from its position mask. -/
private def productBits : List ℕ → ℕ → ℕ
  | [],_ => 1
  | p::ps,w => (if w%2=1 then p else 1)*productBits ps (w/2)

private def unpackPrices (expand : ℕ → ℕ) (width : ℕ) : List ℕ → ℕ → List (ℕ×ℕ)
  | [],_ => []
  | q::qs,t => (q,expand (t%2^width)) :: unpackPrices expand width qs (t >>> width)

/-- Every decoded offer passes through the same mathematical checker. Its
cutoff is either the mass bound or one of the generated shifted primes. -/
private def unpackOffer (s : State) (word : ℕ) : Offer :=
  let two := word%1024
  let threePower := (word >>> 10)%4
  let merPower := (word >>> 12)%256
  let multId := (word >>> 20)%4
  let bits := (word >>> 22)%256
  let width := (word >>> 30)%512
  let rest := word >>> 39
  let key := rest%2^s.free.length
  let prices := rest >>> s.free.length
  let h := (if multId=0 then 2 else if multId=1 then 3 else if multId=2 then 4 else 12)*threshold s+1
  let k := if two=0 then massCut s else 2^two*3^threePower*productBits s.free key-1
  let m := if merPower=0 then h else 2^merPower-2
  let denom := h*(2^bits)
  let expand := fun a => if a=0 then (2*unit+h-1)/h else (a*unit+denom-1)/denom
  ⟨k,h,m,expand (prices%2^width),unpackPrices expand width s.free (prices >>> width)⟩

private def wordPick (s : State) (modulus : ℕ) (rows : List (ℕ×ℕ)) : Option Offer :=
  (rows.lookup (s.den%modulus)).map (unpackOffer s)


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
    (done : smartWalk witness pick (fun t => front.contains t) 33 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 33 s done C ha Q fit

private def state0 : State := follow initial [19,31,43,1663]
private def pick0 (s : State) : Option Offer := wordPick s 262139 [(183090,0xdb8000c0413011),(149331,0x190601200014041f000),(76639,0x281693c808014041f007),(7928,0xf2cca08014041f003),(68569,0x3980fc840201c071f003),(214725,0x100a18000814041f00f),(245224,0x2f01dcf80001c0a1f000),(225965,0x1effd7400014081f000),(211327,0x6ca1200014041f000),(107470,0xff93000810041f014),(257148,0x13053400014041f000),(207672,0x84000be000018061f000),(197695,0x580a505000014041f000),(39374,0xab37810014041f001),(145080,0xfd0000810041f010),(54341,0x4a000a50a800018061f000),(112464,0x180618c9a800014041f000),(147791,0xc90000100411000),(204711,0x150000e000140413011),(19548,0x12039c040140613005),(29322,0x2836730000014041f013),(227540,0x4dc260e11fc6d96f000302c131f005),(15190,0x5006d3a000018061f000),(200622,0x1e01e1608010041f005),(170073,0x192cc08014041f003),(1759,0x368001ca0004014041f007),(70408,0x602cd0020014041f001),(148380,0x2584288a0b0003020071f005),(10016,0x18f08008014041f005),(50820,0x7b102c003018061f003),(208613,0x422a7020014041f003),(112453,0x2cc8804014041f009),(46849,0x882452803014041f005),(175997,0x79b6440013a559000402c2013005),(52725,0x12000ee048100413001),(19779,0x15c004d06fc0000201213000),(48442,0x9606080100411003),(256242,0xa1d4a000100411000)]
private def state1 : State := follow initial [19,31,43,3967,5167]
private def pick1 (s : State) : Option Offer := wordPick s 32749 [(11645,0x240974d4000180713000),(26403,0x13298e000140413011),(6478,0x922c000110000000200a1f000),(12317,0x86000401c0713001),(12373,0x877020100413005),(11003,0x1184000014041f013),(13785,0x70014a020014041f001),(21679,0x21246005001818041f005),(26260,0x1c0003463001814041f003),(10521,0x7b2160000000818061f007),(31431,0x4a4080140613001),(15285,0x1010eb6fa592a00040302213005),(17720,0x143d0100140613001),(28525,0x140002268800014041f000),(4693,0x7581a80001c1011000),(16144,0x6d66040100411001),(10440,0xc00b186c8e00001c0b13000)]
private def state2 : State := follow initial [19,31,61,151,1663]
private def pick2 (s : State) : Option Offer := wordPick s 32749 [(22100,0x28000100413011),(6160,0x1f0024000140613000),(25748,0x110c0c0028100411006),(3617,0x30140a2c00014041f013),(11204,0x181615401010041f00b),(23498,0x64c00f7820014041f003),(22133,0x2bc02e804010041f00b),(22680,0x2100009c00000101c061f00b),(2359,0x6c80d6800014041f000),(11298,0x218800200270e00181c061f006),(226,0x240007df2802818061f003),(29322,0x5000f34400814041f011),(23060,0xa000662c00014041f000),(14101,0x62d8e69001014041f010),(23672,0x2400196a0002814041f006),(12677,0x680043800014041f000),(1230,0x1a00026a363000018081f000),(16842,0x1de000000100413011),(25791,0x18086300000180613011),(2134,0x501a8000010180613005),(16517,0x901e0a80010140613005),(12591,0x220d14000002014041f003),(18398,0x33e578c00089d865a000000000000038221f000),(12904,0x180982000000014041f000),(18688,0x29ac52850000180613000),(3492,0x2de000100413011),(32657,0xc34fe180001c0a13000),(13006,0xdde00000100413000),(32272,0xfb23d280001c0a11000),(15746,0xe8008000050140411002),(15118,0x22002ca040140411001)]
private def state3 : State := follow initial [19,31,61,151,1951,4831,8191,14143,15607,113143]
private def pick3 (s : State) : Option Offer := wordPick s 16381 [(11774,0x1949000020140613005),(8706,0x2c81b00000014041f013),(10801,0xcc00280a004814041f002),(13500,0x14000010018041f001),(8020,0x3a9300003002014041f007),(13205,0x8940000020018041f001),(13830,0x2e06a4004810014041f001),(12381,0x20c04c000014041f013),(4522,0xaae00083a88304180000034201f000),(13144,0x9700000001014041f007),(9022,0xc00922800a00801c061f001),(12800,0x110000080140613001)]
private def state4 : State := follow initial [19,31,61,151,1951,4831,8191,14143]
private def pick4 (s : State) : Option Offer := wordPick s 32749 [(23186,0x86655040100411001),(20201,0xc0a800010140413005),(8621,0x5413000020140813005),(8456,0x7800090000014041f013),(23794,0x110e0000000018041f013),(11715,0x14001e00010041f000),(6342,0x5800c8000014041f013),(22184,0x27200000020018041f001),(19835,0x4500014000000401c061f003),(3838,0xb018008000014041f000),(16248,0x3c0002400010014041f001),(16745,0x260381403804014041f005),(7746,0x1f8280000001014041f007),(9697,0x1397a2c0000000018061f000),(10680,0xe0000000040140613005),(13649,0x79080010100413005),(19530,0x2d10000020140613005),(31022,0xa800040140613001),(19713,0x9ac0000140413011),(17314,0xa00400020140413005),(18186,0x1459c0000018043d000),(7173,0x5d8e00e000018081f013),(32605,0x1101348000000001c081f000),(14164,0x1c0828075000014041f000),(12804,0xb850500010041f013),(23144,0x9937324854850000030201f013),(15230,0x541882a000014041f000),(4770,0x880020140413005),(4863,0x260e98000002814041f002),(10497,0x13c78000801c081f001),(31766,0x2bc1c15c00010041f000)]
private def state5 : State := follow initial [19,31,61,151,1951,4831]
private def pick5 (s : State) : Option Offer := wordPick s 4093 [(2333,0xe990080100411001),(975,0xaaa9000100413011),(2579,0x9942bbf00001c0713000),(2996,0x4ed0000048140611002),(2637,0x928a018140413002),(842,0x1c3001ac0010241213007),(3551,0x2c080140613001),(445,0x152010100413005),(1174,0xa0364100140613001),(1890,0x6003008100413005),(1721,0x7f800000140613000),(3108,0xcc176038100411003),(3414,0x1a20280000140413011),(983,0x274e654b45c1980000241213000),(2961,0xee000100413000),(2660,0xccd54038100411003),(2672,0x608a800810041f010),(126,0x2d5c003c01014041f00b),(2524,0x78000000818041f00b),(1737,0xa1401602810041f004),(693,0x8890002280801c081f001),(3055,0x1731ce030140411006),(3076,0x156b80000000201211000)]
private def state6 : State := follow initial [19,31,61,271,487,607,8191,19423,34687,131071,262111]
private def pick6 (s : State) : Option Offer := wordPick s 32749 [(25604,0x78000d4003014041f007),(16134,0x423802802818041f003),(9583,0x6e200f55d009018081f001),(9340,0x12a180a04010041f005),(6344,0x9680000004814041f002),(7365,0x4a00028a0004018041f005),(16924,0x12af32e08010041f003),(2841,0x143a492e803018081f001),(24181,0x28001380e805018061f001),(31690,0x92005bd80010200b1f00f),(29248,0x380f5201ecba040018061f001),(16501,0x2b40340004010041f005),(25107,0x29e000000002014041f009),(22157,0x241ae000814061f01a),(13976,0x2993001850a0000401c061f005),(26197,0x1469814a0010014041f003),(12675,0x20004823e08be00181c071f010),(30849,0x6c4a3800d0c98c003020071f003),(10580,0x131028a300009018041f003),(12380,0x341e1000024002018061f009),(29911,0x3c01c26400810041f01a),(21601,0xa80015000000818061f01a),(30260,0x280680a56803014041f001)]
private def state7 : State := follow initial [19,31,61,271,487,607,8191,19423,34687]
private def pick7 (s : State) : Option Offer := wordPick s 32749 [(8824,0x12cc0028100413006),(6820,0x704d6f2800014041f013),(19918,0x14f872923400bf480009024121f003),(11340,0x140028118808014041f005),(22990,0x174050000001814041f006),(4539,0x24802a0000000081c081f007),(14839,0x3a000dec0004018061f005),(30497,0x18016800001018081f009),(3438,0x1560e2c00014041f013),(26495,0x3c0494002801014041f007),(7182,0x53260030000101c061f005),(3644,0x600d600004014041f003),(17242,0x320039004010014041f001),(17228,0x948005002818041f003),(14449,0x198026ae0002020101f009),(6032,0x1f858801814041f007),(3273,0xf92b81c8c994003018061f007),(23509,0x28180004b0000001c061f000),(22430,0x1d2318003001014041f007),(2298,0x19201d004008014041f001),(14832,0x11ca8000002814041f002),(29958,0xdf36a00010041f013),(12753,0x378c00014041f013),(28110,0x14fa9800014041f013),(14023,0x2457a003014041f007),(24348,0xc0629760004814041f002),(2590,0x360024a54805014041f001),(7054,0x3d0e00014041f013),(8677,0x12000a1618600281c061f001),(5801,0x180454080003014041f007),(16511,0x53405b9400014041f000),(26070,0x580010140613005),(2088,0x1fe0100100813001),(4145,0xa0a040100613001),(16446,0x2c1c2fd400010041f000),(27555,0x90000100413000)]
private def state8 : State := follow initial [19,31,61,271,487,607,8191,19423]
private def pick8 (s : State) : Option Offer := wordPick s 32749 [(22040,0x198aaaa000100413011),(3037,0x6809c00280181c0713006),(31281,0xe800b02c08014041f007),(12556,0x383a000000014041f000),(28341,0x64001d00b9000020071f000),(13916,0x788020100413005),(19299,0x980b2005001400001c061f000),(20417,0x242200002010041f00f),(30539,0x9540000000002550008028201f00b),(24354,0xb000018140613001),(18554,0xd80038e0000180713000),(10215,0x9210040140413003),(3340,0x60800020100413005),(21257,0x381300000014041f013),(1816,0xf768000000000820101f007),(6053,0xc0db0006000014041f000),(22067,0x225003c00008014041f003),(26854,0x601f600000014041f000),(28296,0x126582000014041f000),(4472,0x2cf0000000140613000),(12898,0x1e0000018180613006),(22130,0x19000020140613005),(26710,0x120002e00014041f013),(4127,0xc440700000814041f007),(11893,0x4a2e202a0008018061f001),(24772,0xa008100413005),(24311,0xc4000018180613006),(9873,0xfe00000100413011),(19997,0x14000040140413003),(1480,0x1b9450000180613000),(15550,0x2011e68e1cb40a7cee000000302013000)]
private def state9 : State := follow initial [19,31,61,271,487,607,8191]
private def pick9 (s : State) : Option Offer := wordPick s 32749 [(32380,0x13035a040140613005),(8848,0x607eb00010041f000),(5074,0xc0420000001818041f007),(17552,0x29fe039c10014041f001),(27669,0x1ba052800014041f000),(31124,0x7e4000cdb934020020071f001),(16827,0xb382733808014041f005),(21205,0x1a0c80002803014041f005),(3212,0x18019280001814041f009),(29954,0x40a7020000140413011),(19624,0x29780030a004018081f007),(18503,0x346601bb13f7e00481c101f006),(3931,0x6dd82b002b002020101f007),(933,0xd200040004014041f007),(15901,0xb568473a42780000030201f000),(24060,0x9e80000014041f013),(19902,0x23804c1428000201c061f007),(11647,0xda900000018200713006),(19393,0x228038000814041f007),(21280,0x7d00470083004020071f003),(9211,0x801883861200001c061f000),(657,0x1a001f200000014041f000),(29951,0x380d3008140613005),(19618,0x2ed8e60884884e6000028302013006),(28680,0xa015b0050000180613000),(13286,0x4a80d8a800014041f013),(6909,0x4026704000014041f000),(1177,0x2d501408814041f001),(30280,0x2d00000d4003014041f007),(16813,0x100a00c3804818041f001),(3882,0xf00c000b18abd043340000038231f000),(15934,0x13800000004818041f002),(5189,0xa0a018100413006),(9769,0x1278412000024004820071f002),(4798,0x7f00010041f000),(9938,0x98d000100413011),(24872,0xa050280c0413006),(28802,0x1e9df0000100413000),(2044,0x101010050100411003),(9383,0x11318000140413000)]
private def state10 : State := follow initial [19,31,61,271,487]
private def pick10 (s : State) : Option Offer := wordPick s 8191 [(4019,0x2db541002020100d005),(3664,0x1c03e4000140613011),(6453,0x181152e09010041f003),(4038,0xba100f0001818081f010),(1286,0x2c0294003014041f007),(7414,0xd80c602014041f001),(5878,0x2c1b579800010041f000),(4794,0x26c7c70010201213009),(6806,0x2267980040140411005),(5387,0x1610010000180613011),(7086,0x801c040140613003),(6100,0xa52bd00e810018061f001),(737,0x2ac002802014041f007),(2644,0x7801104800014041f000),(8133,0x12db4fb9172000002c2011000)]
private def state11 : State := follow initial [19,31,61,271,541,607,4327,8191,16381,131071]
private def pick11 (s : State) : Option Offer := wordPick s 65521 [(8307,0x2b4801576d2001818061f012),(53062,0x1400d720a010041f005),(1431,0xe0da08010041f001),(62549,0x3cc00810041f01a),(39891,0x700d05010041f001),(60843,0x2b008a0303f00001c071f000),(25342,0x240012772f200001c071f000),(28669,0x194014000810041f017),(24227,0x180d13408010041f003),(52037,0x149a3383002818061f00d),(12830,0x536d3bdd7002018101f015),(47206,0x13552c00010043d01f),(52239,0x432acb000018063d01f),(26040,0x5940005002018043d007),(21789,0x1c7e25d2000018063d000),(16263,0x2addc000010043d000),(54430,0x128001ed800018081f000),(19042,0x240800020818043d001),(1981,0x180544c8f2c000018063d000),(27685,0x30fb000380c041f00e),(20204,0x2c36a0000010043d01f),(14033,0x24c400258e350a400000030203d01f),(24936,0x2d200000a003018043d001),(284,0x58800001c7000018043d000),(25032,0x3d804dc0ae958000020103d000),(49126,0x202201400010043d01f),(39306,0x585e03000010043d000),(55108,0x2425a59c01010041f017),(23740,0xa4000045e005018061f005),(742,0x200000017804018061f003),(40171,0x90015a2810014041f009),(11670,0x1a2fde2524a4000082c201f01a),(20968,0x801473b008014043d007),(39636,0x600a52804814043d004),(48096,0x1e0073200801c071f001),(28077,0x61b000100c041f019),(58751,0x3c282801010061f019),(13091,0x6820b4800014061f000),(52070,0x13610010041f003),(46695,0x241831f401010041f017),(38478,0x11000e96801814041f012),(7264,0x9295392810014041f009),(7385,0x912fe2af01001c0a1f003),(18715,0xd08010041f001),(21002,0x270188002018083d007),(35000,0xcf402814081f009),(6248,0xccc00810061f015),(737,0xccc00810061f015),(1042,0x202231b001010041f017),(60962,0x3c19a6c06010041f005),(44619,0x886f400001c071f000),(27341,0x1204a2a4d800018061f000),(44426,0xf1c0001c08014041f009),(58436,0xf8c0c008010041f001),(49631,0x2c8e03ac05014041f005),(16063,0x7700d02010041f003),(42347,0x3f8600000081c071f019)]
private def state12 : State := follow initial [19,31,61,271,541,607,4327,8191,19423,131071,155383,524287,1048447,4194271]
private def pick12 (s : State) : Option Offer := wordPick s 4093 [(3245,0x540000194001814041f012),(1666,0xf003010000018061f000),(3980,0x90044014844001101c081f003),(710,0x1528000014043d01f),(3266,0x30019b5a2008818061f003),(1495,0xa0001e00010041f000),(912,0x3c2416401810041f00d),(2774,0xc800003004014061f005),(1824,0x4c0002400014043d01f),(2797,0x2c0183000010043d01f),(2376,0x3ce08801814041f007),(713,0x1c0501665020814041f002),(1647,0x42be8011014041f003),(3014,0x600600080c041f019),(506,0xa1001000010043d01f),(3024,0x121cfc00010043d01f),(1574,0x8000dd002014043d007),(1200,0x1c2c1ac00010043d000),(3776,0x31680c80000818071f019),(156,0x2d82c00010043d01f),(3307,0x381c3800010061f000),(1296,0x498106002814041f007),(3733,0x10f8d0000018061f000),(1319,0xe029665010814041f002)]
private def state13 : State := follow initial [19,31,61,271,541,607,4327,8191,19423,131071,155383,524287,1048447]
private def pick13 (s : State) : Option Offer := wordPick s 16381 [(13613,0x34127425a8006014041f005),(13460,0x1360781ed004014081f009),(13353,0x640014351660020020071f003),(1166,0x5003662808814041f002),(12904,0x131ba580c2ca54e28e00090240b1f003),(103,0x12004a0068ad000001c0a1f000),(2376,0x344002156c7da91a0010024121f005),(13024,0xc0981c0010814041f002),(9669,0x1a47770a008818061f002),(14949,0x125601516004014041f005),(5498,0xe402200004814041f002),(1453,0x2c580d45002818061f002),(11865,0x90000004c400101c061f003),(6021,0x8b00e85805014041f003),(2084,0x5200754c6474000020071f000)]
private def state14 : State := follow initial [19,31,61,271,541,607,4327,8191,19423,131071,155383,524287,1048573,4194271]
private def pick14 (s : State) : Option Offer := wordPick s 16381 [(6673,0x50a000174001814041f012),(7812,0x740807400014061f000),(7731,0xe01c736c04814061f003),(14450,0x300184c009a22401081c061f002),(13496,0x3c0015401810041f00d),(6533,0xc000058004014081f005),(5850,0xe50130a008818041f002),(3328,0x61a500128c4001081c061f002),(4950,0xb05d8c6000814061f019),(1562,0x20222000010043d01f),(14954,0x2aaa800010043d01f),(11219,0x1a0356c00000180a1f000),(4811,0x480105804814041f007),(9473,0x11e47400014061f000)]
private def state15 : State := follow initial [19,31,61,271,541,607,4327,8191,19423,131071,155383,524287,1048573]
private def pick15 (s : State) : Option Offer := wordPick s 4093 [(4014,0x343c44f5806010041f005),(3258,0x69e3000229002018061f00d),(131,0x200011031020018061f003),(3412,0xe003800000814061f01a),(3186,0x506c062808814041f002),(323,0x25f03008814041f003),(199,0x2900b1c023c002018061f009),(3309,0x170005ce423010018081f005),(4036,0x294010010041f003),(128,0x3eb07000fc0027138001824121f00d),(874,0x6801a0008018061f001),(1263,0x3f000001e0000401c071f003),(3118,0x3028028008014041f001),(291,0x1d000e004010041f003),(2549,0x300aac08014061f001),(3385,0x24002000014043d01f),(2785,0x1702c00014043d01f),(2605,0x5800eb0000814041f013),(4057,0x22801e2731b9c98011020101f003),(55,0x3314ac048672400581c0a1f004),(546,0x105628116000014041f000),(3388,0x41040fa62000018061f000)]
private def state16 : State := follow initial [19,31,61,271,541,607,4327,8191,19423,131071,155383]
private def pick16 (s : State) : Option Offer := wordPick s 16381 [(15335,0x36ac8005c00000001824101f00c),(3623,0x999c093804014041f007),(15296,0xd9395519360d34000020101f000),(15297,0x26672c127040014041f001),(10240,0x6abb40010018061f005),(7089,0x5002114002014041f009),(11780,0x62c000ba80004018061f00b),(14854,0x982884000014043d01f),(9706,0xd76c00010043d01f),(3050,0x1f435c00010043d01f),(8750,0xe3800100c041f019),(4446,0x281902c01014041f00d),(6216,0xa800002c00014041f000),(8451,0x400008c400814041f011)]
private def state17 : State := follow initial [19,31,61,271,541,607,4327,8191,19423]
private def pick17 (s : State) : Option Offer := wordPick s 262139 [(118654,0x101e00080100413005),(87377,0xb200d4014a14000020071f000),(201325,0x5b41300000014041f000),(132951,0x141c00000014041f013),(209457,0x1800e9804014041f005),(145336,0xe14ef801010041f011),(260867,0xb000dca742010020101f001),(140134,0x44007c402814041f003),(43821,0x1540145ad400268010020101f005),(256094,0x3f8383c04810041f003),(174285,0x4804b2000000018061f000),(148003,0x3e0480080002014041f007),(120291,0x34003c0c0010014041f001),(209974,0x7005847004018041f005),(152158,0x48005802814041f007),(254119,0x120c01801010041f00f),(34871,0x4700c04e000001c071f000),(96775,0x17fa3678010020071f001),(129155,0x39363001818081f007),(169635,0x2002a23401010041f011),(141150,0x664015b571020018061f001),(160782,0x13000109802814041f003),(118805,0xad10000000647000000000000000001834201f00c),(139434,0x18600e06000014041f000),(139556,0x29803000315000000181c061f00c),(223537,0x10014139800814041f011),(127654,0x130a0002801018061f00f),(180994,0xe81207020014041f001),(236696,0x15806800173ce000018061f000),(19293,0x4c094800014041f013),(173637,0xe80481b00db6000018061f000),(28995,0x580140014a000014041f000),(54334,0x5c0063002014061300d),(100772,0x78000014041f013),(120531,0x2800002c00b00101c081f007),(219976,0x6c6d38b6f00001c071f000),(146638,0x12000b0c48500001c061f000),(175863,0x1d6aebac00010041f000),(157829,0x1600500a5000014041f000),(88634,0x90001010041300d),(85495,0x14000aa02010041300d),(164142,0x5c005ac000140613000)]
private def state18 : State := follow initial [19,31,61,271,541,607,8191,9151,16381,18301,19423]
private def pick18 (s : State) : Option Offer := wordPick s 65521 [(50976,0x9c000b68040180613003),(6797,0xeb86000000c6000020101f000),(44513,0x5200004eb000818081f011),(10484,0x4d0000a0000001c061f000),(26070,0x380003f004014041f005),(35930,0x7e3c08014041f005),(25585,0x10a0a010010041f001),(36842,0x2370080180613003),(41001,0x4a400aa800814041f00d),(20975,0x80000091a0001018041f00d),(49609,0x10e002284000814041f011),(58864,0x7a08000027b024000820071f013),(13428,0x418e80020070b8001024071f00b),(53797,0xc0001c6008014041f005),(41587,0x110001e0001814041f001),(51307,0x340035c00810041f011),(14431,0xa8007a020014041f001),(29762,0x56a80000ce84000020071f000),(8206,0xf98040180613003)]
private def state19 : State := follow initial [19,31,61,271,541,607]
private def pick19 (s : State) : Option Offer := wordPick s 32749 [(28144,0x905ff00010041100d),(29552,0x22010000180613011),(22217,0x141f020140613001),(18306,0x13514a018140411006),(19524,0x10c0ce0050100411003),(26237,0x2069e07a6800018081f000),(21402,0xb800020140613005),(3247,0xa5040000180613011),(24831,0x814a000140413011),(28381,0xc3001245a5a0000200713000),(30975,0x99cc040000140413000),(11983,0x175c4a4802920018241311003),(2208,0x4500000140413000),(17911,0x1c0cd700080180611001),(1380,0xe900f08010041f001),(6673,0x381c282800010041f000),(7293,0x1cf000100100411001),(28530,0x9a54080140411001),(21700,0xdf020100411005),(17326,0x30002c1c008180611009),(12279,0x2007800000140413011),(32219,0xc00540008140411009),(4811,0xf0f00000100413011),(10223,0xcf020100411005),(4142,0x2ca2e700008180811009),(252,0x128c40008140611007),(27776,0x2380910e200001c0713011),(20013,0x7019b06100801c0713001),(14292,0xa010c00fe0010200713003),(16987,0x1e0010180613003),(19868,0x64008140613005),(31030,0x490a280000140411000)]
private def state20 : State := follow initial [19,31,61,271,571,607,4567,8191,9133,19423,131071]
private def pick20 (s : State) : Option Offer := wordPick s 4093 [(3062,0x11ddc00010041f013),(147,0x1f2001802014041f007),(3092,0xc0c8000a804014041f007),(770,0x26c00451424cd80004020071f009),(1080,0xa000c69801014041f015),(3384,0x14a09803814041f003),(745,0x24a2a5008818081f003),(3887,0x9816002402014041f007),(1103,0x4001404408014041f001),(539,0x1e000004100201c081f005),(821,0x483a002400814041f011),(1331,0xd200022000000018041f000),(2339,0x6000000000b600001c081f000),(1840,0x18700000c804014041f005),(722,0x74c9370002e17da80000240b1f000),(888,0x2a02580801c061f001),(1813,0x2c0382e03001814041f005),(1202,0x16006001560100200a1f001),(2155,0x1c1d00010014041f001),(997,0x3c4400026080022180000034221f000),(241,0xa88000014041f013),(2257,0x1c00901dd00000018081f000),(2148,0x16002e600001814041f005),(2659,0xbb40068000814041f007),(506,0x21b80480f804018081f001),(2348,0x280605004014041f001),(3549,0xc01c800000814041f007),(1363,0x4c70000b8000201c081f001)]
private def state21 : State := follow initial [19,31,61,271,571,607,4567,8191,9133]
private def pick21 (s : State) : Option Offer := wordPick s 32749 [(16961,0xf7000010100411007),(28374,0x90ff00010041f013),(31949,0xf400230004018061f001),(11312,0x77e020100413005),(3744,0x1178008180713005),(20917,0x6bbb00010041f013),(199,0x546200014041f013),(11825,0x600019006001818061f005),(32169,0x5800b98000014041f000),(17294,0x1f0083cf97200001c101f000),(3419,0xd40730c800818071300d),(29328,0x1502c0000140613000),(26665,0xc000040140611003),(11183,0x6000db0000014041f000),(19634,0x9800000140413011),(31594,0x1000018800000000200713000),(23171,0xb018040140611003),(15967,0x8812000140413011),(18561,0xe1e020100413005),(14576,0x2600000120000180613000)]
private def state22 : State := follow initial [19,31,61,271]
private def pick22 (s : State) : Option Offer := wordPick s 4093 [(2039,0xf0b602010040d005),(2082,0x8a60b04010040d005),(1946,0x744010100411009),(1480,0xcf7000100411000),(3781,0xc08802810040d002),(1145,0xa0880001814040d004),(1726,0xb78b00010040d000),(307,0x7d01a08014041f001),(4042,0x140b00c00014041f000),(292,0x5d3040100411001),(3298,0x38000100c0411007),(2293,0x287c820100411005),(4027,0x24a024a000140411000),(1321,0xe68ba80201c100d005),(2774,0x281f8180c040d004)]
private def state23 : State := follow initial [19,31,61]
private def pick23 (s : State) : Option Offer := wordPick s 4093 [(808,0x119418001814040d002),(3311,0x6088808010040d005),(1310,0x6a6b018100411008),(3075,0xe38380c0411002),(1007,0x8bc60018100411006),(942,0xb3408400060140411002),(3994,0x502d000100413011),(2874,0x1d4bfa000140813000),(579,0x478024a90000201211000),(2793,0x46640a000180611000),(3848,0x19a0000020140411003),(1714,0x4cee800100411000),(1035,0x200695a000140411000),(759,0x6d800010140411001),(4078,0xbd3e0044aaa60000201011000),(571,0xc8074b20018180611001),(568,0x5b8004010040d005),(1982,0xa280000814040d006),(1516,0x24002014040d001),(1907,0x1a0fc0000010041f000),(964,0xd0fb000010040d000)]
private def state24 : State := follow initial [19,31,67,127,991,8191,16381,131071,1649023]
private def pick24 (s : State) : Option Offer := wordPick s 4093 [(2016,0x5800ae5805814041f008),(2962,0x669b16880001c073d01f),(3496,0x32e0c580c014041f005),(2392,0x16c201878601a28002820071f012),(111,0xe003c00a009014041f009),(3651,0x3df519003000814061f01a),(1409,0x152001c40059000008024121f005),(3001,0x50100008014061f003),(2139,0x400d0000014043d01f),(1379,0x300004802814041f012),(317,0x5901bc000201c121f005),(3293,0x51c0200c041f005),(1558,0x1e01c1e00010043d01f),(952,0xf000180875000018061f000),(2056,0xf00ef00810061f01a),(3181,0x18864402014041f00b)]
private def state25 : State := follow initial [19,31,67,127,991,8191,16381,131071,2029567,4194271]
private def pick25 (s : State) : Option Offer := wordPick s 32749 [(17560,0x53ad7fe840010041f003),(30863,0x7200c0b1600001c071f000),(16453,0x30a51400814041f015),(31467,0x1408a1085805014041f005),(20746,0x1081b00c804018061f003),(30276,0x100000d8004014041f005),(26707,0x241d4808014041f003),(8132,0xb0000000be00401c061f003),(18838,0x230018c00006800000020071f000),(20895,0x2183803801010041f015),(10776,0x16405a0001e3400281c0a1f003),(26033,0x2144021a218000020071f000),(24386,0x100180e8006014041f005),(15286,0x3e701c00814041f017),(27829,0x35270001c000024071f000),(9394,0x2c004403014041f005),(27266,0x2d380a4e000818081f017),(6691,0x28001608001028121f003),(6128,0x2d00002c0000018061f000),(18090,0x6ec002e000018061f000),(16109,0xbea6ee7600001c071f000),(16284,0xd900016e2000da20000030201f000),(9482,0x17369340002018061f00b),(21064,0x50d500008018061f003),(7169,0x463000018041f000),(9510,0x12581e01014041f00b),(16023,0x18093c08014041f003),(24374,0x1a80001814041f012),(32698,0x14601310000014041f000),(11547,0x1a054900001814041f012),(18743,0x1096cdea16001818061f012),(14294,0x348701e406d7200081c071f015),(26115,0x1c000007802014041f005),(8984,0x2800028000aa00001c061f000),(18458,0x190007405a9000018081f000),(6750,0x34c654900001814041f012),(6122,0x796a92801814041f012),(28479,0x343ddee400810041f015),(22927,0x840991452000018081f000)]
private def state26 : State := follow initial [19,31,67,127,991,8191,16381,131071]
private def pick26 (s : State) : Option Offer := wordPick s 32749 [(5748,0x195033011040014041f005),(8749,0x81c0001c08014041f003),(30246,0x1e0a3410014041f003),(4089,0x36c2ddc00a810041f008),(31844,0x316080002014041f00b),(18175,0x8800370002018061f005),(24284,0x2c60000001014041f015),(6847,0x102000e7400bc002020071f003),(3935,0x2b3800700001c061f000),(10133,0x6e37800000018061f000),(20102,0x176aae02010041f00b),(289,0x6349200014041f000),(25084,0xcdce74ad2588000020101f000),(8039,0x15702ac00014041f000),(1404,0x56240028800001c061f000),(22339,0x108e0002803818041f005),(26857,0xd1613003010041f009),(2123,0x2a1c93c4cc008814041f00c),(29346,0x5540f00000014041f000)]
private def state27 : State := follow initial [19,31,67,127,991,8191,16381]
private def pick27 (s : State) : Option Offer := wordPick s 4093 [(1424,0x3941fde800010041f013),(1675,0x9b80b05010041f001),(3017,0x501100010014041f001),(2598,0xc58b1000014041f000),(3728,0x4004a30d2801018061f015),(486,0x340038084008814041f002),(3167,0x2bc05b1410014041f005),(2805,0x700039803814041f002),(887,0x320209d47800018081f000),(3735,0x868c00010041f013),(2048,0x96001889e2b3e8001824121f00c),(1023,0x6bbaccae022010041f001),(3986,0x10020a52808814041f001),(938,0x37e1819800010041f000)]
private def state28 : State := follow initial [19,31,67,127,991,8191,34303,37657,131071]
private def pick28 (s : State) : Option Offer := wordPick s 16381 [(4946,0x45c0a6800014041f013),(8666,0x243f24a9fac00181c0a1f00c),(3634,0x256222e402810041f00c),(4220,0x58332ac2802810041f00c),(10754,0x13019290001814041f00c),(5691,0x284c8021a32331a08002820101f00c),(15641,0x3a602b2804010041f007),(11605,0xf231a2d2b635c401001c0a1f005),(1272,0x5d440100f88ec00901c0a1f005),(4185,0x280f401a6005018061f001),(5002,0x2c763598ac600181c0a1f00c),(7126,0x1c0d18060004814041f002),(11555,0x3b1c530111004814041f006),(9698,0xa901405000014041f000),(2523,0x3b232010010041f003),(4136,0x6981606005014041f003),(11017,0x981605805014041f003),(11202,0xa18ad000ad004014041f007),(15741,0x2e0034000008014041f001),(14348,0xc0e01d261000018061f000),(1343,0x68107814f0020014041f001),(8112,0x494901926004814041f002),(9480,0x37000656016008018061f001)]
private def state29 : State := follow initial [19,31,67,127,991,8191,34303]
private def pick29 (s : State) : Option Offer := wordPick s 16381 [(1524,0x27815540000100413011),(8453,0x69000000014041f013),(590,0x2860026b009004018081f007),(4082,0x24b020087800014041f000),(13918,0x200380077002814041f009),(366,0xc1c0003400004014041f007),(6677,0x30df1b800332830a0000020071f000),(12635,0x2a00005c00500401c0713003),(8131,0xa02c02820014041f001),(12408,0x14504cc00000014041f000),(6625,0x120aa080100413003),(1089,0x1215e100100613001),(3684,0x3a2b2820010041f001),(12554,0x2144024c7df000018081f000),(1929,0x125044094800014041f000),(10335,0x5ca30e1400000000200713011),(8371,0x1b050c000080140613003),(10898,0x3a50010000080140613003),(2706,0x241680000010041f013),(12950,0x826403000014041f013),(1675,0xa8000172000a3400801c061f003),(881,0x44c000268040014041f003),(2375,0x3001801c10010041f003),(3173,0x42a83d021010041f001),(11355,0x22055006040014041f001),(184,0x2a000645b0141900028240b1f007),(5647,0x214240000010041f013),(12273,0x1e934406040014041f001),(9876,0x4126985189908000020071f000),(9461,0x9240602800000014041f000),(6618,0x182800100100613001),(537,0xa000602c05000014041f000),(5398,0xe506d0000080140613003),(10009,0x5044a00000014041f013),(757,0x700e0c9c00000014041f000),(5134,0xa8800000140413011),(3415,0x1e07000020140413005),(2082,0x33361e22fd5cc60db2000000000382313000),(2290,0x326039ce00000140413000)]
private def state30 : State := follow initial [19,31,67,127,991]
private def pick30 (s : State) : Option Offer := wordPick s 4093 [(3397,0xabaaaa038100411002),(172,0xb212a0c0100411003),(239,0x9f000000100413011),(2240,0x108000000040180613003),(3774,0x8ad4a0020014041f001),(1545,0xfcc000003014041f001),(1948,0x229280a50000014041f000),(1890,0xf8c000000180613000),(3321,0x301ddc0000100413000),(613,0x201682940c0100411003),(2265,0x1780bae00030180a11003),(2808,0x160002609808014041f005),(750,0xa0000018100413005),(3314,0x5d6b000030140611007),(464,0x18000000140413000),(1542,0x50500000140413000),(130,0x140aa0018100411007),(3301,0xd2000000140413000),(4090,0x7a800000140611000),(567,0x2004200000140413011),(3876,0x9994050000014041f000)]
private def state31 : State := follow initial [19,31,67,127,1663,2143,8191,131071,524287,1508671]
private def pick31 (s : State) : Option Offer := wordPick s 65521 [(3636,0x34cc05a569040014041f003),(17363,0x3d349003382f400001c0a3d01f),(3105,0x3ae00b28e001014043d019),(30607,0x14aa6b9aa24e000882c131f001),(24511,0x201961400810041f017),(45144,0x1ac10ba1dea900000830203d019),(4066,0x15597b56f88597b62080008030201f005),(36891,0x10005018c98002818061f009),(2669,0x540601800814041f017),(16306,0x61274808814041f001),(47313,0x240303c08010041f005),(37689,0x27a74800814041f015),(34135,0x1d58000c4e9309561500000830201f015),(3362,0x1d0c6849608000820101f015),(9474,0x32951408014041f003),(30430,0x139a010014041f001),(21679,0x4d05bde840010041f001),(42402,0x6000c2c408014041f001),(64678,0x22528008814041f001),(21014,0x501339c00814041f015),(41014,0x16499f68d2d15ec60020028131f001),(16086,0x267b98a7000814041f015),(53844,0x6d894001014041f00f),(11422,0x620921e00081c061f015),(52236,0x1b4a406002014041f00f),(11260,0x3a9c5e7aeaf7c00001c071f000)]
private def state32 : State := follow initial [19,31,67,127,1663,2143,8191,131071,524287,1689607,4194271,16777183]
private def pick32 (s : State) : Option Offer := wordPick s 4093 [(1486,0xf2cdeb010814041f002),(1328,0x14a92001400394400b01c0a1f007),(3836,0x7004d38b402001c0a1f005),(3094,0x540aa7c04814081f002),(603,0x180001f4c003014041f00b),(229,0x18001a000810041f017)]
private def state33 : State := follow initial [19,31,67,127,1663,2143,8191,131071,524287]
private def pick33 (s : State) : Option Offer := wordPick s 65521 [(60710,0x3052003861806a48510010820101f008),(29704,0xf0149e000f9e000818081f015),(59403,0x2c306733801010041f017),(49947,0xb60209000a814043d001),(18897,0x21c03e000010043d01f),(43104,0xcac6018b2000018083d000),(29559,0x120001200010041f000),(10402,0x93810014041f001),(406,0x80001814041f00b),(28476,0x1ca8a2c739c000018061f000),(24184,0x1bf5c7317000818061f015),(38197,0x282803ae010810041f001),(36295,0x394018001810041f005),(33192,0x3700000f9c0008018081f005),(32546,0x7ababfd006010041f007),(30482,0x2c0601aec040014041f003),(970,0x2200000000e4000001c061f000),(20478,0x340003802014061f005),(42101,0x3c0902932001014041f015),(49903,0x22e82e008010041f005),(35342,0x648077800014041f000),(12577,0xea4006800014041f000),(31885,0xe24096803014041f007),(25275,0xda0096003814041f001),(40430,0x5b00cc3820014041f001),(22125,0x26a3408da000018081f000),(5353,0xe002058008814041f001),(48156,0x300000f10008814041f001),(2134,0x16304801014041f00f),(33049,0xe0000e0d002814041f00b),(25740,0x9002d34004814041f006),(2104,0x1a00cc00010041f000),(11336,0x120801c06803014041f005),(60296,0x480003402014041f005),(6613,0x814003810014041f001),(58510,0x38a78808014041f005),(19333,0x1c38141803010041f005),(59490,0x6f4193157003018061f005),(13222,0x2c1502400014041f000),(9904,0x26639401814041f005),(63192,0x446fc0002800818061f00b),(7056,0x101a0000002018041f005),(11706,0x971540a9ce005814041f008),(40497,0x3c070878795d44005818061f008),(13019,0x381a01d40005014041f007),(65353,0x34180000b000014041f000),(11904,0x3017000eb005814041f001),(44072,0xb8005a002014041f005),(7675,0x30170192a005014041f007),(7060,0x30160192a005814041f001),(56912,0xc46c8dc80004818061f008),(48167,0x8cb9ad002818061f001),(28853,0x44c53002814041f001),(61293,0x212d8e9dd3990000020071f000),(57401,0xb42c0db14000018061f000),(55704,0xb5068169c000018081f000),(61152,0x595a7cadf00c010041f005),(38817,0x35ec86c806010041f005),(15405,0x23c18001810041f005),(41023,0x107622e3000018081f000),(59314,0x23a1dc03010041f005),(59950,0x3ba100000014041f000),(35936,0x16a0005f792000018081f000),(27717,0x353586b800010041f000),(64947,0x355aae2806010041f005),(27974,0x1f7fd800010041f000),(37376,0x1453441b9588e6640000024121f000),(43300,0x2d2de43800010041f000),(678,0x1d8930206006014041f005),(58941,0x4c0a58003014041f005),(55201,0x1ca1f03f08c000018061f000),(111,0x1da0841a0000014041f000)]
private def state34 : State := follow initial [19,31,67,127,1663,2143,8191,131071,1048447]
private def pick34 (s : State) : Option Offer := wordPick s 16381 [(10157,0x6d744ad840010041f001),(6006,0xaa80e4810014041f001),(7265,0x100044b23800014041f000),(14040,0x13c02366518ec00020020101f001),(2654,0x440d68002014041f005),(3665,0x1206c10014041f001),(4275,0x3401c0643800018061f000),(15841,0x600b60000814041f015),(1351,0x3038001400014041f000),(2233,0x116000c0006014041f005),(4200,0xf8029cb4b6d09c006020101f005),(10446,0x4d0172743ce01001c071f003),(16098,0xbd0236003018061f00d),(7372,0x29ef00e99308c00701c071f001),(1685,0x180682204014041f003),(1478,0x901808014041f001),(12270,0xd80002805014041f001),(8900,0x30019de804010041f003),(7184,0x130018c8020014041f001),(1005,0xe000001ef003018061f00d),(6223,0xf80010800b00001c061f000),(3155,0xa0c14a50006014041f005),(13344,0x181e01400014041f000),(6838,0x24e70000014041f000),(6586,0x31659500004018081f00b),(1263,0xb012429e0e00001c061f000),(3886,0x1e08a008014041f001),(12983,0x8b9807010014041f001),(1156,0x541a57008014041f005),(14229,0x9000b93327000018081f000),(8321,0x1e081c08014041f001),(8288,0x4410f274ca08aaa90007824121f002),(1452,0x5e5f293400001c071f000),(9025,0x340493a40000018061f000)]
private def state35 : State := follow initial [19,31,67,127,1663,2143,8191,253951,262111,524221]
private def pick35 (s : State) : Option Offer := wordPick s 4093 [(740,0x4761002fdd485558008824121f008),(1674,0x4020b03410014041f003),(509,0x15a882810014061f005),(5,0xaf6dfa04010041f005),(944,0x62800a2803814041f006),(3340,0x230001c7003818041f008)]
private def state36 : State := follow initial [19,31,67,127,1663,2143,8191,253951,262111,524287,1689607]
private def pick36 (s : State) : Option Offer := wordPick s 32749 [(1306,0xb6030cc3801814041f010),(19460,0x1a95c00a402cd5c003820101f006),(12636,0x8013b8ec02814081f005),(6868,0x20104000814041f01a),(6436,0x3400070084f000018063d01f),(21405,0x8800e301e0001814043d014),(24574,0x182162405010041f005),(10264,0xae11e00010041f000),(28473,0x3e701c02814041f005),(9575,0xec14f804010041f005),(15801,0x35a80bd002814061f007)]
private def state37 : State := follow initial [19,31,67,127,1663,2143,8191,253951,262111]
private def pick37 (s : State) : Option Offer := wordPick s 32749 [(16432,0x700d303c00814041f015),(11336,0x39b203256b006014041f005),(13429,0x120049807810014041f005),(21391,0x3664012e0008814061f007),(12549,0x82b8f74c000020103d01f),(8216,0x14749a96e000018063d000),(16880,0xcf2c8028837c30004024121f007),(7105,0x4c0b01c02014041f005),(4060,0x600003c004014041f005),(23946,0x141738300303000381c061f008),(17751,0x3ae03402010041f005),(5465,0x2e0058005002814041f001),(14952,0x3ae03402010041f005),(8544,0x2c0054004802814041f001),(4243,0x83f4003800014041f000),(22226,0x83f0003803014041f005),(3449,0x843a808e8000024101f000),(6483,0x7370073000014041f000),(31064,0xa810b28003014041f003)]
private def state38 : State := follow initial [19,31,67,127,1663,2143,8191,253951]
private def pick38 (s : State) : Option Offer := wordPick s 16381 [(4157,0x16428e05000014041f013),(3443,0xf00e002802014041f007),(3956,0x68380c810008018061f001),(13748,0x2fa43810010041f007),(11961,0x69c4e9008814041f006),(17,0xc8008820a9003814041f006),(9070,0x1f00026a2a0000818081f015),(11129,0x1e9c17bc01810041f010),(8481,0x1c0580172003814041f008),(4022,0x7600f48801814041f010),(11142,0x180282eb0020014041f001),(15421,0x600a00008014041f001),(4870,0xd000004002014041f005),(365,0x16480000003014041f005),(2073,0x1e0a81004803014041f005),(6802,0x248000324000164000020101f000),(12073,0x4a001a002127a000000024101f000),(7426,0x11191060000ace0002b380000034201f000),(51,0xa88354d006014041f003),(664,0x180022eb4020014041f001),(13501,0x180003d1008018061f001),(2517,0x320015862803014041f003),(14312,0x2a0d6aeae004814081f006),(1771,0x121202ce28440010018061f007),(13287,0xb805b6e324c0004818061f006),(4950,0x3e7932c4622008818061f006),(3741,0x2f00948d7150000301c0a1f003),(10096,0x208003082c000024071f000)]
private def state39 : State := follow initial [19,31,67,127,1663,3967,7933,8191,16381,34303,131071,1015423]
private def pick39 (s : State) : Option Offer := wordPick s 32749 [(13549,0x48a7b24c6040814041f002),(3695,0x8a96d9020014061f003),(26765,0x182625b800010043d01f),(1213,0x200a04800014043d01f),(8404,0x222b6ab08d2000018063d000),(29366,0xe90000111600501c081f005),(31511,0x3c01810041f012),(10298,0x72b6020018061f003),(11638,0x9000003402814041f004),(24991,0x170b02c01014041f00f),(32,0x17c73010814041f002),(1996,0x19b186b091a004018081f00f),(10762,0x34002abc04810041f004),(28916,0x2000002d0382ccb38005020071f005),(4813,0x12000007002814041f004),(17254,0x78002ea5a02c003818081f00c),(7748,0x2e0014c73008014041f009),(20561,0x2403003808010041f001),(2601,0x4695aa010818063d001),(7033,0x8860071c6004018041f009),(11913,0x1c026ee808010041f001),(20350,0x11000006804814041f004),(6710,0x498001c04814043d002),(23807,0x17044805a00801c063d005),(23536,0x7fd2258ca64800001c0a1f000),(7605,0x1b26501a0002014041f00f),(5959,0x8e9140000228002824101f005),(8167,0x6f1e1a800aa2a0003024101f005),(5238,0x16324cb3002014041f00f),(19151,0xfa0c83003014041f005)]
private def state40 : State := follow initial [19,31,67,127,1663,3967,7933,8191,16381,34303,131071]
private def pick40 (s : State) : Option Offer := wordPick s 32749 [(19170,0x16804809c07aa004018081f00b),(13982,0x75d0aa5000014041f000),(21725,0x1f559803010041f005),(18776,0xb994b2800814041f015),(14616,0x19e69009014041f003),(24516,0x285c005014041f003),(471,0x3a73ef009018081f003),(12930,0x1440000019e00000820101f015),(13260,0xd40000011148000020101f000),(14126,0xc89b000014041f000),(10059,0x990f26c44a000818081f015),(32241,0x38a0403800818041f015),(17437,0x14e86cba95200201c0a1f00f),(3025,0x302ef804010041f009),(2350,0x3d640000002e000020071f000),(13284,0x640001401814041f003),(16314,0x200a80000814041f00f),(6173,0xdace06801014041f00f),(21813,0x1480132600281c061f005),(26741,0x618e8a004014041f00b),(570,0x8811479000018061f000),(6779,0x3801697408010041f00b),(11774,0x11019868000014041f000),(10944,0x145048eb3802814041f008),(28455,0x2cb401401814041f008),(26502,0x42c00a2800014041f000),(7803,0x4f8004000000000824101f00b),(13647,0x280a93b5f1002814041f00c),(18556,0x1c1b01c00010041f000)]
private def state41 : State := follow initial [19,31,67,127,1663,3967,7933,8191,16381,34303,274423,524287,622477]
private def pick41 (s : State) : Option Offer := wordPick s 4093 [(3823,0xc020a3803014041f003),(1302,0x2804a8e06803014041f005),(1818,0x1a97e402810041f004),(3012,0x5848205002818041f002),(1950,0x122127692a8000020071f000),(1809,0x314343404810041f008),(315,0xc4f08de275d0002020101f00b),(551,0x831608803014041f005),(1643,0x5b1008001814041f00c)]
private def state42 : State := follow initial [19,31,67,127,1663,3967,7933,8191,16381,34303,274423]
private def pick42 (s : State) : Option Offer := wordPick s 32749 [(20360,0xe6688cb6500337a8011024121f001),(14364,0x3c1478004814041f001),(29424,0x207040c04003014041f005),(23992,0x2e072d808018061f005),(19042,0x2a006001014041f00b),(7097,0xb068e00014041f013),(12268,0x340983ccb004814041f006),(24986,0xa81c70003014041f003),(21049,0x1d00c03c706004018061f003),(7966,0xd602c08014041f003),(9321,0x460e745801e00301c061f005),(13748,0x3026062d0a006014041f003),(32043,0x2cc0b38ca010014041f003),(1805,0x2000d006000018041f000),(19783,0x924e65804014041f003),(29324,0x310035658001818061f010),(11545,0x10280106000014041f000),(15672,0x40006c300201c061f003),(15488,0x1b58128003814041f008),(20866,0x4c0062d0a006014041f003),(30712,0x8a8ec51c02814041f006),(10189,0x1d271408014041f001),(24951,0x1a8d41803014041f003)]
private def state43 : State := follow initial [19,31,67,127,1663,3967,7933,8191,16381]
private def pick43 (s : State) : Option Offer := wordPick s 32749 [(19905,0x1badd76000010041f013),(17893,0x2600018a0004814041f001),(13312,0x6200004ce008018061f001),(5399,0x6c37d386811010041f001),(18194,0x31f39402e40c400401c101f007),(10939,0xdf05bb3f008014061f001),(2797,0x3ff3c08010041f001),(25925,0xc000661801814041f003),(20787,0x90120ce4028140613001),(983,0x482080003014041f003),(5233,0xca00a0003014041f005),(5834,0xe0040a00014041f013),(2164,0x9001101c04014041f007),(27721,0x3c00c5007e000020101f000),(32005,0xd34a002401014041f007),(11969,0x382a803808014041f001),(3716,0x41b338000814041f00b),(19822,0x66100bcd130000181c0713005),(20689,0x360020000001014041f007),(28684,0x668c0060c028000000200a1f000),(31333,0x2a0018193800014041f000),(18379,0x1833180038100413004),(32360,0xa1f1d200010041f013),(13129,0x39c1f03805010041f001),(20332,0x1e121fc08010041f001),(19985,0x518040001814041f006),(2967,0x4aaad28060100413005),(3105,0x58000901e8000014041f000),(20405,0x50007c74800010041f000),(4799,0xc300000c0413000),(18843,0x218200048100413002),(771,0x2612a7d510000140813000)]
private def state44 : State := follow initial [19,31,67,127,1663]
private def pick44 (s : State) : Option Offer := wordPick s 32749 [(22271,0x368b8d1c2ef00001c071f000),(25768,0x480f3818c9010814041f006),(17906,0x2468119b5800018061f000),(24203,0x2d5819800010041f000),(13400,0x2ca02ca50006014041f003),(7391,0x6da529400014041f000),(19674,0x2f6403800010041f013),(904,0xf3818c9010814041f006),(22936,0x575c4700c010041f003),(31371,0x45802cb8a580113b0000020101f000),(26202,0x1a0c81080000014041f000),(29435,0x548e830009000014041f000),(8491,0xbc045268018180a11003),(26220,0xc001b600010041f013),(19402,0x10280f25801814041f003),(21004,0x602409004014041f007),(10815,0x600050004014043d00f),(17662,0x380302b008010041f007),(29291,0x4c0f9810014041f003),(22571,0x1ac011000010041f000),(16768,0x80040413003),(16478,0x39c2022000010041f000),(5042,0x62800000000180613011),(12786,0x44001f005800018061f000),(17911,0x152400000040180613005),(2724,0xd0000014040140613003),(21332,0x3606a0004800014041f000),(3130,0x208014002800014041f000),(21485,0x4832ab0000180613000),(6577,0x9a28000140411000),(29123,0x1b42ec00018100411008),(30773,0xa89000000018140411008),(24593,0xd4000020100411003),(26466,0xb3c00000100413011),(20010,0x3b28000000140413000),(18512,0x501e2630000140411000)]
private def state45 : State := follow initial [19,31,67,127,2143,3301,3967,8191,26407,126943,131071,524287,1048447,4194271,13520383,16777183]
private def pick45 (s : State) : Option Offer := wordPick s 4093 [(973,0x3c05880af008814041f002),(1156,0x16d0b139c69ca6d40c7d3a44f700004834221f006),(1042,0xa154d078020020071f005),(889,0x3760000014043d01f),(3967,0x1ba000014043d01f),(2199,0xef89ac001018071f013),(2520,0x17981de9802014061f00b),(2887,0x23a1a0a8000e190b8002824071f003),(948,0x1d9c0138010014081f001),(1918,0x32003000002814041f006),(3388,0x1f4004014041f003)]
private def state46 : State := follow initial [19,31,67,127,2143,3301,3967,8191,26407,126943,131071,524287,1048447,4194271]
private def pick46 (s : State) : Option Offer := wordPick s 4093 [(2101,0x7482836d810010041f005),(2053,0x341b0000014043d01f),(3335,0xc7400000814043d015),(130,0x381a040271020014041f003),(2456,0x271000080008014041f003),(3225,0xa0000183010014041f003),(2291,0x6c0000423001018061f00b),(278,0x256800001da001818061f001),(3513,0x245001c00000014043d01f),(1909,0x101600058a008818041f002),(26,0x8821f8010014061f005),(3213,0xb0285a001014061f013),(634,0x2a2058017001014041f015),(1662,0x1a00400e008814041f002),(274,0xa9e00394480000002020071f007),(3066,0x52d80001136003818061f006),(2410,0x3300034800010041f000),(2785,0x50b9e00113e003818061f006)]
private def state47 : State := follow initial [19,31,67,127,2143,3301,3967,8191,26407,126943,131071,524287,1048573,4194271,13520383]
private def pick47 (s : State) : Option Offer := wordPick s 4093 [(1078,0x381a828271020014041f003),(3805,0x271001000008014041f003),(1555,0xa0003003010014041f003),(4011,0x680350022002018061f00b),(794,0x364c0094a009400281c071f001),(848,0x420220008018081f003),(1242,0xb8004014081f005),(1536,0x3e000005005014041f009),(1541,0x1f8801f0000014061f000),(712,0x25100008014041f005),(925,0x1e7800201c071f005),(2916,0x3170000814061f013),(3608,0x2e80001010041f013),(688,0x17a5802014061f007),(3872,0x270ae6806de001018061f015),(1125,0x1a08000e008814041f002)]
private def state48 : State := follow initial [19,31,67,127,2143,3301,3967,8191,26407,126943,131071,524287,1508671]
private def pick48 (s : State) : Option Offer := wordPick s 16381 [(6224,0x2270214c6008014041f005),(14839,0x12c03e403001814041f005),(13300,0x215000007008014041f005),(9642,0x13027009374010018061f003),(13558,0x2df00002800a00401c061f005),(388,0xa8001471c000818061f015),(4093,0x3401801802010041f00b),(7058,0x1f80007800000181c061f009),(2627,0x784000200000401c061f005),(15015,0x88006b810014041f003),(6773,0x88006b010014041f003),(12637,0xc98084000814041f015),(7823,0x3ec700001014041f007),(1501,0x3032058002014041f005),(9066,0x94012c010e002020071f003),(7621,0x301901801014041f009),(2157,0x2800c4018c5c000020071f000),(8530,0x2e050002014041f005),(4341,0xac935dc009001818061f005),(4843,0x2d015b4ff00401c071f003),(15225,0x7817500001014041f007),(8020,0x3601100001014041f005),(2316,0x581000001014041f005)]
private def state49 : State := follow initial [19,31,67,127,2143,3301,3967,8191,26407]
private def pick49 (s : State) : Option Offer := wordPick s 32749 [(4353,0x1a0e28c28000180613011),(19000,0x1c0880a01814041f005),(11385,0x1311601b9010018061f003),(9800,0x3826001802814041f005),(5404,0x6c01e2c07801818061f003),(30868,0x580145a000014041f000),(9002,0x2e8020040140613005),(20170,0x1c143c3c04010041f007),(20196,0x48ab3a8ef002814041f006),(12929,0x2b00f90148002814041f008),(13290,0x2b374013000018061f000),(6161,0x91aa04001014041f009),(474,0x61005801014041f007),(8151,0x8c00334cfd74000020071f000),(3203,0x281f200148002814041f008),(20731,0x74a8036d810010041f007),(3510,0x52d80481136003818061f006),(9402,0x3e8005002814041f005),(29359,0x7364003802014041f009),(26572,0x7400c8d3580120000020071f000),(3475,0xbb34010000018061f000),(20430,0xa6a32800f4000020101f000),(475,0x22a01cc04002814041f006),(7798,0x1aac0323c12000020071f000),(29330,0x3a6a800010041f013),(12011,0x8b800a23053a281adf00050240b1f003),(24182,0xc2004600518a000020071f000),(9372,0x23000e0100a00001c061f000),(15527,0x800a08296b000014041f000),(19945,0x48011498e6000014041f000)]
private def state50 : State := follow initial [19,31,67,127,2143]
private def pick50 (s : State) : Option Offer := wordPick s 32749 [(17425,0xaba4c0c014060d001),(15377,0x7001a00018061100d),(31169,0x1003cae0020814041f001),(8432,0x498b5010014041f009),(23754,0x14000005a005014041f005),(4516,0x90008014041f003),(8712,0x4c0c001800014041f000),(31770,0xdd4003b0005380018281311008),(19257,0x17002a000140813011),(23187,0x1c5045405000014041f000),(3299,0x95c0d034018140611008),(22036,0x1170000020140611005),(27364,0x5f00000100413011),(21862,0x116000000140413000),(22992,0xd4000000000140411000),(27429,0x8f400034028140611001),(29508,0x3d9c00000001c0711000),(30538,0x25c2b0000000251280038241011002),(24846,0x1640231ac000230000020101f000),(22685,0x1c7c000000000180811000)]
private def state51 : State := follow initial [19,31,67,127,3301,3343,3967,7933,8191]
private def pick51 (s : State) : Option Offer := wordPick s 4093 [(347,0x254000a8010180611003),(2042,0xeb80000002014041f007),(3095,0xf84000080180611001),(1796,0x960040100413003),(2807,0x2801c90000014041f013),(551,0x5719290000000000001024071f007),(91,0x241f140000002001c061f001),(1603,0xf24a00010014041f003),(3147,0x440080140613001),(1825,0x5941368000014041f000),(626,0x2200e00010180613005),(2863,0x49400f8000014041f013),(3698,0x23444ca400033000000001028121f007),(1361,0x23f980300020018061f001),(2565,0x1c0840280008018041f003),(3902,0x2b340fc0000018061f000),(1302,0xa0000020100413003),(1719,0xc8150e00000180613000),(3997,0x8800000140413011),(3159,0x1b9248000180613000)]
private def state52 : State := follow initial [19,31,67,151,571,2143]
private def pick52 (s : State) : Option Offer := wordPick s 32749 [(31143,0x485480810041300d),(10546,0x10ca19000482c2013001),(9148,0x90ae0000008020071f001),(24606,0x7800e08014041f001),(27699,0x16c4c6000018061f000),(7109,0x7cc029410014041f001),(83,0xa018052800014041f000),(4648,0x345b1f00000020101f000),(5658,0x7803f1400000001c061f000),(29772,0x30fc100c0413009),(5710,0x20d0005f329e93800080302011001),(18235,0x1700000000180613011),(25962,0x442940000008018041f001),(29083,0x354f401400014041f000),(32709,0x195e000100413000)]
private def state53 : State := follow initial [19,31,67,151,571,3967,4831,8191,16381,34303]
private def pick53 (s : State) : Option Offer := wordPick s 32749 [(13343,0xc000a020100413005),(22169,0x20040140413003),(25402,0x80098508000001001c061f003),(21508,0x3200d00001a000018061f000),(562,0x260000c06002014041f00b),(7456,0xcde20060000014041f000),(28882,0x119000000014041f013),(17979,0x4828030a0004018041f003),(25958,0x1372008010041f001),(18255,0x118080180813003),(10495,0x4eca058000014041f013),(3332,0x1302c170008014041f003),(18171,0x4700a84800000101c061f009),(32083,0x98000028910000801c061f003),(443,0x200004c0000008018041f003),(32603,0x80070201c0010018041f001),(21294,0x21401f095d400000020071f000),(31834,0x12880b00002014041f005),(7616,0x3fce00010014041f001),(29260,0x100000114000014041f000),(7353,0x68a002800014041f013),(1027,0x502800a808014041f003),(31853,0x10008c0079000801c061f003),(21164,0xa40006001018041f00b),(7106,0xa02a0a800814061f011),(14162,0x3603c0000000814041f009),(18767,0xc032f002810014041f001),(8377,0xa550004802014041f005),(21286,0x13027900022002018061f005),(10973,0x1000000e802014041f005),(29090,0x1d5000080000014041f000),(10084,0x8040413009),(5485,0x3c21402400010041f000),(11948,0x6000e040100413003),(22633,0x580d101c00014041f000)]
private def state54 : State := follow initial [19,31,67,151,571,3967]
private def pick54 (s : State) : Option Offer := wordPick s 32749 [(9823,0x133000000814041f011),(20137,0xe0c002010061f003),(19729,0x610e401353acd4000024121f000),(30282,0x236fe0ab800001c101f000),(21102,0x48013018140411001),(8673,0x9002e67100801c0a11001),(2398,0x80040413003),(16105,0x50000b9c00014041f013),(214,0xb022804004014041f00b),(11543,0x15038007002014041f00d),(23314,0x251c7140002018041f00d),(26709,0x22007401014041f00b),(17567,0x8200051400014041f000),(12797,0x414d2000140411000),(2344,0x40011020140411001),(19866,0x52826080140411001),(9737,0xe000b02c02014041f009),(23552,0xb9d6041c00014041f000),(19053,0x1c00201c00018041f000),(7008,0x540b41c10014041f003),(32001,0xb000070002014041f007),(1947,0x880a0a0008014041f001),(31720,0x7d0039c01014041f009),(18590,0x48114f14e0010030201f005),(22308,0x5828700000014041f000),(30882,0x12b240008140611009)]
private def state55 : State := follow initial [19,31,67,151,571,4567,4831,8191,9133,73063,131071,154591,253951]
private def pick55 (s : State) : Option Offer := wordPick s 16381 [(15263,0x2ea0322cb020018081f001),(10281,0x1c201e69ade0004820071f001),(10089,0x6180c7c002018061f009),(2963,0x20c3c4c80b00174001020071f00b),(7679,0x31c033008010041f005),(9001,0x220044075808014041f005),(8036,0x31000180bc6000818061f015),(13994,0xe5024eda800014043d01f),(15024,0x8c5009009002818043d009),(14243,0x460004000004018043d007),(10714,0x2e502409020014043d007),(3155,0x20000007000004018043d009),(10183,0x532b000008400000000024073d000),(2664,0x480f0718801d00000200a3d000),(1103,0x260900c00001814041f001),(9793,0x59c1a02008014041f001),(13027,0x15064c03008014041f003),(14462,0x142a69ac41e0008820071f001),(8889,0x2c0018000001814041f009),(15495,0x2602accb3800014043d000),(8274,0x5000000940000018041f000),(13424,0x5958a02820014041f001),(1312,0x8f01004004014041f005),(14222,0x1c35f43404010041f005),(3807,0x2aa04ca02802814041f001),(11776,0x6220000001014041f005),(12006,0x8c92a00000014041f000)]
private def state56 : State := follow initial [19,31,67,151,571,4567,4831,8191,9133]
private def pick56 (s : State) : Option Offer := wordPick s 32749 [(17624,0x19d032000140813011),(9532,0xa880000014041f013),(24733,0x251000002014041f007),(6284,0xb400bd500000000020071f000),(25303,0xb000010140413005),(31032,0xd600020100413005),(30647,0x4a380cd80000018061f013),(18074,0x4018015000002001c061f001),(11710,0xa60a800c00a08048001024071f007),(21893,0x5001929810014041f003),(31858,0x6ce00020014061f003),(5697,0x384000214384c70008020071f001),(15695,0x15c48d2401001c061f001),(13585,0xb5001800004014041f003),(11566,0x330bc0069e43030008020071f001),(32249,0x38424881001001c061f001),(6736,0x610c6008014041f003),(29353,0xac8000000002018041f007),(15087,0x221000a40000000001c061f000),(24920,0x1411000100140613001),(10015,0x70590010100413005),(12821,0x3a02700080180713001),(16194,0x6026068000014041f000),(10429,0x240008140413005),(28948,0x590010100413005),(14916,0x1e002a200014041f013),(6558,0x491c00000081c081f007),(186,0x3d8120400000818061f007),(23596,0x503e600000814041f007),(26099,0x282a060002014041f003),(7885,0x9966058000014041f000),(6167,0xe0080100613001),(29018,0x301c080c0413005),(14497,0x7ae005140040282013001),(18855,0xa0f0a00010041f000),(4381,0x4f4601180081c0a1300d),(23606,0x7001000000014041f013),(25692,0x2565004014041f009),(16232,0x14500005a002014041f00b),(32652,0x153000000000814041f017),(20752,0x12400080000814041f017),(1383,0x740444107000018061f000),(22887,0x58a55008014041f003),(10149,0x434d80004818061f001),(19179,0x5050a54020014041f001),(20380,0x340f0d359000018081f000),(13336,0x1aa48030000000018061f000),(19498,0x18000100140613001),(9206,0x800012460d2800001c061f000),(5031,0x3a03a4000000014041f000),(30868,0xd0000000028140613001),(13851,0x30e00200c0413005),(3458,0x1004c0080140613001),(8947,0x481c088000014041f000),(10819,0x2900000000140613000),(10303,0x340c0000000180613000),(11840,0xa8e7c04900201c0a13005),(15830,0x2801700000814041300d),(6333,0x10c0100010100413005),(400,0x4f3be02a00000180a13000)]
private def state57 : State := follow initial [19,31,67,151,571,4567,4831,8191,9661]
private def pick57 (s : State) : Option Offer := wordPick s 16381 [(5155,0x5905080100413003),(3898,0x88075a803a00001c0a1f013),(13549,0x5bb000003800018061f000),(5173,0x51a004410014041f003),(14660,0x3ba3b040000460001024121f00d),(9928,0x36801c003802014041f007),(3605,0x7024000008014041f001),(2986,0x2c0681205010014041f001),(7400,0x166c016c4a50010020071f001),(13409,0x5000134000801c0713001),(7244,0x2a009d000000200a1f013),(366,0xc30c000001014041f007),(6677,0x9824900008014041f001),(616,0x929000500801c061f001),(8810,0x14a40a400018061f013),(5701,0xbb00601802814041f001),(7421,0x160b80004014041f001),(15669,0x5155302800014041f000),(9014,0x8800000140413011),(10750,0xe00014646460000200713000),(14502,0x1e01e000100413000)]
private def state58 : State := follow initial [19,31,67,151,571]
private def pick58 (s : State) : Option Offer := wordPick s 4093 [(3113,0x4c026000180613011),(1039,0x10bc0006b0c000d32400020382313005),(1121,0x606c010100411009),(4021,0xe006403580001c0711000),(1415,0x7c0e018140611005),(3951,0x48010000140413011),(1725,0x5c020181013003),(3096,0xdb60000010041f000),(2962,0xb50bb00010041f000),(2882,0xf00000810041300d),(1080,0x90005020100413003),(2710,0xd040100813001),(1391,0x2800180040140411001),(3424,0x3925124000180811000)]
private def state59 : State := follow initial [19,31,67]
private def pick59 (s : State) : Option Offer := wordPick s 32749 [(22603,0x8aa0e02014040d003),(21418,0xb4e12c04010040d007),(6838,0x266031c100140411001),(11698,0x11a000a88040180611005),(8941,0xd803fc0098cc28000020071f000),(28476,0x5aa0002010040d007),(23642,0x22800014041100d),(5834,0x4d4080140411001),(5172,0x703568000180611000),(12991,0x7000800c040d001),(19624,0xa01a6000000140411000),(11060,0x595903010040d001),(24109,0x38001c001814060d003),(30531,0x390000000201c120d001),(14300,0xb00097bc05014080d003),(5642,0x6b00000010040d000),(7157,0xacc6605010040d001),(18803,0x4ef8172bd2e02230001830200d004),(26843,0x220050002018060d005),(20424,0x70000b4080000200713000),(20091,0x1dc0000000100413011),(1827,0x2088000000180613011),(6029,0x6600000020180613005),(25348,0x1201400020100413005),(15177,0x1e0b94054000014041f000),(13744,0x160880003000014041f000),(371,0x25274000000000000201013000),(13559,0x1e035a02014060d005),(13767,0x80340000018140411006),(28921,0x3350002cb0000180611000),(2890,0x680001010040d003),(14204,0xd2c0002014040d005),(15351,0xcdf0000001c070d000)]
private def state60 : State := follow initial [19,31,103,127,271,541,3343,3967,7933,8191,69247]
private def pick60 (s : State) : Option Offer := wordPick s 16381 [(13676,0x1b2c0c00010041f013),(3309,0x172000c60008014041f007),(3116,0x2a19f84e40003080017ef34000882c131f003),(13130,0x17401d6b3808014041f005),(8140,0x5c006b010014041f003),(3281,0x2100002814041f005),(1641,0x200029452805014041f005),(1474,0x640000010014041f001),(4479,0x1202c005808014041f005),(15865,0xc0367c0022000018061f000),(11895,0x130014a0008014041f005),(9905,0x18780020882138004028121f007),(14939,0x1f3000000014041f013),(10439,0x320600000004014041f007),(3026,0x8358019c008484002020071f007),(10447,0x1412020142802001c061f001),(11776,0x88e0008e3002018081f005),(2417,0x240044063010014041f001),(8568,0xdd21200010041f013),(2757,0x228d03400014041f013),(16200,0x2380460058b0000401c061f007),(3257,0xa210800820a4290270010028121f001),(15902,0x24330ce3319260002824121f005),(11291,0x2604dc000002814041f001),(5121,0x145931004000014041f000)]
private def state61 : State := follow initial [19,31,103,127,271,541,3343,3967,7933,8191]
private def pick61 (s : State) : Option Offer := wordPick s 4093 [(3623,0x5238a000e0030180613001),(2176,0x440100000018041f013),(1993,0x380015a50004814041f001),(1763,0x180b24c04800014041f000),(373,0x2580000100100413005),(2503,0x1d2cc00010041f013),(1515,0xbc90000014041f013),(2906,0x551300000a000000001024071f007),(2805,0x221c000410002001c061f001),(170,0x176bae800018061f013),(3715,0x2e00006c0000000201c061f007),(3460,0x118f00022000a00001c061f000),(1871,0x2a001f400001814041f001),(887,0x16004da84000014041f000),(2000,0xc400600080140613005),(2020,0xa0006c0120000014041f000),(2692,0x70000880c0000014041f000),(2005,0x2e07240048000140813000),(3430,0x196210a854000824121300b),(2601,0x960020100413005),(166,0x440080140613001)]
private def state62 : State := follow initial [19,31,103,127,271,541,3343]
private def pick62 (s : State) : Option Offer := wordPick s 65521 [(55748,0x50210008018041f001),(24937,0x2e1c040180611003),(23792,0x2810000140411000),(64385,0xf2000010100411007),(55230,0x2a00000a0000014041f000),(8193,0xb1c0070140000014041f000),(26129,0x2200855400000001c1011000),(64845,0x2015000018140411001),(16080,0xd0500000000180613011),(2206,0x40040413001),(63974,0x5823600000014041f000),(58922,0x80009f487a00000020071f000),(7673,0xa280800c0413001),(37211,0x222080000014041f013),(38202,0xb00339c0a80000001020071f009),(50033,0x3200000010140611005),(29619,0x2643e27801d00000241211000),(59182,0x280001a040140611003),(35737,0x100016000140413011),(53558,0xc011c001ebe0000200713000)]
private def state63 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,190387,524287]
private def pick63 (s : State) : Option Offer := wordPick s 16381 [(16038,0x20930126040014041f001),(2733,0xba800300c5002814041f005),(5494,0x980c04810014041f003),(10273,0x4822058168020014041f003),(16111,0x3fa00000d005014041f003),(7556,0xc0005a004014041f005),(12707,0x18afd1e0e800014081f000),(9049,0x31944007cc0e0000020071f000),(11153,0x12054300300005018041f001),(1740,0x48022af4020018061f005),(10118,0x502b866f003010041f007),(8727,0x10381206000014041f000),(13811,0xb19866808814043d007),(6953,0x132acab008814043d007),(4484,0x40050053804810041f005)]
private def state64 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,262111,349051]
private def pick64 (s : State) : Option Offer := wordPick s 32749 [(15553,0x59a320002814041f003),(18173,0x95d00002a002018081f00d),(32441,0x2801401410014041f003),(12308,0x110004004018041f007),(18256,0xd54003000814041f015),(5964,0x168c2000c041f003),(9817,0x40008802814061f005),(29452,0x524c000005e002018061f00d),(22249,0x140898008804814041f005),(16188,0xc0354004002814041f007),(31138,0x13000009808814081f007),(29531,0x5ea000017004818061f007),(26259,0x2a400000a008814041f007),(29921,0x14000c0b000014043d01f),(610,0x4826700013008814041f005),(8029,0xd31580000f50001024121f00d),(5100,0x1d19680026000818061f015),(22963,0x7083000d8000000e8000020071f000),(6362,0x4000000c3002018041f005),(1404,0x120e17608010041f003)]
private def state65 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,262111,524221,524287,1048573]
private def pick65 (s : State) : Option Offer := wordPick s 32749 [(31374,0x2608800031aa001014041f015),(22147,0x240025949002818081f007),(15959,0x980a03800e020014041f005),(29732,0x601c06a010014041f003),(19502,0x14c0480b2020014041f003),(31563,0x104345c800698a0000024121f000),(19291,0x6b050300002e94220008020071f009),(5478,0x8000003de0002814041f007),(25106,0x1c0064000010014061f003),(22435,0x240000e0000000000081c061f015),(17191,0x4a000014014000818043d019),(9610,0x20007cdc8000014043d000),(15589,0x900010abd2000014043d000),(6728,0x332d0020a000014061f000),(5523,0xe00d80000c041f000),(6937,0x360380e0000814041f015),(15714,0x12d04a20b810014081f003),(29523,0x2e5402a800000481c071f001),(13603,0x20800008004e22390000020071f000),(1822,0xb404a0000481c061f001),(27605,0x60064a10040814041f002),(32386,0x2e00003d005008818061f002),(4289,0x94020918020818041f002),(15989,0x280002600000014043d01f),(4230,0x60b00000000173a3e08000a5ecf53c0000003c233d000),(28182,0x120000001040a008018041f009),(26954,0x1c004c000010814041f002),(18219,0xdc68000000104382f0000024071f000)]
private def state66 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,262111,524221,524287]
private def pick66 (s : State) : Option Offer := wordPick s 16381 [(3785,0xc0c80057a1e012014041f001),(311,0x2180018800052668000101c0a1f015),(11412,0x18000006322c002814041f012),(780,0x4a1480000000670000020101f000),(5445,0x91805014a6011014041f001),(5147,0x2986c74002928000020071f000),(11160,0x110027e64000004dee0000024121f000),(7529,0x7014040172000014043d01f),(8876,0x46000492000008818043d00b),(10622,0x3c008000014043d01f),(636,0x21b00072000018063d000),(10367,0x3c0c0418040814043d001),(59,0x100600008816003814041f00c),(8167,0x80009c000918040818041f002),(3747,0x610300060900101d0000020071f000),(8557,0x280a2a0297c6002818061f008),(8076,0x1200360003814041f004),(15637,0x8024008020018041f001),(307,0x240001c0a800014041f000),(1847,0x3c05341c7008014041f005),(14303,0x51000000004c80440003020071f005),(12197,0x548002ac800010041f000),(701,0x1401740001400001c061f000),(14728,0x11013400f1e0000001c081f000),(4504,0xe04028028c000018041f000)]
private def state67 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,262111,524287,657703]
private def pick67 (s : State) : Option Offer := wordPick s 16381 [(14179,0x700113018a004814041f004),(12292,0xe018002100001814041f00c),(5374,0x7074093810014041f003),(8689,0x61114b80017380003b85dc252e00020034221f003),(14129,0x500000024a008814061f008),(14962,0x12fd1b60000000e8873200040034221f005),(15919,0x68000a804014061f00b),(3156,0x140e00018004014061f00b),(8944,0x5fe0000000097a000001082c201f004),(12572,0x49660335a5020014041f003),(5798,0x180000f0004014041f005),(6767,0x228e00d80140000301c061f003),(8531,0x30082000290c00401c061f005),(7964,0xb1e000db0dc4001818061f00c),(595,0x580030002810041f00e),(2323,0x41c000278c000014043d01f),(10036,0x1d9000000d401001c071f005),(4192,0x23a0001e8002814061f00e),(13084,0x4b035e5f001810041f00c),(3790,0x17b32003b641208001824121f001),(5527,0x485000000818041f005)]
private def state68 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071,262111]
private def pick68 (s : State) : Option Offer := wordPick s 65521 [(3905,0x151542008005014041f003),(704,0x100400000018041f013),(26489,0x2022b36804010041f007),(27976,0xb80ae6810014041f003),(47920,0x5f6807808818061f002),(8403,0xc58b402014041f005),(64792,0x1401e65c01810041f00c),(7183,0x30019015ef020014041f003),(52064,0x6000008801814041f012),(32183,0x35032011001818061f008),(48537,0x24cb800b265c4002020101f005),(47813,0x305845cc001810041f00c),(55490,0x1b0301dc03010041f001),(10402,0x4e3ef07808010041f007),(51391,0x303d82e404810041f004),(58153,0x320000e70001814041f00c),(40900,0x8000700004814041f001),(49569,0x2d423ba410010041f003),(28345,0x1c001ea820010043d003),(23579,0x241daedc10010041f003),(39281,0x106ac066803014041f003),(30671,0x1ca012000002820101f002),(33711,0x15201a80000001820101f001),(51720,0x381b102013006014041f001),(25843,0xb054000002814041f004),(6048,0x4b4ee7820080014041f001),(60495,0xe003a40496a006014041f001),(53737,0xe28005825e010014041f005),(51819,0x5bf1c45b00a11000181c0a1f010),(4323,0x2a802108004014041f005),(10640,0x400067e7008010041f003),(47239,0x30000622a004814041f001),(15163,0x1122d840006c290000024101f000),(18239,0x918076316002814041f00c),(64553,0x1415400a8000014041f000),(18465,0x30a5b80a0002814041f004),(12859,0x920e03801014041f005),(60992,0xc000e17498000018061f000),(57435,0x56e33c5509d0006018061f001),(31454,0xb6000a0004814041f004),(38057,0xc03ab605800014041f000)]
private def state69 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,13183,131071]
private def pick69 (s : State) : Option Offer := wordPick s 262139 [(75806,0x24c49520000014041f013),(152138,0x1c0a40000002018041f007),(144616,0x1425414002010041f007),(227335,0x333c0750400000018081f000),(111585,0x61a65800014041f013),(58006,0xc00b0104000018041f013),(259915,0x6005c0924020018081f001),(242416,0x5c02e52820014041f001),(188987,0xc0048063000014041f000),(96977,0x19018001018061f007),(150566,0xe8b177fa800001c071f000),(113253,0x140018f47808014041f005),(260514,0x3422b4001810041f005),(224331,0x1805c052801814041f001),(78668,0x640600002018061f007),(217848,0xb00e002940004014041f007),(134941,0x11f024a02801014041f007),(233354,0x3003e2020010041f001),(34933,0x240001c7002018041f005),(213843,0x397a80007020818061f001),(161120,0x4fe000002014061f00b),(69017,0x2800233004010041f003),(64269,0xd0e013868a00001c063d01f),(168870,0x2352d14c534002020073d00d),(256272,0x4ea903261b2b0002020073d00d),(72152,0x28180a000014043d01f),(180821,0x7042001fc01050002824103d005),(48674,0x5c40000e4002ad40000000000030131f000),(12579,0x1b0742e1d1d20000020071f000),(109217,0x7804aee8020010041f001),(21716,0x3f03241132c0038000020071f000),(7854,0x1468000014041f013),(70686,0x11005020000001018041f007),(46765,0x1f27c012000000018081f000),(214744,0xab8c62800014041f013),(97723,0x918a03a107008014041f007),(84769,0x58e702d60004014041f007),(197183,0x7a84cef2810010041f001),(206443,0x5a736d0079e003018081f001),(47774,0x5eeb07008018061f001),(63675,0x70032c8b1c00101c061f005),(34982,0x2801837402010041f003),(139017,0x123016b6801814041f002),(95892,0x583bc554020010041f001),(57330,0x5834b233c6d94980000200b1f000),(157976,0x6c033280d34030005018081f003),(137227,0x40a7f1407002014041f007),(58764,0x168648009002014041f007),(148199,0x330017639d29912a8000020101f000)]
private def state70 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,16381,63463,131071,210943,524287,1048573]
private def pick70 (s : State) : Option Offer := wordPick s 32749 [(24335,0x74a6402c03257c004018081f00d),(16892,0x980a0014a0004814041f009),(22166,0x110027400007200181c071f00b),(23626,0x95500003f000018063d01f),(25135,0x100006602e02e001018061f00d),(28636,0xc0800008500000da930020024121f003),(12586,0x1c0000f001814061f00b),(9278,0x7a10380000000001024071f009),(31364,0x8fe675c61e62f000000000034200000034221f000),(13234,0x44803c000b0b478001020071f015),(19855,0x260002e09820014061f003),(19054,0x16800062040018061f003),(21293,0xd1d0012000814061f01a),(28069,0x449500000057490002020101f00d),(2826,0x60006100002290810020820071f004),(31859,0xc800001800000014041f000),(4463,0x2402000d40b9c001018081f015),(18209,0x4e026874000018061f000)]
private def state71 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,16381,63463,131071]
private def pick71 (s : State) : Option Offer := wordPick s 65521 [(44922,0x20a29e48000014041f013),(43163,0x938011a004814041f001),(25759,0x48004e66010010041f005),(26071,0x15053729f010018061f005),(53503,0x1a5b4c0c300002020101f00b),(29292,0x280b004814041f001),(28949,0x47b0783b803810041f005),(46638,0x2e8004c10014041f001),(17517,0x4022504c08814041f001),(6821,0x4306743808810041f002),(25447,0x2cac4028a74f74011018081f001),(64629,0xe9071a7020014041f005),(12546,0x5000f001014041f00b),(21875,0xc40000013c03f0008020071f005),(934,0x9c003f000000818061f00b),(11248,0x16d0028b002014041f00b),(33657,0x30aa834004dab0000020071f000),(47258,0x9402b4008c480000200a1f000),(52219,0x1e78079d554008018081f005),(52515,0x3865e655801810041f00c),(55621,0xa048114800014041f000),(5506,0x1c343af401810041f00c),(34814,0x303c026402810041f002),(50795,0x6002487004814041f001),(16673,0x16804208040014041f001),(8174,0x1128040e380008818041f001),(40727,0x1a547808014041f005),(25003,0x270d2801814041f005),(32621,0x6070063000014041f000),(25475,0x286068060000014041f000),(60733,0xa80240002818041f001),(47420,0x25c3b9c02810041f003),(38517,0x205031085298009014041f003),(43642,0x8d0c052800000014041f000),(34616,0x2d0c07800f000014041f000)]
private def state72 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191,26161,52321]
private def pick72 (s : State) : Option Offer := wordPick s 16381 [(6203,0x90750020100413005),(9178,0x1b600a02014041f007),(11621,0xbf4000010041f013),(10505,0x140988000014041f013),(10068,0x62d1920c000020071f013),(8320,0x5001702802014041f007),(6362,0x160003402804014041f005),(7485,0x112040002681500002020071f007),(9787,0x712f720000018081f013),(12429,0xb03179b000002018081f005),(9195,0x11014004002014041f007),(15115,0x360416200001014041f007),(6219,0xe00311a0010014041f001),(12340,0x275001305752910fe000102c131f005),(652,0xb2005802400101c061f007),(13776,0xf468000014041f013),(14621,0x1180054ae0400000010200a1f007),(6239,0x1701dc00001014041f007),(16294,0x225001540008014041f001),(16319,0x3715028001f4d0e40000001030201f005),(1595,0x3c1c0008014041f001),(2803,0x980148001018041f005),(6468,0x18001eae0000014041f000),(11140,0xa0060040100413003),(11121,0x452ca8000001c0713000),(5495,0x2e838e00028180613002),(11718,0x4658c00040140613005),(10095,0x7a0000014041f013),(3996,0x12792400014041f013),(9921,0x50000b2001014041f007),(2857,0x149000194804014041f005),(3127,0x15a00000c12008818061f001),(9410,0x86d4008c180264008020071f005),(8927,0x240301602801014041f007),(5447,0x17b4034a70d000018081f000),(7609,0xb00e5700e0003014041f003),(1103,0xb70814e401e014000020071f000),(5911,0x78284f70000010041f000),(10857,0x2e00200000140613000),(5860,0x2940c0130000180813000)]
private def state73 : State := follow initial [19,31,103,127,271,541,3967,4327,7933,8191]
private def pick73 (s : State) : Option Offer := wordPick s 32749 [(7512,0x1b8002a8060100411001),(30469,0x1a594180088100413002),(22191,0x143dc665002818081f00c),(5635,0x2ef000088140613001),(18948,0x5001260000014041f000),(23421,0x3057b0cb28110140613001),(23350,0x1cf8080100613001),(30228,0x281f8200c0613001),(2449,0x2d01c00000180a13000),(32477,0x10000080100413001),(18561,0x3003999400010041f000),(29918,0xd4a0e000100413000),(16079,0x1c03028000100413011),(24005,0xd81a528000814061300b),(31929,0xa004d080000014041f013),(6958,0x17028c05801014041f00d),(30261,0x1c000160a800014043d01f),(7347,0x5c0031419002814043d009),(19096,0x500484c0010010041f005),(15430,0x11016000004014041f005),(10200,0x98001a467020018061f003),(28202,0x8c003e046b96000018061f000),(7993,0x203c202003010041f001),(7096,0x8a800010c38d6a12580000038221f000),(13532,0x1ca258003ac92004018061f007),(9612,0xd0b647c555967002001c0a1f001),(18687,0x34c8f8a153c6400281c0a1f003),(27828,0x882874004014041f005),(16910,0xb000cd9519002018061f007),(26953,0x110a0269e0a00001c061f000),(23683,0x2040000226cf0f0000020071f000),(28235,0x2140200028100413008),(25089,0x96600b4800101c071300b),(13222,0x2dc31800010041f013),(10888,0x5000e49608000014041f000),(113,0x1812c1400010041f013),(1490,0x11002ce06800014041f000),(26961,0x35004b7802010041300b),(11145,0xd280a4e0000180613000),(10134,0x1da481d80000140813000),(32431,0x6ca0000040140611003),(24899,0x2e0000000140413011),(732,0x2d818040100413005),(21610,0x50020768200140613001),(24345,0x7000073e000010041f000),(27432,0x140000040100411003),(31140,0xf02c00000180613011),(10321,0x380a80010140613005),(19934,0x1812000000140413000),(19654,0x48e038000140413000)]
private def state74 : State := follow initial [19,31,103,127,271,607,991,131071]
private def pick74 (s : State) : Option Offer := wordPick s 65521 [(46840,0x1745800b00090140a13003),(63093,0x921c701c00014041f013),(38673,0xe0f80000004014041f00b),(34694,0x580e00010041f000),(51670,0x200018080001814041f00b),(55569,0xc5002312808814041f001),(35271,0x3540701400014041f000),(4103,0xf601c054000014041f000),(51436,0x300100563000018061f000),(1954,0x282850198c008014041f00b),(4451,0xe333a68b983fa000a01c0a1f005),(63775,0x16896d805c4002018081f015),(25940,0x10540ac0000818061f015),(48802,0x3ec054000814061f015),(43373,0x403ebb80a010041f003),(62462,0x28001096005018081f003),(65042,0x320002e06000014061f000),(41512,0x2402222000010041f000),(57454,0xd2b5268808814041f002),(25574,0xa000548001814041f00b),(49872,0x20e001e76008014041f005),(39039,0x3016b02950001814041f00c),(60953,0x1db58011514020020101f001),(43778,0x71805801014043d019),(22130,0x402900000000018041f013),(12630,0x3c04c0000010014041f001),(16370,0x6e1c070004014041f00b),(16236,0xc0894000004014041f005),(13727,0x14000355940002818081f00b),(32798,0x277328000000014041f000)]
private def state75 : State := follow initial [19,31,103,127,271,607,1213,8191,13183,524287]
private def pick75 (s : State) : Option Offer := wordPick s 16381 [(10735,0x49e0089dc5005014041f00b),(6628,0x9cd85c00106d1c25f4ff0000b030201f001),(14917,0x2f0901d8480201c071f005),(12562,0x70dd02010041f005),(4780,0x13400ec03010041f003),(1699,0x240a92401814041f012),(11438,0x60c2000000000000002cc80004838221f007),(9094,0x5bbc46d803010041f00d)]
private def state76 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,190783]
private def pick76 (s : State) : Option Offer := wordPick s 32749 [(14728,0xc2c0b0002814041f009),(22130,0x3980b2030a1b400581c101f001),(14134,0x3802f02c00010041f000),(5435,0x27fad6400014083d01f),(22397,0xb001804014041f005),(2980,0x503462b008014041f003),(31689,0x718028006040014041f001),(13680,0x2c5380ac020014041f003),(21894,0x1528000862004818081f007),(27059,0x5801439d08005814041f001),(15261,0x400d5000014043d01f),(6480,0xb0000b8000014043d01f),(29069,0x2f27000014043d01f),(17906,0x8000d5000014043d01f),(30998,0xb001700000014043d01f),(29296,0x240b808db000018083d01f),(7120,0x1406600b3bc000018063d000),(27572,0x15c22003810041f001),(24860,0x28dc000e00e002018061f00b),(31400,0xa000b10000014041f000),(30904,0x100016003000014041f000)]
private def state77 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,210943]
private def pick77 (s : State) : Option Offer := wordPick s 32749 [(1439,0x470c85918d8d801600038200a1f004),(13516,0x4c87e606010810041f002),(13876,0x106c87a0003bba00000000008034221f005),(10273,0xf4c0000bc9000818061f015),(16176,0x16e00000000814061f013),(15481,0xe3a0640004018061f005),(3045,0x3b8f900007040014041f001),(15087,0xed9c003804014041f00b),(6189,0x1ebd4343800000020071f000),(12301,0xaa00a02802014041f00b),(20471,0x9c00a052800201c061f00b),(8339,0x212213a000f1a90c00010034221f001),(19905,0x820089100101c081f00b),(13497,0x1a01c0000010041f000),(467,0xcb00031804014041f003),(26676,0x48440000000201c061f003),(29564,0x2f2003000014043d01f),(28794,0x98000a004014043d005),(12846,0xaa80005000014043d000),(21720,0x2204a408014041f001),(435,0x5125014a9008014041f00b),(18215,0xc654000000014041f000),(3910,0x5d0020b800000001c061f000),(13562,0x51001ca0000001c061f000),(23287,0x980ab5820014041f003),(24334,0x1426667401810041f00c),(16132,0xe0900082800014041f000),(9867,0x8c02c01c018724010818041f002),(28430,0x14143800b020014041f001),(9332,0x180095000000814041f017),(13422,0x538004002010041f013)]
private def state78 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,253951,308101,524287,8126431,67108351,260045791]
private def pick78 (s : State) : Option Offer := wordPick s 4093 [(2967,0x4001830006000014043d01f),(292,0x5e5aa92a91c004818083d00e),(466,0x70347381c020014043d005),(673,0x2b80000000425028000420008024103d00f),(3727,0xb20058b005400a81c063d002),(2672,0x540009c0042004018083d00d),(1629,0xb580000142000002980002828123d00e),(1730,0x7a3b698003a000018063d000),(335,0x2400b0000000014043d000),(1367,0x7803b33004010043d00d),(1705,0xc800b5294004014043d00d),(3666,0x2d00018600003818043d003),(3742,0x1600024112400001c063d01f),(1206,0x220021ce002014043d00d),(585,0x320290a142800001c063d000),(1455,0xa00080800020000018043d000)]
private def state79 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,253951,308101,524287,8126431]
private def pick79 (s : State) : Option Offer := wordPick s 4093 [(206,0xe814001c0c021014041f001),(2436,0x16418e5000014043d01f),(1453,0x10044649004014043d00d),(1706,0x91ca7003014043d001),(2419,0x9000029405000014043d000),(2629,0x1409d324004014043d00d),(131,0x3ab420c000014043d000),(687,0x3cd80335803010041f00f),(1554,0x507aa80010810041f008),(1905,0x820321e3c00001c071f000),(667,0x1580a280000018061f000),(1227,0x4870000001810041f00f),(4072,0x1502028a000018061f000),(3751,0x10a5c00a000014081f000),(4063,0x8a82a28ca002018061f015),(3999,0x2dc38019003814061f00c),(3264,0x2000004814041f008),(93,0x17d8017000814081f01a),(1183,0x380116800014041f000)]
private def state80 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,253951,308101,524287]
private def pick80 (s : State) : Option Offer := wordPick s 32749 [(21307,0x17100600010018041f007),(31197,0x2806ad020010041f005),(358,0x1ee00080c041f01a),(20851,0xc0044ce000014041f000),(240,0x730c8004220b9b0011020071f001),(13476,0x85e88005e003018083d007),(9697,0x880060020d010014041f005),(17915,0x2200b7ca020018061f003),(28939,0x34dc0019c5005814041f002),(23422,0x1230286004014041f00b),(25960,0x11000f49418010818083d001),(13068,0x1001c007820014041f001),(21108,0x2800b810014041f003),(25555,0xbc48129001014041f013),(7809,0x97578c463c00001024121f015),(20642,0x680002f80590004820071f002),(31582,0x83c0d0040014041f003),(11406,0x2289e7d2002018081f015),(7982,0x2cf5004814041f002),(29037,0x36a00123400001c081f000),(32511,0x481b8de12000018061f000),(12377,0x12000078020014041f001),(10098,0x5f6010018061f003),(28411,0x70078004010041f00b),(26118,0xa090280000014041f000)]
private def state81 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071,253951,507901,524287]
private def pick81 (s : State) : Option Offer := wordPick s 4093 [(1739,0x980055816080014041f001),(3374,0x1016b80492bc6006818081f001),(3694,0x30205004814043d009),(3244,0x48004400020810041f001),(2386,0x120c00c08010041f003),(3656,0x410002c00014043d01f),(2485,0x10001ae0004814041f001),(3581,0x380331408810041f001),(110,0xa00310e51e0002814041f00c),(2757,0x192e8010005b90c028103acaeb514a00001834221f00e),(1397,0x120382e5000814041f015),(3446,0x68500000810041f013),(1210,0x3491e6700002d6440000824121f015),(342,0x12b4980000000818061f013),(962,0x3b55000000801c071f005),(2923,0x258003c00010041f000),(1413,0x220020000001014041f013),(3481,0x44001f004aa003818081f003),(3175,0xf003605020014041f001),(3921,0x293000a56002014041f00b),(1943,0x1b000008008014041f003),(3053,0x26006180000818041f013),(2484,0x689406000014041f000)]
private def state82 : State := follow initial [19,31,103,127,271,607,1213,8191,16381,131071]
private def pick82 (s : State) : Option Offer := wordPick s 32749 [(9282,0x370000070030100613007),(18828,0x2c0002c07df008018081f005),(7501,0xbf020a02801814041f00c),(27482,0xb9c0098000001c061f000),(27745,0xc01c042002814041f002),(23389,0xe8120314c7008814041f002),(25755,0xd8c0007010018041f007),(24074,0x154ade504956270002020121f013),(9583,0x3bde68800014043d01f),(7395,0x3452c7000014043d01f),(26457,0x5a94015a8006018083d001),(24011,0x894122804014041f00b),(8872,0x12007010810018061f001),(12930,0x8cc6e08000018061f000),(18420,0x2f0000002014041f005),(11179,0x1e03595bc000940000240b1f000),(9162,0x36740000280a010814041f002),(23999,0x532860000000000001c061f000),(1044,0x88001388000001001c081f003),(2121,0x2fe03010014041f005),(29472,0x3c5004002014041f00b),(22787,0x23439c3804010041f005),(7932,0xcca81663000014041f000),(1520,0x270502800014041f000),(24360,0x7fc2c2501e0a8000005800000280b1f000),(2637,0x52aa183d0000003d0000020101f000),(31053,0x3d2e100c004018081f005),(23757,0x2a1009000014041f000),(23430,0x189816000018061f000),(11626,0x2200f0f13c2000078002824071f002),(5761,0x441d28001014041f005),(8151,0xa80cf0000f000014041f000)]
private def state83 : State := follow initial [19,31,103,127,271,607,1213,8191,16381]
private def pick83 (s : State) : Option Offer := wordPick s 32749 [(25013,0x1a18140100413001),(1895,0x110060100413001),(29402,0x31c300008010041f005),(26158,0x260902200000014041f000),(15763,0x14401b60000010020101f001),(23339,0x4e000000100140a13001),(25036,0xd00f200000014041f000),(27622,0xa00010a80a0140613001),(32626,0x3f020010041f005),(27206,0x300005b23000018061f000),(8183,0x24c409025b401b4000020071f000),(4993,0x110060100413001),(14825,0x314000140a0100413001),(3075,0xf0000000080140613001),(28797,0x2d23e0001f00001c0713000),(26892,0x1600000050100413001),(2884,0xf2e000100413000)]
private def state84 : State := follow initial [19,31,103,127,271,607,1213,8191,18127,131071,253951]
private def pick84 (s : State) : Option Offer := wordPick s 4093 [(582,0x280c01280000000281c0713001),(2918,0x130086146000a00201c061f005),(1930,0x1e0da4a00004014041f005),(107,0x37cc0010000004018061f005),(3804,0xd0002400008014041f005),(28,0x10000077004014043d00b),(2957,0xb800aa000014043d000),(4061,0x109c008818043d003),(2684,0x1f00000128800101c063d00f),(19,0x2200024a000000018041f000),(353,0x1280002c0440000001c061f000)]
private def state85 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,34687,131071,524287,1048447]
private def pick85 (s : State) : Option Offer := wordPick s 16381 [(901,0x5384b91225a6011018081f001),(6995,0x29b84c0000978d800501c0a1f005),(4003,0x40000a429d52011018061f001),(4241,0x50038089d000018061f000),(10065,0x16000033cb8003818061f008),(6012,0x1c001b6d010814041f002),(16156,0x5018089000014041f000),(8197,0x1c00032c00010041f000),(4705,0x13cf000cea800f0008020071f005),(13611,0x1a8000000002a8800048c0004830131f002),(14263,0x2febd48000c200201c071f009),(3486,0x3068e62fc80000000001030201f009),(2712,0x26698000814041f009),(6207,0x79cc003820014041f001)]
private def state86 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,34687,131071,524287,1048573]
private def pick86 (s : State) : Option Offer := wordPick s 16381 [(2703,0x295d1024ca021014041f001),(4604,0xab800294ae009014041f005),(12009,0x400010029d52006018061f003),(4823,0x3801d0e15000018061f000),(4936,0x6be0c010814041f002),(11493,0x24017c000810041f017),(15509,0x1640000b264000020071f000),(14115,0x13cf0cea80000f0002020071f009),(919,0x26840026010018081f003),(10458,0x3b83c0b1600001c0a1f000),(15036,0xaa32bc00e4008820071f001),(2240,0x2e7980003801814041f00a),(3935,0x56c005010014041f001)]
private def state87 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,34687]
private def pick87 (s : State) : Option Offer := wordPick s 16381 [(8177,0x29ee001c01814061300a),(7880,0x1e2c157c04010041f007),(3210,0x1100800040800201c061f009),(11455,0x4c053b1ed010814041f002),(15530,0x1467940000278001820101f007),(13374,0x171abac514e001818061f007),(1174,0x4022588000014041f000),(13177,0x77240a9808014041f005),(3924,0x182f801401810041f007),(13855,0x43a680127b6800000024121f000),(5010,0x22a500e76804814041f002),(11161,0x61c031c00014041f000),(3481,0xd201800014041f013),(7183,0xdca4812802818081f002),(13363,0x801eaca168002818061f002),(2933,0xe05cc0b7002014041f009),(1825,0x4c07b6013001818061f00a),(15700,0x1a0fa002010041f005),(8386,0x30280a0010014041f001),(2051,0x14f902000014041f013),(14654,0x3101158001e002018081f007),(5866,0x1b2868000921580418ac001002c131f001),(11147,0x880005000004818041f002),(3075,0x1e00a3f7011000018081f000),(5408,0x4c0d03401814041f002),(7257,0x2e042ca57800014041f000),(8005,0x61807b1c00014041f000)]
private def state88 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,52321,131071,190783,253951,524287,1048447]
private def pick88 (s : State) : Option Offer := wordPick s 4093 [(3713,0x2e8030680020018061f001),(2253,0x9a8d60004014041f005),(3579,0xa00032e0004014041f005),(57,0x2c00008c0002018041f007),(513,0x7200000008304038004024071f005),(3617,0x3d82000010043d01f),(4060,0x13002a00001014041f009),(2897,0x12280007800014041f000),(1390,0x36000c803c0000018061f000),(1807,0x103e8004d3000001020071f007),(2760,0x1940001a4039800008020101f005),(2577,0xa89000009000818061f013),(1277,0x12ca00000000000101c061f009),(630,0x2e0000f13804814043d001),(669,0x5b4140c000007a0a0002824073d005),(2538,0x280a0c800014043d000),(1047,0x1aba028c80028000018063d000),(3885,0x280001206000814043d013),(2271,0x8a4050004014041f005),(637,0x100078090020014041f001)]
private def state89 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,52321,131071,190783]
private def pick89 (s : State) : Option Offer := wordPick s 32749 [(12496,0x300d000000014041f013),(26345,0xb8d60001010041f007),(32676,0x12e81100000001020071f007),(24528,0xa033200008014041f003),(4143,0xa00c1a000002018061f005),(32442,0x51ac00008014041f005),(16734,0x2ab800010041f000),(9260,0xa0065c63000014041f000),(4503,0x2802c15402010041f009),(3673,0x24000000208004018041f007),(10961,0x18001806a000014041f000),(21320,0x360001000000014041f000),(10988,0x7c9400002014041f005),(8002,0x478000002014041f005),(5884,0x4e00000256460441100000280b1f000),(10890,0x61a2778000014041f000),(13319,0x18b60000010041f013),(17881,0x3c8408018061f003),(12699,0x5b937491a150000024121f013),(20552,0x28009010818041f001),(7530,0x2f052808014041f003),(3539,0x55876002014041f005),(22824,0x54018b4064f4000020071f000),(22992,0xea027200014041f013),(23788,0xd7724a7bb0720000010030201f001),(30549,0x2c069c10014041f001),(11709,0x222500401c061f003),(9119,0xa0bb002014041f003),(15649,0x16006c01014041f005),(1493,0xa06001014041f005),(12066,0x2a00004f7800818061f007),(14826,0x37b400fa008020071f001),(23285,0x9a804014041f003),(12769,0x1a07d0800018061f000),(14929,0x10800994200004020071f003),(5091,0x1760004014041f003),(20153,0x1a9023000000014041f000)]
private def state90 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,52321,131071,253951,262111,524221,524287,1048573,4194271]
private def pick90 (s : State) : Option Offer := wordPick s 4093 [(3127,0x7d078005004010041f009),(1646,0x70000000810041f01a),(551,0x1480a0a00a000000818061f01a),(3563,0xe007980010814043d001),(716,0x1f40100020014061f005),(1737,0x344001400f90c020020071f001),(232,0x32000349cd130010020071f003),(1524,0x700001ce6020014041f003),(2840,0x29444008c8c440000200a3d01f),(2626,0xa8840478e8401001c0a3d007),(1193,0x343564002810043d003),(3334,0x16a9988001578004bb00041380001030201f015),(1125,0x1e880780056001018061f013),(364,0x2b805000000814061f01a),(525,0x1f580b40000801c071f005),(3774,0x56c00001589466000010824101f002),(2811,0x9000d08002814041f005),(1957,0x2aa5000099300201c071f005),(1455,0x5d4031800014043d01f),(668,0x3657c14c4c4000020073d000),(1987,0xa00007000818043d011),(183,0x3016004800014041f000),(2119,0x15000c53800014041f000),(3466,0x4c00a0010014041f001),(3601,0x71a800000001018061f007),(3390,0x49809800c000014041f000)]
private def state91 : State := follow initial [19,31,103,127,271,607,1213,8191,26161,52321,131071]
private def pick91 (s : State) : Option Offer := wordPick s 4093 [(3082,0x8b001290050140613003),(3783,0x43180000000001c081f000),(1885,0x40000967060c1804001c061f001),(1289,0x27000000871e12a4a9840008028121f005),(270,0xb3c05000af004014041f009),(3261,0x1f250000004014041f005),(2028,0x2ab87ccd010010041f005),(1047,0x1cca335b1008014041f005),(391,0x4818950011040014041f001),(559,0x10300120010014041f001),(2885,0x1ca01e10010041f001),(3546,0x4e0240010018061f003),(2538,0x116640a013c010020071f001),(3310,0x132100000010041f000),(3177,0x15cf804480004f8008820101f002),(2894,0x503e00000014041f000),(3056,0x998c5a8008003814041f002),(297,0x16000d80000014041f000),(2492,0xa140035408014041f001),(3646,0x6c0040000814041f009),(1776,0x1360ed2fee00c718e474000002c131f000),(3122,0xd00c880000000014041f000),(1994,0x880aaf0000000014041f000),(1281,0x60008b0000000014041f000),(2971,0x16c0000200100613001),(3043,0x9aee00020014041f001),(2339,0x80e031801400401c061f003),(1620,0x14137820014041f003),(983,0x9c0251d8000020071f000),(897,0x60d193000e00001c061f000),(1559,0x26a019800000014041f000),(934,0x3d0004a6000000018061f000),(84,0x800aa00000000014041f000),(190,0x14501a400000014041f000)]
private def state92 : State := follow initial [19,31,103,127,271,607,1213,8191]
private def pick92 (s : State) : Option Offer := wordPick s 16381 [(2976,0x100000b100080140411007),(113,0x1e0280e58010014041f007),(7119,0x2243a7410810041f004),(5301,0x1759af402810041f00c),(3319,0x15a60262800818061300d),(10813,0x280000050100413001),(14766,0x3404000040050140613001),(10238,0x1600000100413000),(11776,0x1c80696405900401c1013005),(12830,0x1320000028100413001),(3958,0x14a000000140613000),(12624,0x1a0dac000100413011),(2003,0x5f2a0101400101c0a1300d),(15139,0x274000000014041f013),(14132,0x520000000018041f000),(13058,0x340800000004014041f007),(3604,0x280060000010014041f001),(9535,0x980300000004018041f005),(2381,0x788020100413005),(1859,0xf554f900010180713005),(11504,0xb81d00080180713001),(9651,0x192d6a40000010030201f001),(2953,0xa0000018100413003),(5070,0x384c020100613001),(11238,0xe07a900010041f000),(1041,0x3007ac200000000000240b13000),(3082,0x5202490000180613011),(5362,0x27870000002700018281213006),(1377,0x48000b80010140613005),(11875,0x2320e9110000180613000),(11831,0x3156318000100413011),(13085,0x213cf5cf0000180813011),(6097,0x35ddd8080100413005),(14399,0x46e80040100413005),(3032,0x9800007fe00000140613000),(9550,0x400066000018100413008),(3655,0x2300001ad0000140613000),(10017,0x3cd6d3ee0000140813000)]
private def state93 : State := follow initial [19,31,103,127,271]
private def pick93 (s : State) : Option Offer := wordPick s 4093 [(3726,0x1f29404014040d003),(2010,0xf0e0010010040d003),(506,0x394350048b01001c070d001),(455,0x1602fc8e5000018061100d),(3669,0x242ec000100411000),(3187,0xa8e82cf0000180611000),(2511,0x3803a52028020140411007),(2422,0x11d1491000000000000241011000),(3738,0x26a00140a014060d001),(2346,0x28ba80100c040d007),(62,0x5f00021bd00181c1013008),(3869,0x28040413003),(1205,0xac75000010041f000),(1063,0x128c4c45a000028201011004),(2907,0xe0000020100411007),(2214,0x4949b00040201211003),(4039,0x1a0500010014041f001),(3720,0x77f000100413011),(1511,0x78000bdc000140813000),(3446,0x385840100411001),(1516,0x4c1d000140611000),(3193,0xca10010010040d001),(2585,0xee14a00010041100d),(646,0x2204a8ce30000140411000),(841,0xb1d650a100201c0a0d005),(3532,0xf001460000000180613000),(481,0x3640002000000e80000201011000)]
private def state94 : State := follow initial [19,31,103,127,373,607,991,1213,8191]
private def pick94 (s : State) : Option Offer := wordPick s 32749 [(5393,0x1a30168c78018180611001),(32337,0xbdf4038cd8d8020020101f001),(22000,0x1a0060a54008014041f005),(1750,0x48005c0008014061f005),(15629,0x1c001d7b804014061f005),(3995,0x4800690004014041f005),(11198,0x2c00e28080242c0000200a1f000),(10462,0x9180050000000014041f000),(22811,0xb7a7400481c0b13001),(17903,0xc0700020100413005),(12639,0x1a054000020014041f005),(1069,0xc0e01000000814041f00b),(18622,0xb1014140004014041f005),(4542,0x4000015002202001c061f003),(24996,0x13000000020014041f003),(31204,0x280300005802014041f007),(13172,0x1acc03c001b000018081f000),(4848,0x180002c03800014041f000),(1772,0x1c5a0000780001c0713000),(4472,0x3000000000180613011),(7910,0x2300380040140613005),(24971,0x2a9000316d2819acf066000002c131f000),(32578,0x2202ac090000014041f000)]
private def state95 : State := follow initial [19,31,103,151,271,541,823,3967,4831,7933,8191,9661,63463]
private def pick95 (s : State) : Option Offer := wordPick s 4093 [(3636,0x3ce980a8000180613011),(1197,0x30017400048140613002),(3204,0xec000100002014041f007),(3325,0x4a8860000f003c00101c061f00b),(3831,0x6a8002a803810041f004),(2248,0x197b800000015aad00080240b1f005),(856,0x1a8f19000021014000020071f000),(1435,0x11980000018041f013),(2379,0x8003800014041f013),(2511,0x2280440000000081c061f007),(3943,0x580a099c00014041f000),(1608,0x1e001fde042171f80028240b13004),(1811,0xb98010140613005)]
private def state96 : State := follow initial [19,31,103,151,271,541,823,3967]
private def pick96 (s : State) : Option Offer := wordPick s 32749 [(1360,0x5d567000100413011),(12147,0x806000340020018041f001),(13159,0x102180000a68000000024071f000),(2550,0xa0f0700010041f000),(3753,0x1d9648b3100001c0a13000),(17562,0x1bca0ce000100413011),(17540,0xfc260060018180813004),(5540,0x2e0120120040180613005),(3633,0x1d0000010180613005),(9542,0x29008000020018041f001),(31893,0x2080000138a0000001c061f000),(22258,0x12e000100000014041f000),(15041,0xa42002f80044000028200713002),(5558,0x4800a9c010140613005),(31573,0x220068a05800014041f000),(13675,0x18004c004000014041f000),(14458,0x8e500000180613000),(7190,0x8e534000d0018180613004),(31730,0x5150000000180613000),(24576,0xa00000100411000),(25055,0x130c39070000180611000),(1583,0x1001a0100100411001),(30121,0x3ca71cc0100180613001),(32143,0x162c30040100413005),(8929,0x620928088140613002),(15355,0xa0d4400014041f013),(24491,0x6d10000c000000081c061f007),(7047,0xd300190020014041f001),(30434,0x1b580000001014041f005),(13645,0x1c0068e00008014041f003),(6258,0x3f3000000000012c2000291300020038221f001),(146,0x6bb000014041f013),(11489,0x1a0e820014041f001),(18577,0x108e00000400000081c081f00b),(8063,0x29800000ce46a00001c0a1f000),(5040,0x1480018064d9e000018061f000),(30283,0x7000504526000014041f000),(27921,0x160000153800014041f000),(22505,0x1d2a00010041f013),(7223,0x1600026d3800014041f000),(22787,0x293500101c1013005),(26235,0x1ec01d8100180713001),(9862,0x24001520a800014041f000),(26133,0x2801d81c028100413002),(7068,0x160000000100413000),(12782,0xaf414040100413005),(2388,0x96010100413005),(22180,0x22080140613001),(14604,0x120cc0c028100413002),(1249,0x89d0050000140413000),(26664,0xe0b80080140411003),(3853,0x10000010100411007),(2588,0x26400000137924a49000002c2011000),(9478,0xc0900000140411000)]
private def state97 : State := follow initial [19,31]
private def pick97 (s : State) : Option Offer := wordPick s 32749 [(3753,0x23454001185c003024120d004),(20105,0x168800c040d001),(4343,0x8252002014080d007),(18129,0x66e6601010040d004),(9953,0x1dab6002010040d005),(11832,0xa670000818060d005),(9993,0xc001467000818060d005),(4240,0x51b0080c040d007),(19843,0xd6008010060d001),(28283,0xc800e300000140411000),(12865,0xe000604010040d001),(16721,0x3d6d800018061100d),(12164,0x6a8638018180611001),(15655,0x6001278004014040d003),(13708,0x400a98002014040d005),(19312,0xaada01010040d004),(26461,0xc9e50008018060d001),(4088,0x8c0e001010040d005),(24026,0x17a383c000040240b0d003),(23081,0xe006002010040d005),(19786,0x2300d1402018060d005),(20818,0x1802c000014041100d),(28944,0xb0000898040140411001),(26692,0xbf400000942e0000200711000),(26715,0x380034004014060d003),(14455,0x682e0580000140411000),(609,0x1a83c8000014040d000),(4230,0x515a0d4aabdc58a468e460d90000004050400d003),(16499,0x1373402010040d004),(17365,0xa1ff610010040d001),(28251,0x29cd568001814040d002),(18813,0xbdfb09d4008180a0d005),(9502,0x260013f0000401c070d003),(15159,0x10000001014040d005),(32516,0x2e0000002014060d003),(11834,0x260000000014041f013),(3327,0x23607058140a41160000024071f000),(39,0x22542000014041f013),(9243,0x3a802001814041f001),(11817,0x849009001818041f001),(16061,0x1806dc063000014041f000),(6365,0x8800000002018060d003),(3209,0x4600000001018060d005)]
private def state98 : State := follow initial [19,37,43,271,541]
private def pick98 (s : State) : Option Offer := wordPick s 32749 [(25392,0x120020140411001),(23657,0x1d8cb30010180711007),(5801,0x326014280001c0713011),(29893,0x8a5010014041f001),(32725,0x5801442000014041f000),(30505,0xa0000000100413000),(21816,0x3de38800c0411001),(32673,0xa010049400014041f000),(20115,0x4c00008100411007),(7221,0x52000040180813003),(20855,0x3832000014041f013),(31282,0x780bb01c00014041f000),(21235,0x770000100413011),(20673,0x540020140413001),(17327,0x102bc0000140413000),(31715,0x2e041cc000140611000)]
private def state99 : State := follow initial [19,37,73,103,271,541,8191,131071,210943,262111,524287,1048573]
private def pick99 (s : State) : Option Offer := wordPick s 4093 [(1801,0xc08940b8002014041f00d),(3981,0x301299000014041f000),(3534,0x180003c02801814041f010),(2298,0xd180012000018061f000),(3992,0x2e05ac02014081f00b),(1703,0x2e800000810041f01a),(2801,0x800a000001814041f005),(3677,0x5e500a0000018081f000)]
private def state100 : State := follow initial [19,37,73,103,271,541,8191]
private def pick100 (s : State) : Option Offer := wordPick s 16381 [(10205,0x2eb0606000000020101f013),(2996,0xbac0000004014041f007),(10513,0x220780004014041f001),(8557,0x8820031808014041f001),(11935,0x7802aa808018081f001),(6504,0x5a2f392000018061f000),(3715,0x54ac600028140613008),(13314,0xb20011bc0050008820071f004),(14227,0x300381652804014041f007),(11727,0x24002e263010014041f001),(4968,0x4f800003814041f002),(8285,0x281d6ac00010041f000),(11002,0x3c18229800018061f000),(15706,0x589000016ccd2567cf9c3a3d900002003c231f001),(16336,0x1e02f0e00000014041f000),(2441,0xcb80010014041f001),(12070,0x1800dc000014041f000),(13342,0xd6000a01010041f00d),(2231,0x1e00da04010041f005),(14656,0x1098928e0000f5b403e0000003c231f000),(2174,0xd800860008014041f001),(16024,0x260324000003014041f007),(3608,0x6d80750000014041f000),(2812,0x3401b74000010041f000),(1237,0x2b60f3940000018061f000),(1857,0x819c004001014041f00d),(8082,0x27002818300181c0713008),(16108,0x11103c000014041f000),(15069,0xb00b00000000200713000),(9545,0x80000028100413008),(11329,0x22c100000001c1013000)]
private def state101 : State := follow initial [19,37,73,127,271,541,571,8191]
private def pick101 (s : State) : Option Offer := wordPick s 32749 [(4917,0xa0994a018140411001),(15586,0x84220000140413011),(7698,0x1408400000818061300b),(24641,0x2e7600c60000014041f000),(5573,0x9001102008014041f005),(32371,0x1e2bc08014041f005),(3178,0x846c02014041f00b),(25409,0x70000100413011),(10311,0x2a58000033280040200a1f005),(10594,0x220049800814041f00d),(15293,0x735b00c000018061f000),(22735,0x3200188030180613001),(26449,0x230000818061300b),(18333,0x37c80010d001018061f005),(1304,0xb2a6040180613001),(10825,0xa05f8000814041f007),(10833,0x5a00c859000820101f007),(14317,0xa80f200001014041f007),(13302,0x80009c8008014041f001),(24205,0x5e84000008024071f001),(12305,0x7c0080100613001),(15771,0x326000014041f013),(30008,0x11001c00814041f007),(3162,0x180ccb000814041f007),(2907,0x180d0010014041f001),(31555,0x1090a200000000020071f000),(27588,0x1003e00832200000020071f000),(25552,0x152000062a516000020101f000),(837,0x1e0af8000010041f000),(12874,0x5000544800014041f000),(16886,0x1459580101c0713005),(11745,0x42001b800008200b13009)]
private def state102 : State := follow initial [19,37]
private def pick102 (s : State) : Option Offer := wordPick s 4093 [(3363,0x5add80010041100d),(3229,0x3718500c0411001),(2803,0xa980d39c04814041f002),(443,0x2514140018140411006),(1823,0x65407018140411001),(405,0x607d81010040d004),(3337,0x408a16c80000004038220d001),(134,0x6c840100413001),(585,0x56580000180611000),(2526,0xcab02010040d004),(653,0x10a821b5607c001824120d002),(1041,0x6950c2246118e00000038220d000)]
private def state103 : State := follow initial [19,43,67,103,127]
private def pick103 (s : State) : Option Offer := wordPick s 32749 [(4196,0x7038800c0413003),(23873,0x28110002018041f003),(21761,0x120280a0003014041f001),(307,0x162432010010041f005),(28152,0xc44a0000010018041f001),(25053,0x4810904008014041f005),(22251,0x398004402814041f005),(1943,0x69dd08010041f001),(29300,0x170f942f4e4d3900000038231f000),(22326,0x1ae132000010041f000),(15530,0x1fdc00100100411001),(20256,0x3402828003010041f007),(5128,0x2e0080003014041f003),(22893,0x1aada1008010041f005),(30644,0x16000c10810041f001),(16183,0x324000010014041f001),(1697,0x9a00902010041f003),(13660,0x28a014050003014041f007),(19962,0xd01e701c08014041f001),(25378,0x34c2b008014041f001),(17251,0xd700001810041f007),(24196,0x1e002ec6a7ebaec0000200b1f000),(23170,0xe0b0000100413000),(10255,0x2e598000100413000),(2698,0x24150000c0140411001),(13372,0x1ecac000100413000)]
private def state104 : State := follow initial [31,43,61,67,79,127,1663,20983,131071,167863,524287]
private def pick104 (s : State) : Option Offer := wordPick s 8191 [(2685,0x32d5556406010041f005),(2102,0x341583800010041f000),(5771,0x93a403808814041f001),(5536,0x11c3084400a01c061f001),(5589,0x107880001bdbc000020121f000),(5685,0x16006c006806014041f001),(6222,0x4001d58000014041f000),(128,0x20062d802808814041f001),(5583,0xb3000268d0270b0db0008028121f003),(1772,0xbf001080000814041f015),(2962,0x2200037408010041f003),(2026,0x8a3005240001818061f00f),(1922,0x1500a2000014043d01f),(7958,0xb7044c04000014041f000),(6729,0x8014850004814041f001),(2830,0x20d81c08014041f003),(7263,0x5001a03004014041f003),(7234,0x7ec0000000814041f015),(4691,0x300000004014041f003),(7445,0x6069a00014041f000),(5093,0x2dc0e39800014041f000),(4880,0x10be79cc000018081f000)]
private def state105 : State := follow initial [31,43,61,67,79,127,1951,8191,68071,131071,249727,524287,1048447,1048573]
private def pick105 (s : State) : Option Offer := wordPick s 4093 [(1749,0x10008835e9b016802081c0a1f003),(699,0x6b600182a01e008018081f009),(1320,0x38380440000018061f000),(783,0xd4d010000000018061f000),(2653,0x1180000480000000018043d000),(1231,0x22501800009014041f001),(74,0x1f10001100a014041f001),(4,0x2ea000a05801014041f00b),(874,0x9a02490000014041f000)]
private def state106 : State := follow initial [31,43,61,67,79,127,1951,8191,68071,131071,249727,524287,1048447,2096893,2588671]
private def pick106 (s : State) : Option Offer := wordPick s 4093 [(3268,0x980016bbf1a8010018081f005),(1124,0x1b800156a80015402101c101f001),(1392,0x12037606804814061f007),(3081,0x130016a0001814041f003),(667,0x1700a60004700001c071f000),(3428,0x4380268022abce8004020101f009),(3682,0x1701c003802814041f003),(2044,0x1580cac042001818081f011),(2958,0x3c0003f404010041f005),(2623,0x4f26000509000001c0a1f000)]
private def state107 : State := follow initial [31,43,61,67,79,127,1951,8191,68071,131071,249727,524287]
private def pick107 (s : State) : Option Offer := wordPick s 16381 [(13983,0x1b52c4a5006014041f001),(8750,0x6071800001014041f00f),(1587,0x3e0001200004014041f005),(10738,0x600182802014041f005),(13169,0x208000ad6804014041f005),(11626,0xf80120010014041f003),(7722,0x3802424010810041f001),(3526,0x6200f803c00001c071f000),(1808,0x1b680e70001814041f003),(1562,0xb8010e00010041f000),(12736,0x18185814a002014041f00f),(3043,0x2807a14a7001814041f00d),(5289,0xc001b9004014041f009),(4159,0xd000b5800014043d01f),(9518,0x60c9e0000000001c083d01f),(12532,0x5f00084002814043d009),(5198,0x1520301d0008014043d00b),(8209,0x7c0036cc00940000200a3d000),(5682,0xd00ee3800a001814043d017),(354,0x112acac000014043d000),(13794,0x80015001814041f011),(6734,0x2a5000150000014041f000),(8789,0x5024040100004014041f007),(13909,0x4e0000a930000401c061f005),(14077,0x401f280c8000014041f000),(1267,0x1f00ef4d000018081f000),(7381,0x14038233004014041f005),(2060,0x20800010d1294064440002824101f003),(4280,0x1c0cc0b54800014061f000),(12301,0x120345f1004014041f005),(15304,0x4000e070c0001814041f00d),(7158,0x10403c50000814041f007),(10872,0x78008808014041f003),(5446,0x182a9249a6002018081f00f),(15263,0x2403a67402010041f007),(13773,0x1360008010041f009),(8861,0x12019a86002814041f003),(6180,0x880015696854000018081f000),(11172,0x137000c86000014041f000),(4141,0x6881f1008014041f005),(13150,0x40000e00c0001814041f00d),(5093,0x10400a00001014041f007),(16235,0x78110008014041f003),(9859,0x2c0015c000010041f000),(9528,0x4d084020014041f001),(2898,0x18d03c59a010018061f001),(6903,0x3038242401810041f00d),(11976,0x340000e97010014041f003),(12863,0x280d001814041f011),(6881,0x1f598000010043d01f),(9743,0x5d5290000014043d01f),(12413,0x1f3acecec000020103d01f),(13130,0x1e00eba002018083d00b),(14195,0x48000000b0044c1c0b0001824073d017),(3751,0xcabfa7d441d00000240b3d000),(133,0x11ecc00010043d01f),(9443,0x32c94800014043d000),(8190,0x26000000014043d01f),(8155,0x6dcc6000014043d000),(13502,0xa92100000014043d000),(13459,0x14001d77e010018061f003),(5231,0x5800a1ed000e00081c061f017),(2121,0x1001c0a0000014041f000),(6960,0x78002ac02014041f005),(2550,0x72450551d167c4380000240b1f000)]
private def state108 : State := follow initial [31,43,61,67,79,127,1951,8191,68071,131071,262111,524221,524287]
private def pick108 (s : State) : Option Offer := wordPick s 4093 [(3620,0xb016902145010814041f003),(199,0x2801f00001f002818061f005),(665,0x173390c020014041f005),(1817,0x2a001c003805014041f003),(412,0x1c00601da008014041f009),(3278,0x2065a6800054d02d0020824121f001),(4033,0x2812080017001814041f011),(1411,0x2e6000150000014041f000),(861,0x181648002814041f001),(3310,0x44ac3810014041f005),(2420,0x310b19504000020071f000),(2504,0x680801402814041f003)]
private def state109 : State := follow initial [31,43,61,67,79,127,1951,8191,68071,131071]
private def pick109 (s : State) : Option Offer := wordPick s 16381 [(12230,0x5915000000014041f013),(5665,0x6536200004014041f007),(3070,0x1003800a821014041f003),(12764,0xb80306b4000000000820101f017),(14237,0x7120d1000000401c061f009),(10686,0x480800004014041f003),(14782,0xece0000000018081f000),(3190,0x240022000004018041f009),(2216,0xa800098004014041f009),(14084,0x4c1100000814041f017),(2601,0x1406c9804014041f009),(12894,0x38236c0000010041f000),(3259,0x1a6600000010041f013),(12606,0x56389c000000018081f013),(14747,0x280bcd33e492040018061f001),(2413,0x2a930108004014041f00b),(12834,0x108909386400401c061f00b),(4161,0x338003c550002814041f003),(10709,0x1e1f0f0c0004400201c071f00b),(2094,0x802400000014043d01f),(13194,0x31c381c00010043d01f),(3057,0x22904c09000014043d000),(1766,0x60007c410014081f003),(5517,0x22cc00801c071f007),(13014,0x1ab200061a9b4003018061f007),(10961,0xa001298000014061f000),(12178,0x1b60000814041f00f),(11060,0x1de46551ec5904b1500002034221f00b),(13070,0x34e33004014041f005),(7184,0x480000042380001818041f00d),(16374,0x1a5816b000014041f000),(15180,0x714fa3b000000014041f000)]
private def state110 : State := follow initial [31,43,61,67,79,127,1951,8191,71551,131071,249727,524287,1048447,1048573,2096893,4194271,33554167]
private def pick110 (s : State) : Option Offer := wordPick s 32749 [(16471,0x4402de78006010041f005),(14654,0x294c0444ea008014061f00b),(5340,0x5020104000014043d01f),(24045,0xe39ad9a000018063d01f),(18507,0x81ee01e38000018063d000),(26761,0xa74c8eb000014043d01f),(26232,0x31c0aa218000014043d000),(18566,0x19f81a5040014061f003),(5495,0x880549349009018061f001),(13592,0x2c19c0000010041f000)]
private def state111 : State := follow initial [31,43,61,67,79,127,1951,8191,71551]
private def pick111 (s : State) : Option Offer := wordPick s 16381 [(11913,0x100000028100413005),(4221,0x507c0e0000014041f013),(14172,0x16ac001bac18000020071f000),(7851,0x120a0380040014041f001),(3183,0xc800e00280003014041f007),(1145,0x11200112040014041f003),(16127,0xaa80030006000014041f000),(16212,0x3d078022c0014000020071f000),(9549,0x1c028280005014041f001),(3953,0x141a03000014041f013),(15153,0x40220b820014041f001),(4541,0x291405c04ad010018061f001),(1409,0x203638000010041f013),(2807,0x3034039c00004014041f00b),(850,0x68d80101001108a080002024071f00b),(5499,0x260046000050a5400801c061f005),(2841,0x12004209000814041f015),(14766,0x35013c04001c101f003),(7440,0x568019802a9530800000020071f000),(2168,0x193ac00014041f013),(9388,0x4020db020014041f001),(1728,0x2614058091d010018061f001),(5184,0x580127802814041f001),(496,0x6801738140000014041f000),(11579,0x160a0028100413005),(9875,0xd00100100613001),(10177,0x500009a000014041f000),(13704,0x900020100413005),(14885,0x1600000028100413005)]
private def state112 : State := follow initial [31,43,61,67,79,127,1951,8191,80263,131071,249727,262111]
private def pick112 (s : State) : Option Offer := wordPick s 16381 [(5497,0x260280c75004814041f003),(12393,0x1600e0001810041f011),(15470,0x1f002608014061f001),(11931,0xf00005ce700308001824121f003),(3321,0xa80a60190b020014041f005),(2752,0x30281e8001810041f011),(16221,0x1100000a810018061f001),(4713,0x1ac53800014043d000),(1823,0x21a99c2b374c8020020101f003),(4243,0x13650c0000814041f017),(9518,0x2680003800000001c061f000),(11037,0x5985000000000018041f000),(13695,0x240006cf3000018061f000),(4621,0xa0002390004014041f009),(9715,0xa06800425e5c000820071f015),(9805,0x36400001810041f005),(12888,0x2032014000010041f000),(2376,0x1c2dc00000010041f000),(3780,0x7a0205800000018081f000),(15678,0x48004dc2c001018061f015),(15652,0x1f015402800014041f000),(3498,0x18002207020014041f001),(15965,0x180044004014041f005),(4359,0x23d800892400b4002820071f003),(8874,0x23a50a185860a00001c061f000)]
private def state113 : State := follow initial [31,43,61,67,79,127,1951,8191,88321]
private def pick113 (s : State) : Option Offer := wordPick s 4093 [(166,0x16000018100413005),(1210,0x53f800010018061f001),(4021,0x217300000014041f000),(3506,0x690f01010041f007),(1680,0x2a0301400004014041f007),(1154,0x1bedb542971fb9aa421900000000034221f000),(369,0x2800006000000081c061f007),(689,0x60000b1800014041f000),(2371,0xc000018140613005),(2907,0x280010140613005),(387,0x3203000018140613005),(3284,0x2a00000018140813005),(364,0x80000018100413005)]
private def state114 : State := follow initial [31,43,61,67,79,127,1951,8191]
private def pick114 (s : State) : Option Offer := wordPick s 65521 [(56630,0x246d49518800118800000000000302013011),(12282,0x216f2b008010041f00b),(52882,0xc5414099014014041f003),(12608,0x62c02bc010018061f001),(30242,0x840001d801818061f011),(51793,0x13807807810818081f003),(57493,0x21715804014041f00b),(28185,0x2a6ba406810041f005),(63737,0x100000080100413005),(53445,0x504e004014041f005),(13341,0x1ac600014041f013),(15075,0xcc06806401018061f007),(35300,0x2cac08018081f001),(4301,0x9004a200101c081f005),(29832,0x16a00040100413005),(19212,0x12e00100100613001),(21755,0x280029000000014041f000),(17353,0x1800000000100413000),(36399,0x14c163434340060200713001),(7235,0xa0e200000038140613003),(27870,0x140018165070e1400001c061f000),(7002,0x10a005e969ca00d98001824121f00d),(26732,0x32c000010014041f001),(43940,0x11005020000000018041f000),(49552,0x64801d89b10e930e8000020071f000),(51621,0x980c050000000014041f000),(24902,0x70000d1c00014041f000),(19222,0x12ccc040100413005),(60347,0xd8000000038140613003),(22853,0x800020100413005),(36292,0x6005014040140413007),(4132,0xa201ea17a00801c1013005),(18806,0xd02f00040014041f001),(47412,0x8120002a000e00081c061f00f),(1210,0x98000052c0008018041f005),(20000,0x10001340008014041f005),(1594,0x2c88899e3928003020071f007),(21371,0xb000701d60002814041f007),(54179,0xb0038143c9bc000018061f000),(4129,0xe004807506cc000018081f000),(31001,0x10c0c040100413005),(50775,0x1400e0e000100413000),(4245,0x38706b00200100413005),(21592,0xa06e00c00020180613007),(35141,0xd0100300000140613000),(26856,0x4b82ba80a0100413005),(4751,0x11900a0a0000200713000),(4381,0xb801042e6b00a0140613005),(33065,0xf3a5c50000000200713000),(53908,0xeb16460590000000241213000),(49094,0x480382ba80a0100413005)]
private def state115 : State := follow initial [31,43,61,67,79,127,1951]
private def pick115 (s : State) : Option Offer := wordPick s 8191 [(8011,0x9200901804014041f00b),(6155,0xba8000014041f000),(1354,0x31e50a10001ea07f00000034221f000),(2056,0x122b2668c000018061f000),(5759,0x60a801c04014041f00b),(3919,0x865031400001c061f000),(747,0xc00e760002814041f007),(7728,0x6b400280c0411007),(60,0x1a18000000100413011),(4928,0xff000c94801014041f00b),(6932,0x2c0165408010041f005),(3073,0x180001535008014041f005),(7890,0x10001c07001014041f00b),(900,0xa0614d3460040180613007),(1451,0x2640080100413003),(7571,0x618003c627000014041f000),(4482,0xdbb000100611000),(2000,0x14d8b0020100411009),(6375,0xa05c854505140000201211000)]
private def state116 : State := follow initial [31,43,61,67,79,127,2053,8191,34303,131071,262111]
private def pick116 (s : State) : Option Offer := wordPick s 16381 [(637,0x28001c1c01010041300d),(1126,0x380200001010041f005),(8560,0x30000005d96008018061f005),(6037,0x17038a5040014041f001),(12230,0x3381c20000810041f005),(12262,0x2e0d820014041f003),(10704,0x507929008014041f003),(16082,0x749694002014041f005),(9569,0x7f838000079c84ec0c00018240b1f00b),(13200,0xb816001c00001814041f007),(9660,0xb0160380c0002814041f007),(11991,0x40007c0132000001c061f000),(4852,0xe9e0004d2052000018081f000),(5800,0xe00026098100140613001),(1201,0x3b00001d118052d28000020101f000),(315,0x170001080000140613000)]
private def state117 : State := follow initial [31,43,61,67,79,127,2053,8191]
private def pick117 (s : State) : Option Offer := wordPick s 4093 [(3589,0x23bb44ad72f00601c1011003),(3797,0xa000a01809014041f003),(1254,0xdb540080100413005),(1050,0x7e40000002014041f007),(3791,0x3004a808014041f005),(3147,0xa80a058004814041f003),(351,0x201d00014041f013),(792,0xb55e0eac000a000020071f000),(571,0x5141200000014041f000),(433,0x241c1c030100413005),(127,0x18000018140613005),(3359,0x3000022088030140613005),(3732,0x5e2088030140613005),(1462,0x90000018100413005),(2922,0xe01b8a040100413007),(1033,0x120c0c030100413005),(120,0x18b8140080100413005),(3214,0x400d030100140413003),(678,0x900e007500401c0713003),(1384,0xe00a000000814061300d),(2334,0x16002e90a00001c061f000),(3285,0x981805020014041f001),(4016,0x2e09808014041f003),(502,0x24002018041f005),(2982,0x2400002400810041f011),(2965,0x11000082820014041f001),(3293,0x3801a00000814061300d),(1132,0x1c0380190000014041f000),(2198,0x29c1c01010041300d),(1495,0x180300160000014041f000),(3971,0x3eec00010041f013),(2390,0x2c0015800051bdbd8000020101f000),(3651,0x494008b40d000014041f000),(42,0x2d080000140613000),(3138,0x281c1c01010041300d),(3423,0x60541080000140613000),(1472,0xd60b020100413005),(747,0x1480b602800001c0713000),(2708,0xda0b8a040100413007),(3291,0xe0bca040100413003),(1550,0x12e0e01010041300d),(916,0x14ee000100413000),(3835,0xba67000100413011),(48,0x3db844000140813000)]
private def state118 : State := follow initial [31,43,61,67,79,127,2143,8191,15493,131071,524287]
private def pick118 (s : State) : Option Offer := wordPick s 262139 [(10283,0x3169264269a00a018081f001),(70405,0x867000035c00004020071f007),(159991,0x6c81290001014041f00f),(4118,0x192e8ac0004018081f005),(170301,0x28027600000000001c061f000),(189848,0x16e000129002014041f00f),(81748,0x162629d32012014041f001),(139723,0x28d40009c40010810810800009030201f001),(130056,0x40f600ff000001c071f000),(174459,0x14630213008014041f005),(65773,0x2de514b6800a018061f001),(2843,0x4800080009010814041f005),(214843,0x400042500390002818041f009),(73264,0x480115980b001814041f00d),(103389,0x24a030212010014041f005),(119104,0x701ba2800ab6002818061f009),(140781,0x40206498cb001814041f00d),(162898,0xff00000814041f00f),(9032,0x4282f7808010041f005),(162365,0x68c0304994e2000018061f000),(174811,0x5c0902529002014041f00f),(195126,0x1c21e5f801810041f00d),(94209,0x1e782420010041f005),(176098,0x210100002018061f009),(106664,0x2773c00eed4002020121f013),(98738,0xda80a0004814061f00d),(112915,0x6d4a0002814061f00d),(70423,0x26c02c02010041f013),(222383,0x2d54002810041f00d),(174061,0xe0794e58800814041f017),(138732,0xd034007001814041f00d),(26616,0x8000285c87d8008818081f003),(229068,0x48005b0580a010041f003),(39334,0x116000085802814041f009),(231923,0x7a02ab800818061f00f),(242704,0x113200010041f000),(231871,0x9218009348000001c061f000),(11478,0x38c02300000e0e0003820101f001),(2586,0xcfb8017978010020101f001),(23632,0x3039e42c01810041f00d),(62148,0x320000086810014041f003),(201915,0x2556a56c00010041f000)]
private def state119 : State := follow initial [31,43,61,67,79,127,2143,8191,16381]
private def pick119 (s : State) : Option Offer := wordPick s 32749 [(31173,0x6e07c0200c041300d),(23180,0x28000cc003014041f007),(27784,0x1f5d983802010041f011),(8072,0xe0e800810041f011),(27683,0x12004404800001c061f000),(9772,0x21285729fca4008b8000024121f000),(25854,0x2e0000ec0002814041f007),(12796,0xcc451aeba000018081f013),(4936,0xf19845d96170000024121f000),(22612,0x504cc99800014041f013),(6895,0x1050424c00000122880a40004828121f005),(12059,0x1c07c763e010018061f001),(25417,0x184a051000081c061f00f),(5664,0x25600000eae297588001024121f00b),(13470,0x34040008700a008814041f005),(25810,0x180034009010014041f001),(26526,0xcc6dcb005000818061f00f),(5959,0x1e38001ddc0000018061f000),(25650,0x7035190000014041f000),(24798,0x2d00060280400000281c061f005),(13172,0x68743e2472f0000020071f000),(24817,0x68039e8699ba098000020071f000),(12806,0x225048c8282400a814041f003),(16393,0xd4300082800014041f000),(2978,0x54c0024a0004814041f005),(17852,0xd200b3800014041f000),(3416,0x31afd000fd31a00000282013000)]
private def state120 : State := follow initial [31,43,61,67,79,127,2143,8191]
private def pick120 (s : State) : Option Offer := wordPick s 32749 [(7315,0x1ceb7c4f2ef575345b54000202c2011009),(7920,0xcb682200008014041f007),(25508,0x1bd95e7c12010041f001),(24791,0xc608000010041f000),(1307,0x38a098005014041f001),(23636,0x6eccf34800002020101f007),(23239,0x1b800fbd35a000000200b1f000),(27545,0x36382c0000010041f000),(20155,0x260581000004814041f005),(15285,0x341f983800010041f000),(14450,0x53a4038000014041f000),(25447,0x217e582400010041f000),(28831,0x7c800000000140413011),(5628,0xa812020140613005),(29112,0x3800f05002014041f007),(11455,0xb7001204800814041f00f),(12964,0x1610f3808010041f005),(28067,0x418b02c01814041f003),(22024,0x267000000000018041f000),(26323,0x11ca20000912e000020101f000),(22561,0xc01600014041f013),(27092,0x14440000000009e95c20008030201f001),(18213,0xe00200c0413005),(24510,0x1448b880328008018081f005),(15035,0x174980000001814041f009),(1537,0x26010c00000401c061f005),(20,0x1801610010041f003),(16698,0xc01c601800014041f000),(11163,0x9c02dcc8645d88000020071f000),(3778,0x3a0480000001814041f005),(8563,0x1800002b69a000018081f000),(26526,0x480104a400014041f000),(5913,0x26002d6000140813000),(891,0x3520928c0100180613003),(1250,0x298018080100413005),(22206,0xa0010100413005),(17754,0x3d5fc200100613001),(13924,0x60006aae800010041f000),(30490,0x19018a528038140611001),(22453,0x260000000140413011),(1840,0x120b00000430000001c061f000),(13776,0x21818040100413005),(1894,0x28002020000100413000),(27997,0x3100000180613011),(3839,0xc80010140613005),(4989,0x5c0000000140413000),(22518,0x2807000000140413011)]
private def state121 : State := follow initial [31,43,61,67,79,127,2143]
private def pick121 (s : State) : Option Offer := wordPick s 4093 [(1589,0x1c10380040140411007),(1619,0x1aa30003eb800681c1013001),(555,0x5c0088000814061f013),(2122,0x8ee800b5cd34006020121f001),(2957,0xc808c04010043d007),(2228,0x24b000c00814041f011),(146,0x34400010041f000),(2089,0x1c1414c00010041f000),(2364,0xd51c058800014041f013),(3289,0x400a00001814041f001),(3692,0x77a000a060005f90000030201f000),(3330,0x8b105a800014041f013),(2467,0x880ae02ce8004814041f005),(2701,0x27c000070005cd00100200a1f001),(3393,0x28099010014041f001),(2646,0x14019ce4000014041f000),(859,0x604ecab7810810041f003),(826,0x32f280a70000014041f000),(1354,0x181629c030140411003)]
private def state122 : State := follow initial [31,43,61,67,79,127,3301,5503,8191,26407]
private def pick122 (s : State) : Option Offer := wordPick s 16381 [(8104,0x61002803300001c0a13011),(10165,0x4ae5a20015bc9a5234000a030201f001),(6582,0x1868405018041f001),(4588,0xb7ed7a00814061f013),(13033,0x6a8280010041f000),(14732,0x50900020100413005),(11216,0x381a02c00014041f013),(4430,0x4c0606404014041f003),(755,0x800200b020014041f001),(5214,0x8e90cc0388020020101f001),(10746,0x260280000008814041f001),(12891,0x212cc000e00081c061f00f),(3711,0xc0065000001014041f009),(6506,0x9ce80003bd1c00000020071f000),(15642,0x2934f039002818061f001),(12656,0xf601ba00010041f000),(15816,0xd001028000014041f000),(14803,0x260580007810014041f001),(12997,0x2900d039010018081f001),(2906,0x2600c000000818041f00f),(14915,0x6000200900000018041f000),(11647,0x1040052180320000020071f000),(8027,0xe006080100613001),(6201,0x2c140000810041300d),(11110,0x503da2000c0613001),(1425,0xe800900180000014041f000),(8342,0x880a001ca5000014041f000),(12427,0x506c0c00000140613000)]
private def state123 : State := follow initial [31,43,61,67,79,127,3301,8191,10111,16381,26407,31231,131071,524287,4194271]
private def pick123 (s : State) : Option Offer := wordPick s 4093 [(4020,0xc0000581a0004014041f00b),(2154,0xb800039e86005014041f005),(52,0xd83006030c001814081f011),(1357,0x13000124810018061f001),(3191,0xac000a00a020018061f001),(1435,0x10008c6c00001c061f000),(1114,0x665d809010041f007),(2017,0x31c0004e60004814041f007),(1101,0x2f0000001810041f001),(2779,0x29a400764b4000018063d000),(1134,0x42000280480000018041f000)]
private def state124 : State := follow initial [31,43,61,67,79,127,3301,8191,10111,16381,26407]
private def pick124 (s : State) : Option Offer := wordPick s 32749 [(26323,0xe92056e32000008818081f003),(8735,0x40019b010014041f005),(20988,0xa870013403d834000820071f00b),(9123,0x18902cc007474001020071f00b),(15374,0xd483000000814041f00b),(27562,0xe48000001014041f009),(29660,0x14c000940000818041f00b),(19056,0x24c00b802460498010020101f005),(10811,0xf0800301aad8ca40010030201f001),(1362,0x2c023002c00101c061f00b),(6072,0x480d9001014041f00b),(8004,0x28005228100180613003),(11164,0x3d8035808810041f001),(2459,0x15494123808814041f001),(31979,0x73f010014041f001),(19463,0xe0199000810041f011),(20259,0x280094010014041f001),(23187,0x177000810041f011),(22276,0x68bc10014041f001),(30838,0x4404a000f800018081f000),(14106,0x26400b800024608002020101f009),(5242,0x9000440d6f010018061f005),(27491,0xf00680530a00081c061f00b),(17868,0x2828048007004814041f001),(2970,0x28c004e20004014041f009),(27997,0x38c06180300c041f001),(23116,0x7a41d0000814041f00b),(20715,0xc3c000001014041f00b),(19523,0x59c00000814041f00b),(23670,0xd802898004d44800000020071f000),(7936,0x346000062804014041f005),(11295,0x4a5088440084740000200a1f000),(2954,0xd200b000eb000014041f000)]
private def state125 : State := follow initial [31,43,61,67,79,127,3301]
private def pick125 (s : State) : Option Offer := wordPick s 32749 [(15327,0xc0660040100411007),(18597,0x4c05280000140413011),(19317,0x202200080100413005),(6293,0x2a0002d438000140613000),(19277,0x5c4052a4000140413011),(4819,0x3dcd9e40018c9b4764c00080302213005),(16728,0x110000104220080180613003),(22367,0xd6002950000814061300d),(31480,0xc800000018140813001),(1457,0x1480293c60000001c0713000),(31510,0x2a1900202800000001c061f000),(14386,0x20080140413003),(26816,0x5814088002014041f009),(16229,0x3441000001014041f00b),(8296,0x6336012800000020071f000),(9439,0xa0b1c009810014041f003),(12269,0x24000008004818041f005),(10167,0x1401010010041f003),(28395,0x110c648808800801c061f005),(1685,0x100801e05004014041f009),(15713,0x68adb300068dc00163200000020034221f001),(2171,0x106c00000001014041f00b),(2714,0x3c0001820010041f001),(4151,0x23000000034d8020020071f001),(10855,0x70000008014041f003),(7398,0x13c00994000001e00000280b1f000),(8994,0x2b00000460000401c061f005),(3505,0x9d57ec4000f29fadb318271b00000038231f000),(3037,0x900fe000100411000),(7240,0x452800014041100d),(27150,0xa005c0008140411009),(23790,0x7600700001d4001820071f005),(2357,0x9e0e008010041f001),(3063,0xc400260004018081f005),(21463,0x1000018800000000200713000),(10292,0x54088048000180613011),(19148,0x27009300140000200a1f013),(5271,0x1fe000000fe010020101f001),(18673,0x41480006d6000395c00020342213005),(27904,0x2600000128040180613003),(29965,0x3e40000000814061300d),(27178,0x540000140413000),(12480,0x240028000140413000),(23586,0xc8150000000180613000),(16540,0x540a598100140411001),(19546,0x11800040140411003),(28802,0x1d9200010180611009),(27043,0x80000000000140413011),(17991,0x282c010140411003),(31343,0x7080080100411001),(9259,0x1d80aa03180001c0713011),(26823,0x100003c00014041f013),(5617,0x1deea00001a00000820071f007),(5125,0xcb80000a01001c061f001),(6696,0x400001c008140413005),(2428,0x2d001c0028000201c0713003),(18485,0xe82260020014041f001),(16016,0x34b56002014041f005),(19252,0x16600000a000014041f000),(10848,0x2405000000000180613000),(19654,0xb0c0000100413011),(345,0x1e0880000140413000),(26982,0x3401570e00010180611009),(10323,0x4c07000010140411009),(27681,0x70000c00040140611001),(1293,0xd0005600000180613011),(31477,0x2c0004c00010180613005),(12377,0x3400000000040140613003),(3685,0x28180000100100613001),(11615,0xa816700000000014041f000),(9263,0x1460a9e94000018200711003),(18270,0x4c180000840000200711000),(3029,0x11420a000140411000)]
private def state126 : State := follow initial [31,43,61,67,79,127,5503]
private def pick126 (s : State) : Option Offer := wordPick s 32749 [(8636,0x176528000014041100d),(27337,0x50002768080180811001),(24218,0x5400000e38000180613011),(19557,0x1a8000129000014041f013),(28558,0x240001c06010041f001),(4672,0x34001dc80a1cc01081c071f003),(28456,0x20001c20010041f003),(24079,0x88ae30d00340003018061f001),(23927,0x3700e00000b010018061f003),(6246,0x2c002410010041f003),(12217,0x1c033010010041f003),(15294,0x2c001801810041f009),(5419,0x58c000001814041f001),(16731,0x17e1400a1f9c400004020101f005),(3834,0x12f6692040046118420000028121f000),(7105,0x91800001ad000014041f000),(7099,0xd0507010100411007),(31121,0x1200020100413005),(8896,0x382884000014041f013),(10656,0x7038108000014041f013),(3799,0x400880000001818041f001),(7434,0x283e001810014041f001),(28887,0x1580da6d800018063d01f),(19366,0x901280000001818041f001),(26086,0x62008c0007020018041f001),(26809,0xd1014007820014041f001),(13717,0x14001a96800014043d01f),(10070,0x8140a0018c002014041f007),(9427,0x144f2e017806edc00001c0a1f000),(2762,0xc01004a4000140613000),(32385,0x3203010900040140411007),(20233,0x440020a930a00501c0611001)]
private def state127 : State := follow initial [31,43,61,67,79,127]
private def pick127 (s : State) : Option Offer := wordPick s 32749 [(8793,0x2ffa80a00c0411003),(15327,0x301b104014041f005),(1465,0xa152e0028100613005),(7054,0x266f60000014041f013),(11434,0x196055010014041f001),(7531,0x2ec000000814041f00f),(30844,0x2c8006dfb74408a6000002c131f000),(5318,0xc810042800014041f000),(12757,0x28040413005),(22577,0x2cb62802814041f007),(29039,0x2941783806010041f005),(2330,0x1c0282c50002814041f009),(5026,0x2800000000c041f000),(22871,0xc500000001014041f00f),(8838,0x1b681a00002814041f00b),(30508,0x5c92048001814041f00b),(6723,0x40413000),(28436,0xc0b0000100413011),(4015,0x900040140413003),(9693,0x34002c0000100413000),(18461,0x2e52800010140411009),(24384,0x7640e00014041100d),(7304,0x68a002810060d003),(30456,0xda0000304d0040201011001),(11237,0x120b00000014041100d),(17577,0xa30a0394020140411007),(24973,0x6c06514040140411001),(11801,0x225d94a000000140411000)]
private def state128 : State := follow initial [31,43,61,67,79,157]
private def pick128 (s : State) : Option Offer := wordPick s 65521 [(31732,0x6e08002010040d005),(11101,0x24960000a80001c0a13011),(5785,0x61e673a800014041f013),(33205,0xc0d000a5003014041f009),(65366,0x498603010014041f003),(12512,0x3a6426401810041f00d),(8851,0x2000abc00014041f000),(1407,0x2c0000085805014041f001),(49248,0x400ced810014041f003),(25387,0x2601c023000818081f017),(15244,0xb80e003808014041f003),(10535,0x1a03e008014041f001),(49944,0x1525dfffe002020121f007),(4417,0x11d28c1256002820071f003),(53039,0x1f03b00030f000018081f000),(49971,0x444002802802018041f005),(3277,0x32e001410014041f001),(33815,0x3d40002004014041f005),(43405,0x282a05ac04014041f003),(63994,0x1ae00e01810041f00b),(40782,0x186007214746a000020071f000),(45287,0x225034a54000014041f000),(63304,0x2340000818060d005),(64540,0x4838500814060d005),(37608,0x9009000100413000),(28337,0x99000100811000),(25911,0x109405001018060d005),(35670,0x100c03c01014060d005),(43324,0xe00000810060d007),(31907,0xc5800000080140613005),(8009,0x6023000006000018041f013),(19680,0x8048125000014041f000),(17887,0x4320a0008da005018061f001),(52146,0x529810000014041f000),(54680,0x353000010041f000),(27294,0xa000001545000014041f000),(5704,0x420a400290008024101f007),(39005,0x1daa800010041f000),(2369,0xa8000b820014041f001),(64902,0x27180180000818041f00b),(64780,0x15b03004010041f005),(35777,0x27970000000006400801c061f007),(39987,0x16c000017040014041f001),(41895,0x120a028b000014041f000),(57313,0x11280300300000818041f00b),(20496,0x980000140413011),(30085,0x282c500018040014041f001),(53877,0x155f000ac005014041f001),(42390,0x3c1b003c02010041f00b),(6297,0x146001e60a00a08000024121f000),(34537,0x8940000106000014041f000),(50266,0x5680010040d000),(57308,0xf8d32800018080d000)]
private def state129 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,110281]
private def pick129 (s : State) : Option Offer := wordPick s 4093 [(674,0xf128401acf00801c0a1f007),(283,0x16680006804814041f006),(745,0x14580000005814041f002),(3257,0x1a0770800000018061f000),(849,0x7028529c02814041f00a),(1444,0xf812502004014041f005),(261,0x180f200820082004020101f005),(921,0x82d4002805014041f001),(3244,0x4e62000002814041f001),(773,0x22103c0008018061f001),(3428,0x3a0700004014041f001)]
private def state130 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,441127]
private def pick130 (s : State) : Option Offer := wordPick s 4093 [(2106,0x702b586f810010041f005),(2775,0x56b00017a3ed10816997a3f500020030201f005),(2981,0x65b6e6808810041f00a),(523,0x2801c1c00010041f000),(821,0x13700007004814041f006),(715,0x2d90800009ed8005820101f002),(3806,0x2c20202000010041f000),(2463,0xc00094a808814041f004),(3573,0x640c802804814041f002),(4048,0x3a0880000004814041f006),(3128,0x3c0c06a800014043d01f),(2486,0x1400aa402014043d00b),(2581,0x5f54c05c0001818083d014),(3257,0x3b80648c02300001c0a1f000)]
private def state131 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1048573,2096893,4194271,532610821]
private def pick131 (s : State) : Option Offer := wordPick s 4093 [(3306,0x20133bcaa000014043d01f),(2224,0xeb414010010043d001),(3970,0xba52ca0008018063d001),(1699,0x993b39c7d050e00100240b3d001),(2359,0x55032a0001814043d014),(1167,0x444113002014043d013),(713,0xaf0480050000018083d000),(2438,0x3c4006003014043d001),(1550,0x13300267002014043d013),(1730,0xf20210d005014043d001),(2824,0x30e0420000018043d01f),(2155,0x1c8000980000018043d000),(211,0x13a863a4369b1b0002820103d014),(1374,0x45e2d7a5264006018063d00d),(1692,0x40097aa2005814043d00e),(993,0x30000001404a004018043d005),(3647,0x2ca02d4d2000814043d020),(2809,0x164e437237c690000281c0a3d014),(3514,0xd6c6d62000018063d000)]
private def state132 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1048573,2096893]
private def pick132 (s : State) : Option Offer := wordPick s 16381 [(3368,0x580ce5bc012810041f002),(1949,0x3d982797374f6d33950020020121f00b),(8650,0x5230c004818043d008),(13726,0x3287b42800010043d01f),(4888,0x400134000014043d01f),(13929,0x2cbb5800014043d01f),(4911,0x107a1d67000014043d01f),(4680,0x3643b1336a2f0000020073d000),(8067,0x49c153b0e000014043d000),(11031,0x1746785f15206bb92a0008028131f00b),(7027,0x32f352800010043d01f),(7487,0x20f4438e000014043d000),(10598,0x157a28927330400801c071f00b),(15676,0x36b3ae800010043d01f),(15469,0x1e4749a2000014043d000),(2964,0x240000070000014043d01f),(2347,0x15280a80000014043d01f),(2827,0x3a731d66000014043d000),(13872,0x5cc501925000014043d000),(11954,0x8980eb9804014061f00b),(11602,0x2d05abd000010043d01f),(12116,0x2e62ce000010043d01f),(8424,0x1e113ae0000014043d000),(4692,0x6d5e69d000010043d000),(8666,0x35e4d3000014061f000),(7186,0x5bb5580b000010043d01f),(2395,0xddccf4bc000010043d000),(1193,0x1520150b005814041f002),(10894,0x259d800010041f000),(7701,0x4000b00253004814041f005),(3903,0xeb7a4d1000014041f000)]
private def state133 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1048573]
private def pick133 (s : State) : Option Offer := wordPick s 16381 [(2910,0x1e2544d0020014041f005),(305,0x5b00c804000b800501c101f00f),(12576,0x602100000014043d01f),(1555,0xe2ca45000014043d000),(10515,0x301526000014043d01f),(9420,0xaa04a46001814043d014),(9307,0xe00328d000014043d000),(10358,0x6e20000003014061f005),(7014,0x5d81290005014061f005),(765,0x5c9c0d6803014061f005),(14710,0x207c620000415c00030b32a26072aa00005034221f009),(12711,0x2407001400000c400401c061f009),(4558,0x2700001cc480e0000801c071f00b),(13032,0x20ed8100002001c063d005),(6489,0x15000f30000014043d01f),(1227,0xe00017f0010014043d005),(12786,0x1102a00037a000018063d000),(5212,0x400036006001014043d013),(4868,0x38002ac19001014043d011),(479,0x47800ba800000e4004080001828123d009),(7590,0xc016402801014043d013),(4989,0x2d400de9c00000020073d01f),(2051,0x2fe0010014043d005),(3156,0x40002bc00000014043d01f),(5377,0x5d800300a0000014041f000),(7661,0x15e0b800f020814041f002),(4048,0x32601400014041f000),(15349,0xbc030548f008018061f005),(3537,0x2036c08010041f003),(8704,0x1568804014061f00b),(2095,0x1b6c00010043d01f),(4365,0xc048d2004814041f007),(9320,0x700a67bad009010041f007)]
private def state134 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1310719,2096893,4194271,10485751,16777183,33554167,140509183]
private def pick134 (s : State) : Option Offer := wordPick s 16381 [(1338,0xe77a000010043d01f),(4229,0xb0000039bbdc002018063d013),(5401,0x3001c4a4a040014043d005),(12292,0x331c5a38c020014043d00b),(3576,0x260045008a00006014043d003),(3436,0x300090240020014043d005),(12210,0x3f40032d80000014043d000),(1543,0x18122ca4009014043d001),(3480,0x1752a0000014043d01f),(9737,0x1c80d2a626800301c063d00d),(9825,0x2c07cfba55c009018063d005),(14940,0x14e40015015000018083d000),(10243,0x480000452004014043d00d),(4755,0x2400006b0c1300d76b0000020073d000),(8368,0x241c068001dc8004018063d00d),(13101,0x2a0040e0040e005014043d005),(9954,0x19001090012009014043d003),(1365,0x1cd08e4004014043d013),(15860,0x16529e000014043d01f),(12152,0xc001ccf860004014043d013),(13343,0x48001231518003018043d00d),(13093,0x2694b4000014043d000)]
private def state135 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1397761,1685503]
private def pick135 (s : State) : Option Offer := wordPick s 16381 [(12533,0x3d072c43804010041f005),(8558,0x2bae0063821010041f003),(7981,0xa00520520d0d0003824073d001),(9460,0x180930231000014043d000),(765,0x157012dd800014061f000),(7081,0x3557410810041f003),(2286,0x2998155800010041f000),(5633,0x3a000127020814041f002),(14200,0xe403001ce002818061f006),(15534,0x6a80006001814041f006),(1645,0x9c00001c0000018043d01f),(13951,0x60783284800010041f000),(10406,0x1300000610020818041f002)]
private def state136 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447,1397761,2096893]
private def pick136 (s : State) : Option Offer := wordPick s 16381 [(15716,0x4583333005010041f007),(9082,0x7806c84d806810041f004),(14594,0x7200118000452f8004820101f00e),(2960,0x201dc008010041f007),(9496,0x320004700401c061f005),(11919,0x110180000810041f015),(4174,0x13d19c03d0000001c071f000),(7660,0x38096000003c3000181c061f012),(3908,0x501c00a004014041f005),(11142,0x6400071c00014041f000),(2655,0xb00f54a144ac003018061f009),(4311,0x3001043000c00201c061f005),(15943,0xd0480d6802014041f005),(12160,0x27035492001818061f00c)]
private def state137 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048447]
private def pick137 (s : State) : Option Offer := wordPick s 4093 [(849,0x801006418080014041f001),(952,0x3640c6010014041f001),(3694,0x44ac6002014041f005),(2978,0x3000906800014043d01f),(1837,0xd01e603800814043d013),(2564,0x20007c002802814041f005),(3777,0x260380ae001c010014041f005),(3619,0x9801a40000001814041f009),(2623,0x48800003c800003a0008024101f005),(2536,0x2600009401001c061f005),(1693,0xbaa002014043d00d),(476,0x180022a800010043d01f),(3507,0x280003652000014043d000),(3142,0x48ca5020040014041f003),(2698,0x12bdceba20f9460c24ce55000000003c231f000),(1675,0x26d334431b4001b0272e40004828121f007),(2726,0x78003900070080008818061f005),(9,0x1e000000010010014041f005),(2416,0x4d40801c0a001814041f00b),(3189,0x10000003008014041f005),(143,0xa008765c6005010041f00b),(204,0x440801c08000014041f000),(1531,0x89b90200020e897f00c2288002a3800000034221f000),(3320,0xd960180040014041f001),(2547,0x12099685040014041f001),(470,0x42873c3b805010041f007),(1410,0x7807437808010041f005),(2997,0x1580ea29c8004818061f00c),(3548,0x6033bb005010041f007),(1480,0x36400294a003814041f006),(1570,0x52f0b0a2c01001c061f001),(1013,0x48a00a0002ca000018041f000),(3087,0x5a085a8a010010041f005),(237,0x80073dbdf9e9f40038180a1f008),(690,0x28009ad51000014041f000),(2716,0x329002200000014041f000),(3631,0x2900037d000000018061f000),(4081,0xb65800b020014041f001),(1048,0x10091413008014041f005),(518,0x38068383804810041f007),(3621,0x5b01602aca003814041f006)]
private def state138 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048573,1397761,1685503,2795521]
private def pick138 (s : State) : Option Offer := wordPick s 4093 [(3759,0x2c0e0001c6040814041f006),(783,0x2b08a0051f274800c01c071f001),(3111,0x9800701c08014043d003),(3785,0x4dcf05c00014081f000),(2459,0x3582154008810041f003),(3708,0xaf2cc10010041f001),(2468,0x29f500001814081f005),(1072,0x177b6ff80001c0b1f000),(3503,0xf6d01080c041f003),(1915,0x1810caa00010041f000)]
private def state139 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287,1048573]
private def pick139 (s : State) : Option Offer := wordPick s 16381 [(13307,0x1040100641e010814041f006),(24,0x68d50020014061f005),(2459,0x25000e70007ac419801e60004024121f00b),(117,0x98008001ce020014041f003),(10634,0x488007900000003a0001824101f009),(13162,0x180a5020040014041f003),(2605,0x32060180040014041f001),(518,0x3a700129004814041f00a),(11970,0xae20160000018061f000),(13840,0x6980087001814041f00c),(11189,0x2d9160000018061f000),(12110,0x13401400014041f000),(14837,0x4aae6810010041f005),(2051,0xab31a12000014041f000),(11467,0x42833c44005010041f007),(1536,0x3ca9598b1003014041f009),(7285,0x120001ea02e000018061f000),(12074,0x273d63e3001818081f00c),(8554,0xc8000294a003814041f006)]
private def state140 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071,524287]
private def pick140 (s : State) : Option Offer := wordPick s 16381 [(15238,0xa322c0425a012014041f001),(5300,0x1407801f000e009014041f001),(6241,0x38b50280a040014041f001),(1263,0x1f8a000a5004014041f005),(15045,0x980066800d3a010018061f003),(11664,0x16058000000000018043d01f),(13088,0x24004c090004014043d00b),(10963,0x98c0000000018043d01f),(10590,0x19c2400004010041f005),(1906,0xac140090a8800401c061f009),(1180,0x3800a01c1b008014041f005),(2638,0x58035b6000810041f015),(10969,0x4818080129008014041f003),(10460,0x2400314482a0280000020071f000),(415,0x73f4268b804e13de80080200b1f005),(10167,0x2838a000a5002814041f007),(12603,0x15fb28800013978002820071f007),(14488,0x77d00031f23297c00017c23280004030201f00b),(1239,0x571094000000000481c061f006),(429,0x16e00008014041f001),(9118,0x300020052802014041f005),(1901,0x1d4039dc10010041f001),(2806,0xf003a00001814041f009)]
private def state141 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,131071]
private def pick141 (s : State) : Option Offer := wordPick s 4093 [(2213,0x301cc034b1020014041f007),(141,0x1f014073808814041f006),(1220,0xa00002cc00014043d01f),(3962,0x300cf01e28020014041f005),(1850,0x1c201805010041f00f),(85,0x1080e8a49a958020818061f004),(740,0x3800340000010043d01f),(2038,0x188005a0000018083d01f),(1752,0x155000000000014041f000),(3136,0x12c01810041f00b),(775,0x15ea0000007847700004030201f005),(1849,0x19404010041f003),(3005,0x344834d6809010041f007),(158,0x29540c010041f001),(2594,0x2ffb4f000018071f000),(1445,0x78280404004810041f007),(1745,0x74011b007014041f001),(1246,0x3a021400010004018061f00b),(2022,0x63bf8334012010041f001),(3109,0x33d2098005009014041f001),(2617,0x319b90a4a002800201c0a1f00b),(739,0x452600e800000401c061f001),(2313,0x3aa00008014041f001),(533,0x2a0054000002014041f005),(3052,0x6000020186010018041f001),(3033,0x24e444000000014041f000)]
private def state142 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,261031,262111]
private def pick142 (s : State) : Option Offer := wordPick s 16381 [(13942,0x1755c00010041f013),(4732,0xa505e1f00081c0a1f012),(11174,0x530bc7800818061f012),(8541,0xaf7202010041f00b),(10169,0xa94801814061f00b),(14010,0x5bd640508643800000834221f012),(10549,0x6f901b005018081f001),(402,0x31000e0000700101c061f00b),(11169,0x2896100000000081c061f00b)]
private def state143 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191,262111]
private def pick143 (s : State) : Option Offer := wordPick s 4093 [(3772,0x11005c00014041f013),(3532,0x1759800010043d01f),(983,0x3ccea000014043d000),(2414,0x2220c820014041f001),(1523,0x1c1011600010041f013),(3910,0x132b600acea000020101f013),(2103,0x24000680621010018081f001),(694,0xa0076e010018061f001),(1674,0x220202c00010041f013),(2634,0x36809b1804c439400001c071f000),(2100,0x684c8486000010041f000)]
private def state144 : State := follow initial [31,43,61,67,103,127,487,823,5503,8191]
private def pick144 (s : State) : Option Offer := wordPick s 4093 [(1919,0x2da200011005c00901c1013003),(328,0x193e6e0000180000200a1f013),(2834,0x41201442802402001c061f001),(871,0x24000000005008018041f005),(662,0x360018c66800014041f000),(1341,0xd400c00010041f000),(2311,0x24000000005002818041f009),(1875,0x260581600014041f013),(1462,0x2406b00d0000014041f000),(1217,0x1d1018000014041f013),(3602,0x8580050004014041f007),(1412,0x5038068008014041f001),(3209,0x6e04e0000001018081f00b),(777,0x1eccd000010041f013),(1239,0xd24000014041f013),(3842,0x7600004c0002018061f007),(1286,0x40001daa0000018061f000),(539,0x510742800014041f013),(1787,0x2100769555f008018061f007),(4039,0x160041ce3800814041f012),(3713,0xf026604805014041f001),(3950,0x100a801a0002814041f001),(3523,0xc824000001014041f00b),(88,0xb9a2000000814041f00b),(2130,0x7d2000002014041f001),(2895,0x17402b104ed0558000020101f000),(2280,0x1e0a1000010041f013),(3821,0x3e001ca80000018061f000),(1431,0x180a81005800014041f000),(2976,0x6520000048140613003),(916,0x6381600000014041f000),(267,0x13aa0ae00010041f013),(4029,0x14c91c074800014041f000)]
private def state145 : State := follow initial [31,43,61,67,103,127,487,823,5503]
private def pick145 (s : State) : Option Offer := wordPick s 32749 [(28543,0xe892400814041100c),(15452,0xa818000814041f00b),(2488,0xd9c040000180a13000),(27190,0x5e00000c0413000),(8691,0x7d78028140a11001),(21400,0xcc0dc030100411003),(3250,0x1ee101200010041f000),(16417,0x30000000c0413011),(19562,0x2c4085ac00014041f013),(32466,0x9502000001814041f001),(2475,0x783600001814041f001),(25875,0xe814000002014041f005),(25279,0xd803000001814041f001),(23502,0x29800010014041f001),(23417,0xd014850000101c061f005),(18679,0x7000ba8000014041f000),(11220,0x5007e4000002018061f005),(2323,0xe4b002000000201c061f005),(8808,0xc014c00000814041f007),(12597,0xe80008014041f001),(14592,0x2e0012560000018081f000),(31907,0x32348b8018140613005),(15365,0x1000000048100411002),(25801,0x100000000140413011),(2884,0xa01214040100613003),(23598,0xe0101200010041f013),(10912,0x23918a80134016c000020071f000),(24448,0x78000000000140413000),(27945,0x4502c7900081c1011009)]
private def state146 : State := follow initial [31,43,61,67,103,127,487,823,8191,9739,19477,34303,131071]
private def pick146 (s : State) : Option Offer := wordPick s 4093 [(3010,0x2d40a000ec002014041f00b),(3773,0x48cae864724d0a0000018240b1f00b),(164,0x5cc03002814041f003),(2384,0x466aee2801810041f00b),(1234,0xb98003004814041f003),(2791,0x1112a0004008014041f005),(1719,0x2000374004810041f005),(484,0x238010c30032e58010020101f005),(1489,0x18032e150008c73b8004820071f003),(3995,0x6c0cd7017020018061f001),(1631,0xa6180001d801d8004020071f005),(3642,0xb1e00020891200281c061f005),(2414,0xfc6240718008018061f005),(1495,0x2002b60005010041f005),(1859,0x1fda1a00010041f000),(3089,0x1b8000010014041f001),(1335,0x2429004f20d4200001c0a1f000)]
private def state147 : State := follow initial [31,43,61,67,103,127,487,823,8191,9739,19477,34303]
private def pick147 (s : State) : Option Offer := wordPick s 4093 [(265,0x19813200010041f013),(1205,0x26773800014041f013),(2152,0x1401e0c01810041f007),(2746,0x65002a002014041f00b),(1523,0x1c020054802014041f00b),(1980,0x7281a98808014041f003),(2248,0x11cf019c78f00281c0a1f005),(63,0x320002403001814041f007),(1420,0xb0700026092a01001c061f001),(3099,0x3c00281401810041f007),(1244,0xb6002003001814041f007),(1764,0x282466b408014041f005),(409,0x807c002014041f005),(2111,0x1a47b0008018061f001),(267,0x1d3c0d93009001818081f007),(2120,0xb5581e03004014041f007),(3725,0x1c1005004014041f001),(2242,0x1a0e0010014041f001),(2732,0xfa40000814041f003),(2027,0x1aa600001014041f003),(897,0x1bc00000814041f00b),(3990,0x1e34072a00d008018081f001),(3065,0x2e53ac4000000002020101f00b),(792,0x7e30c1c00801c061f001),(413,0x74cb6802014041f003),(2255,0x492003001014041f007),(209,0x6800c04004014041f001),(2923,0x1ae800001814041f007),(512,0x3ed400014041f000),(3818,0x83c000014041f013),(1093,0x961601271800000020071f000),(3263,0x10e0083be8b6ba5f0000024121f000)]
private def state148 : State := follow initial [31,43,61,67,103,127,487,823,8191,9739,19477,38953,131071]
private def pick148 (s : State) : Option Offer := wordPick s 16381 [(632,0x2a0e9f801f8000020101f013),(9480,0x8050053802814041f007),(6565,0xa0049725801814041f00b),(16026,0x380007266e010014041f005),(11603,0x580702d6b002814041f00b),(15047,0x100003605008014041f005),(11774,0x320001402808014041f005),(1171,0x2c8006ae805010041f007),(5011,0x1ac03fc00010041f000),(10407,0x18001856800814043d01f),(4491,0x240000c63804814041f001),(2776,0xf480113df004818061f001),(7486,0x8c0013e00d0994000024121f000),(12870,0xd014400000001c081f013),(10456,0xa9a00000020014041f001),(3488,0x1e028062808014041f005),(11362,0x17000f0001d005018061f001),(1324,0x1703c00801d009018061f001),(4025,0x12c4801ca0000001820101f007),(5612,0x2000a000000002018041f007),(2719,0x17c943e1a20004020071f005),(9555,0x360040052810014041f001),(901,0x1802580401c081f001),(10897,0x8e0a60041e65800198840002828121f007),(12565,0x183800f0002014041f007),(5307,0x220028152808014041f001),(3782,0xe87840410001018061f00b)]
private def state149 : State := follow initial [31,43,61,67,103,127,487,823,8191,9739]
private def pick149 (s : State) : Option Offer := wordPick s 32749 [(30587,0x2002b4a04814041f003),(7989,0x15048002814041f003),(25831,0x24698002014041f00b),(14014,0xa1cc000010041f013),(27341,0x11c1600810041f007),(3060,0x4aa11020d8000820071f007),(23241,0x160016d4a000018061f000),(14016,0xcda8000014041f000),(21621,0x1a0382880000014041f000),(15574,0xc10ee000100413000),(8775,0x1b5628030100413005),(10709,0x120e0e050100413003),(4791,0x1a0a80001814041f007),(22516,0x1042d00000000824101f007),(10743,0x2e4008014041f001),(24641,0xf800031804014041f001),(24599,0x3ddaa00c3000018061f000),(29909,0x132048100140613001),(16021,0xa9c0018140613003),(18542,0x2380d946880001c0b13000),(19322,0x58a10000140413011),(8194,0x6a2cac0a7d2b2100020281313005),(25365,0x1401400018100413003),(8042,0x1ae040140613001),(32316,0xd6000000140413000),(29252,0x26345048f0000180813000)]
private def state150 : State := follow initial [31,43,61,67,103,127,487,823,8191,15583,16381]
private def pick150 (s : State) : Option Offer := wordPick s 32749 [(30505,0x300c088060140411003),(24720,0x1cb54d41fb50000302c2013005),(6002,0xe00f2000010041f013),(17411,0x22910002129ac60000020071f000),(26523,0xfc001a00001814041f007),(12964,0x2d300000c6002014041f007),(26681,0x9800000000005814041f001),(8831,0xd8001300000000201c061f00b),(16209,0x196a98140001814041f00b),(24139,0xc2d140580c041f001),(16836,0x1ec00bd60025400000020071f000),(9662,0xe61600000d8a0500008024101f005),(31206,0x70603630001810041f00b),(31729,0x1bf500000631c0000501c0a1f003),(20126,0x34c007000000008200a1f00b),(1298,0x280018048141401001c061f003),(28991,0xc0e00000001014041f00b),(10925,0x9402ec6000000010200a1f00b),(23712,0x36001ce0002014041f00b),(29445,0x110001e0008014041f003),(10338,0x2fc3803400010041f000),(29777,0x31c005404014041f003),(10601,0x3c600e0000818041f007),(6286,0x2680173000010041f000),(20056,0x84cc130050140613003),(26824,0x1802b14018100613003),(8818,0x5e80037f800010041f000),(10821,0x29802fd800010041f013),(3863,0x35ee00368000001018061f00b),(11936,0xb00038000a020018041f003),(17606,0x1c604c0e008014041f005),(25283,0x1480000010400004018041f00b),(12736,0x45800022001c001c0004820101f009),(21553,0x7a40015000000018061f000),(31341,0x6068060008014041f003),(26809,0x1f8143802010041f005),(28504,0x361f2000000000818061f00b),(13348,0x1b4030004010041f005),(26079,0x1a401880002fc00004020071f005),(7407,0x990ac009001c00101c061f007),(17944,0x222e700202c00801c081f003),(16707,0x6865d9c0058860000020071f000),(5841,0x660000b020014041f001),(29662,0xcc80050000814041f007),(53,0x8140002565000014041f000),(9314,0x18040413003),(6775,0x16800534d0000180613000),(19364,0x1b402828000100413011),(11344,0x200002b46400100180613003),(70,0x5000440028100413003),(4625,0x2c000000100413000),(28063,0x62ac84a8000100413000),(22761,0x28049328000180611000)]
private def state151 : State := follow initial [31,43,61,67,103,127,487,823]
private def pick151 (s : State) : Option Offer := wordPick s 32749 [(8063,0x3d28044088140411002),(10757,0xe8a00040140411005),(16949,0xf7d0300c0411003),(8550,0x1601212000100413011),(19019,0x35b8100100413003),(22049,0x319c0b8200140411001),(25380,0x590a6228080180611001),(19616,0x20829c000140413011),(26694,0x4400b9c02014041f007),(4152,0x500000140413011),(16659,0xc0120010100413005),(17481,0xc81e7000000140613000),(30244,0x16150045d564b2c80000240b13000),(24167,0xc0001e4820014041f001),(26377,0x2eb24000100413000),(18204,0x1407450080140411001),(1094,0x12eae018100411003),(29877,0x58012000000140413011),(13843,0x1d8830028c38000000200713000),(19808,0x5026a04800814041100c),(18918,0x72f5c00010140811009),(22719,0x1c02d414000100411000),(28697,0x426805000814041100c),(5058,0x94189870010180611009)]
private def state152 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191,13183]
private def pick152 (s : State) : Option Offer := wordPick s 65521 [(51263,0x150002aa8028180613003),(1262,0xe0c1c10014041f005),(27817,0x2a00003400d00101c061f007),(8200,0x1ca08c410014041f001),(36006,0x58007c1c02814041f001),(50353,0x9a0a049408014041f005),(19898,0x454029c01014041f00b),(63579,0x1208a408014041f005),(34354,0x38000e0004814041f001),(58914,0x98f0002000001c061f000),(7315,0x706c000014041f013),(942,0x80ff02010041f007),(18712,0xf01e000001014041f007),(62832,0x1208c402014041f007),(49467,0xc16ee02010041f005),(36528,0x348c30800018081f000),(48319,0x402922810018041f001),(23614,0x5141300000014041f000),(45434,0x640000018140613005),(48460,0x161145001818041f001),(60111,0x2c001c000001014041f007),(54700,0x1fd001252800014041f000),(52494,0x1c00001a0000014041f000),(26172,0x2a000000c870e00001c061f000),(9501,0xb8015000020140613005),(35633,0x20000285145000018041f000),(40077,0x34000000018100413005),(62569,0x1a0d68040140813005),(28969,0x80080010100413005),(61432,0xa6b00000000180a13000),(9365,0x340b0000000180613000)]
private def state153 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191,15583,68071,131071]
private def pick153 (s : State) : Option Offer := wordPick s 16381 [(8966,0x1400020100413005),(13821,0xa580000014041f013),(14162,0xa0044727dae000020071f013),(2148,0x4830015a467800020020071f001),(4276,0xc47c039d8800001020071f005),(10964,0xc0000185004014041f007),(12955,0xe00000d001014041f009),(10308,0x8a0108e0001001c061f005),(12828,0xb01350800000201c061f005),(130,0xc00030a0008014041f007),(15759,0x2a0014000008014041f007),(308,0x12f81400014041f013),(12879,0x1c000000f802014041f007),(6922,0x780000000b8c00201c061f00b),(4963,0x2a322820014041f001),(4290,0x47a04001014041f007),(6081,0x38c6801014041f005),(2515,0x1a0018f70000014041f000),(16250,0x11de000010041f013),(3936,0x120302463004014041f005),(12544,0x16c000146002014041f009),(8633,0xc000bc0000018061f000),(14504,0x176000c00001014041f00b),(11570,0x4f05400558000040240b1f007),(10674,0x300f50000814043d017),(11052,0xc0001259820014043d003),(10579,0x1087800019754010020073d003),(13065,0x150000c0008014041f007),(8845,0xa010002c0e020814043d003),(6685,0x500265a804014041f007),(1801,0x7201202a0000018061f000),(1966,0x187c0384ed58000820071f013),(9904,0x1300280a5802014041f007),(10031,0x6f3020011001818061f003),(15387,0x25f10020014041f001),(8706,0x315e4e8434000020071f000),(4302,0x180018f60000014041f000),(3442,0xb1000100100613001),(14492,0x3c16200000010041f000)]
private def state154 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191,15583]
private def pick154 (s : State) : Option Offer := wordPick s 16381 [(6100,0x3a2701c01014041300b),(1899,0x180bb202010041f00b),(5656,0x3817a820010041f005),(11367,0x601d07f805014041f003),(4915,0xae8f0795d7c0003024121f005),(15855,0x7c00500004014041f007),(15554,0xe000020145008818041f003),(4104,0x45cc03a001014041f00b),(4620,0xc340902404014041f005),(16005,0x9dcb42e560686c0040240b1f007),(9456,0xa66000000801c061f001),(15666,0x12a10000a018a68294000000000000038221f000),(2102,0xcc000010180613005),(6751,0x1408d0000014041f013),(3501,0xc19402010041f005),(1418,0x1801dc001810041f001),(2486,0x360401e00001014041f007),(9189,0x2a0030160010014041f001),(1334,0x1c3ac02010041f005),(14011,0x1a0002100001814041f001),(9113,0x1c342c04010041f005),(14607,0x3003b80002810041f001),(6166,0x683070020014041f001),(2323,0x3d28ea4001d2cea40002030201f007),(12331,0x239e001010041f00b),(7511,0x2c140018b0d000018061f000),(6190,0x16001a600000014041f000),(7512,0xb000010140413005),(4162,0x6dc000008241213005),(11299,0xa008100413005),(5675,0x634080140713001),(7484,0x3700000180613000),(9252,0x290140140040180813005),(12296,0x182e48011d1c0020200713005),(13576,0x161ef0020140613005),(7068,0x2c000000018100413005),(6011,0x20001785e8000140613000),(8369,0x220420020140413005),(6288,0x13094940000201013000)]
private def state155 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191,16381,34303]
private def pick155 (s : State) : Option Offer := wordPick s 4093 [(2056,0x680668010014041f001),(2963,0x600a9a9408014041f005),(4050,0x5815402808014041f003),(954,0x44ef2bc01014041f00b),(3261,0x13335408014041f003),(854,0x1ab1202810041f003),(3739,0x89cc04014041f003),(1108,0x270f91c0fa740000240b1f000),(3099,0xa0440140010018041f001),(775,0x2cb001a06800014041f000)]
private def state156 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191,26161,34303,52321]
private def pick156 (s : State) : Option Offer := wordPick s 4093 [(3476,0x201900000014041f013),(2078,0x2828000008014041f005),(3636,0x4262701c04014041f007),(129,0x1f820078000001c061f000),(233,0xbb90038004014041f005),(1539,0x1698004014041f005),(2566,0x1217202810061f005),(845,0x3ac8006e4000018061f000),(1313,0x2e058008014041f003),(1083,0x307780000002014041f007),(320,0x240554050010014041f001),(3313,0xf224c0440004018061f005),(1665,0x840400008018041f001),(2932,0x400b400000014041f000),(236,0xe0460000014041f013),(342,0x66c810000001018061f007),(1609,0xa828038001014041f005),(2432,0x580e0a0000014041f000),(2888,0x26980018000201c0713003),(183,0x16802cdc533000010024121f001),(833,0x1698004014041f003),(2570,0xa280d00000014041f000),(3826,0x514d200000014041f000)]
private def state157 : State := follow initial [31,43,61,67,103,127,487,859,6871,8191]
private def pick157 (s : State) : Option Offer := wordPick s 32749 [(17005,0xad141a008100411009),(28660,0x40c74a0000140413011),(2979,0xb4068000180613011),(12821,0xc0c80ac0000014041f000),(8318,0x300218d2e01001c061f007),(9600,0x780e78002014041f00b),(24181,0x80083244a0000200713011),(12380,0x176020100413005),(20815,0xac7d1985400101c0a1300b),(5389,0x8900018100411001),(23511,0x41006c81000000201013011),(27628,0xc2014400000010201013005),(16727,0xcb4012c000000200713000),(3392,0xe42000180613011),(31863,0x280008140413005),(31797,0xa0010100413005),(5584,0x2801402c00814041f005),(5173,0x4800273d00000000024071f000),(12431,0x700004e800014041f000),(25157,0x5c0008140413005),(24899,0x3b19e78000180613000),(30076,0xaf200a000100411000)]
private def state158 : State := follow initial [31,43,61,67,103,127,487,859,8191,13183,15583,16381,34303,131071,274423,524287]
private def pick158 (s : State) : Option Offer := wordPick s 32749 [(31843,0x879903c026169800401c0a1f007),(8603,0x684d4810010041f005),(5231,0x10000000021600000001024101f00b),(1598,0x2c8015490000000000020071f000),(6727,0x3a0019e98000001a8001020071f00f),(23186,0xda030006002014041f00b),(2166,0x3801900010014041f001),(27036,0x124a01f22400000020071f000),(24036,0x1802c005802014041f00b),(9992,0x46c0c0000c004014041f00b),(30544,0x48e04038028a040018041f001),(14236,0x447ba8d91b7800d8001820071f003),(16943,0x340000000008014041f007),(1116,0x3138000ea2ec40008030201f003),(12300,0x2400002d140001018061f007),(6669,0x562580000001814041f003),(31362,0x70000000010810041f001),(22699,0x140245dc91c400000020071f000),(25190,0x328028002010041f005),(5683,0x34010c40020018061f001),(8905,0x160054140008014041f003),(31595,0xf2c00580e7008014041f005),(15219,0x602c5a8005001814041f003),(5122,0x700d0000d004014041f00b),(26880,0x18801ce2ebd08af40010024121f003),(30984,0x72ecd4808010041f005),(13594,0x1a03800c8036800000820071f00b),(23135,0x14000c02400002800101c061f00f),(17567,0xa40180000001018041f00b),(8694,0x3944001b000000018081f000),(28673,0x4800a500014004018041f00b),(29021,0x240015602801814041f005),(25648,0x130001094404a010018061f003),(1393,0x71c0480c041f001),(22038,0x1880000016002818061f001),(26047,0x5e800000008810041f001),(14113,0x6000068001a008818061f001),(30247,0x140098012000014043d01f),(22761,0x540000006010014041f005),(21475,0x33c000000010041f000),(31894,0xdb000073801014041f00b),(15747,0x44a10005400000000024101f000),(32728,0x46c0001c07002014041f00b),(15210,0x17380300000000018041f000)]
private def state159 : State := follow initial [31,43,61,67,103,127,487,859,8191]
private def pick159 (s : State) : Option Offer := wordPick s 32749 [(889,0x1392a28a0100180811001),(5583,0x1d4020000000014041f000),(28596,0x5200a01600000180613011),(1294,0x1870341a0000014041f013),(5693,0x8940048260000014041f000),(4480,0xe0005e00000180613011),(8510,0x2c0080100413003),(30220,0x2e0e0000c881000401c0713003),(17474,0x298280000010041f013),(22033,0x13ae05669a040018081f001),(1122,0x160018c010014041f003),(31342,0x138030c001818041f001),(20682,0xaac0603000000014041f000),(8540,0xb8e00643d50e00001c0713000),(11403,0xb0001200000140413000),(20166,0x74d8040140411005),(26675,0x50006448000140411000),(460,0x368580d0030180611001),(15281,0x2260000000140413011),(28106,0x416a002000014041f013),(1378,0xf480008020014041f001),(24884,0xd3c000000814041f007),(23029,0x4288c36000008024071f003),(10826,0x282e62804014041f003),(22596,0x2832402010041f005),(8209,0xea0007801bf136a00000240b1f000),(14965,0x219406054424c000020071f000),(18889,0x1ee00016a816c0008201211009),(31606,0x1880301b8000180711000),(13437,0x55a20021000008201011009),(19985,0xf006020100411001),(25113,0x1bea01680001c0711000),(22153,0x195c4c8520000cb400030302011001),(18329,0xf006f020100411005),(31356,0xb0088040100411001),(16121,0xd0aa000100411000)]
private def state160 : State := follow initial [31,43,61,67,103,127,487,1279,2143,8191,15583]
private def pick160 (s : State) : Option Offer := wordPick s 32749 [(28375,0x5c024c0040000030200a11001),(4318,0xcacc0040180a11005),(921,0x4801050140002814041f007),(17071,0xdd018005996008014041f007),(28971,0x38500d814d0010018061f005),(8051,0x15800002700161401001c061f005),(13578,0x530000a802a2800401c061f00b),(26492,0x4b4806010041f001),(13141,0x5df7006014061f001),(25965,0xd001a09966003814041f003),(1437,0x200003800280020014041f005),(18749,0x6c0000011002014041f00b),(14605,0x480002b5001001c061f003),(9091,0x2505242800181c061f009),(18613,0x468000049e118004509e0001828121f009),(24206,0xe60011f020014041f003),(21404,0x3a98115c000818061f013),(25530,0x380ea600115c000818061f013),(32238,0x7800007808010041f007),(20559,0x728f0a0012478000020071f000),(13390,0x17000c03380008014041f00b),(14232,0xf000504c0000014041f000),(8005,0x1602d380ac0000018061f000),(5605,0x10003a00001814041f003),(31230,0x50030737800010041f000),(29674,0xf6400001001c0711001),(25635,0x566000002014041f007),(31039,0x220d2a0000000201c081f007),(2170,0x701ea00000014041f013),(28987,0x8881e00000014041f013),(25378,0x1b780000002014041f007),(15730,0xc0c00060000014041f000),(6329,0x383d000000002014041f007),(15443,0x20002a880000000801c061f005),(8638,0x108a00e00000e004018041f009),(416,0x17000f8000f000018061f000),(6016,0x30340000c0004814041f003),(18264,0xf38000000014043d01f),(24735,0x79c00000014043d01f),(2530,0x358fa1001d6300000000020071f000),(27459,0xd2007000000140613000),(10839,0x18000000140413011),(26949,0x2c00020100413005),(30278,0x2d8e0a00c800000001c0713000)]
private def state161 : State := follow initial [31,43,61,67,103,127,487,1279,2143]
private def pick161 (s : State) : Option Offer := wordPick s 32749 [(22692,0x2198266818000000240b1100d),(2139,0x7e00038018180611001),(25542,0x182b5b5800010041f013),(10462,0x2c132b00d005014041f001),(8953,0x230100700003800281c081f003),(8106,0x5020005005020018041f001),(19170,0x2ac0044008000a80080200a1f005),(9234,0x14000a59020014041f003),(23006,0xd01e04010041f007),(30110,0x2000e000000002018041f007),(21161,0xc4440004018041f001),(6998,0x900db00000014041f000),(2171,0x222c300e3c0000000fc0000030131f000),(1694,0x3c02282800010041f000),(8547,0x370062cb0000180613011),(23493,0x26032ca0700a001814041f007),(14644,0x6201ed00048000018081f000),(12950,0x1c00200054e6000014041f000),(29005,0x120282003b18000014041f000),(12759,0x90000080000301c0611001),(24271,0x788c40134000000000240b11000)]
private def state162 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303,131071,524287,1048447,4194271]
private def pick162 (s : State) : Option Offer := wordPick s 32749 [(24135,0x20004c0a7280009014041f005),(27719,0x1a0014a92cc000a014041f003),(27483,0xe000078b0009010041f007),(22140,0x15a410010041f005),(15210,0x1df800010043d01f),(8255,0x166000007800360000024121f000),(18854,0x4c00018e6000014041f000),(6423,0x400030320010014041f003),(29306,0x3c058160001014041f013),(13322,0x2300c3563370000a018061f003),(20242,0x56600000014043d01f),(17108,0x55be800017ab32000001020101f013),(21250,0x680000110005014041f001),(29969,0x84007500257252000014020071f001),(5077,0x500090240006014041f001)]
private def state163 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303,131071,524287,1048573,4194271,10471423]
private def pick163 (s : State) : Option Offer := wordPick s 32749 [(24755,0x1a0015692cd6012014041f003),(29102,0x40000e8193a010018061f003),(16241,0x20d80000014043d01f),(30217,0x703800000010041f000),(16211,0x20d200138bc8d21514bc00088240b1f007),(21057,0x3a63001814061f00f),(24308,0x13bc280000002001c061f001),(21626,0x24048000000014041f000),(22390,0x404b5d803010041f00b),(1029,0x40004b209040014041f001),(16179,0xa80108010014041f001)]
private def state164 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303,131071,524287,1605151,3210301,4194271]
private def pick164 (s : State) : Option Offer := wordPick s 16381 [(11226,0xcf802c500b14010018061f005),(9068,0x980881423422020018061f003),(4810,0x4c12380e0002814041f007),(3968,0xa0000020f002818061f001),(10300,0xc60000bb800014043d01f),(11858,0x181d000a0005014041f005),(10270,0x280280c0000014041f000),(11992,0x78000704848a80000200a3d000),(12843,0x36a5008014041f003),(12154,0x7002eae805010041f003),(6998,0x6e02e2e005010041f003),(5459,0x2e0227c0000001818061f007),(12713,0x18dc0008018061f001),(8452,0x9a740000000401c061f003),(8763,0x1f600000008014041f003),(10572,0x48f038207010014041f003),(3425,0x15482a9010014041f003)]
private def state165 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303,131071]
private def pick165 (s : State) : Option Offer := wordPick s 16381 [(4934,0x4000080200010014041f007),(11350,0x1b001694800014041f000),(10062,0x1301900318c005014041f005),(11428,0xd08d66d0002810041f00b),(3351,0x160b1d605801014041f00b),(14754,0x134001800001814041f001),(2609,0x13003400008014041f003),(3344,0x2c75ace0000014041f000),(7127,0x895474180002814041f00b),(15131,0x10920526a8a1c000018081f000),(7810,0xc03c97f1fd000014081f000),(1522,0x3c064b9d98c008018081f00b),(4762,0x7c094b0136d32c009018081f005),(7668,0x3c001c070009014043d001),(4619,0x680000110009014041f001),(15922,0x482b838000010041f000),(14564,0x5004678b21e00a018061f001),(10053,0x2c1ec02c01010041f00b),(11500,0x134030000002814041f001),(10032,0x3dadba805010041f003),(3064,0x303583c8001810041f00b),(7375,0x32408925a0001814041f00b),(14945,0xa801c00001814041f001),(3590,0x13003400008014041f003),(14083,0x26801d806000014041f000),(5000,0x29400dccbb0000018081f000),(2221,0x1df8e034a24040018061f001),(2556,0x7300600230002014041f00b),(12284,0x16918000000014041f000),(8526,0x49e5380e0001814041f00b),(1796,0x1b02b8cb000000018081f000),(359,0x19cac002b005018061f001),(14310,0x445454dc76100000200a3d01f),(388,0x9b2c19236000818083d019),(13250,0x780004a1093600001c061f000),(4742,0x5c01402820014041f001),(14201,0x1a506c02014041f005),(15932,0x2b100010014043d007),(883,0xb30c014c4548002020073d011),(13350,0x4600000183000401c063d00f),(11964,0xa66b00b002018063d011),(3034,0xa01aa65008014041f005),(2174,0x1902b540650002818061f005),(1330,0x14c800003df003018081f001),(5918,0x4b00006b5e600801c0a1f003),(1424,0x28000010010041f005),(9846,0xa820001c00014041f000),(15984,0x92c0500000005014041f005),(8715,0x237680c00000014041f000)]
private def state166 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303,262111,274423]
private def pick166 (s : State) : Option Offer := wordPick s 32749 [(32165,0x2c03434002810041f007),(236,0x110040e3000018041f000),(25337,0x18300a52805014041f005),(15661,0xf000032c02814041f005),(4998,0xd800939c04014041f003),(4533,0x116b408014041f001),(19542,0x6807018a5005014041f005),(26655,0x2100000018c002818041f005),(32091,0x65a078008008814043d00b),(521,0x18110394f020014041f003),(13968,0xc8020c040014041f003),(26614,0x1ca00004289400888000024121f000),(17168,0x3e5001483808014041f003),(2479,0x5026e7010014041f001),(1689,0x33816984c00144c001820071f00b),(5001,0x3b40202010010041f003)]
private def state167 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,34303]
private def pick167 (s : State) : Option Offer := wordPick s 4093 [(704,0x2ccaf7000014041f000),(2981,0xb0001d5111ba000018061f000),(974,0x418008018d020014041f003),(1145,0x780600006001814041f00b),(2994,0x70045aaf810010041f005),(2725,0x200000002804814041f001),(364,0x317018052800014041f000),(3288,0x13800120000000000181c081f007),(1562,0x1402088a72b0000000123800000000038221f000),(83,0x18002e6400010041f000),(1162,0x32c00006048480000200a1f000),(450,0xc800080200002814041f007),(1086,0x8000050140002814041f007),(321,0xa98035d39e000018081f013),(2324,0x91f4000001814041f007),(1911,0x340680000004014041f007),(2091,0x4aa000000814041f00b),(322,0xb80c50010014041f001),(1108,0x1d76a804010041f003),(2831,0x2d5fc00a9d8001820101f00b),(2150,0x1501cc90003014041f001),(1415,0x28004ca00010014041f001),(1923,0x4a890361b0010024101f001),(3964,0x29e6d7804014041f003),(1033,0x2600004018041f001),(153,0xf9fc80980980002818061f007),(2620,0x15580000004014041f007),(143,0x1c80381b4000000000020101f000),(2074,0x135000c6004014041f007),(3247,0x1a0034108008014041f001),(3597,0x13048a00001814041f005),(3185,0x90000b9804014041f001),(2896,0x6c0002401014041f003),(609,0x161e17600010041f013),(4039,0x18f058000001814041f007),(3361,0xd440600000018061f000),(1088,0x50220334ee000014041f000)]
private def state168 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,210943,524287]
private def pick168 (s : State) : Option Offer := wordPick s 16381 [(10084,0xa0a180042d8080014041f001),(12814,0x710022003ba149a1000a020101f001),(15596,0x7000d7132b340e1f210005020071f009),(7680,0x9887054270a8006c1c00000240b1f000),(13921,0x2c0000328004814041f003),(7344,0xa5994a02800814041f015),(634,0x2a68000004010041f005),(15748,0x31fd80000004014061f005),(5479,0x780885000008018061f003),(8726,0xa5c000000014043d01f),(13449,0x67761180000000020103d000),(15968,0x3070337800010041f000),(14507,0x801600000b010014041f005),(5809,0x14001c3000010043d01f),(4090,0xa001a0b800014043d01f),(11913,0x28005800000814043d019),(2914,0x1c0002812000014043d000),(6899,0x5e010000700000018061f000),(1452,0x620043801a8f0f088002820071f001),(280,0xd022032520000014041f000),(5680,0x28008aaaa012014041f001),(14026,0x2580227cbd115150800381c0a1f005),(11303,0x3000a701b4020014041f003),(6659,0x68000040010041f003),(4324,0x2e8028000018061f000),(7218,0x320014000000014041f000),(9001,0x2c004032b008814041f003),(11246,0x20000540000008018061f005),(5651,0xa5981675800814041f015),(1902,0x2a68140004010041f005),(14482,0x22da9e016800000401c071f005),(56,0x560189c000000801c071f003),(9797,0x9d8000000014043d01f),(14992,0x5f400000014043d01f),(14014,0x7000108000814041f015),(8749,0x208000001040000008020071f005),(4356,0x108001028028a004818041f001),(840,0xd000602520000014041f000)]
private def state169 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,261031]
private def pick169 (s : State) : Option Offer := wordPick s 16381 [(2303,0x180840000002818041f007),(1783,0x22aff7c4f928003824121f003),(25,0x2c5020112802814041f00b),(13270,0x9001438004814041f003),(5187,0x780a0054b500a014041f001),(12053,0x4d0b00151c00429c0020020071f005),(7129,0x2100024028f003818061f005),(2327,0x118020050001814041f00b),(6552,0x3800420004018041f003),(2350,0x7ad000300004018061f005),(7804,0x399402c0300000018081f000),(6716,0x3a802149cc488a8000020101f000),(5832,0x1280580000000004018041f007),(14960,0x2803c3c04010041f005),(402,0xa6068094800014041f000),(7034,0x208800944910c3402001c061f001),(2565,0x5054b5006014041f001),(1460,0xc000048260002814041f00b),(5061,0x260000002c4e800000020101f000),(1576,0x144ad20000101c071f00b)]
private def state170 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,262111,524221,524287,4194271,10389361]
private def pick170 (s : State) : Option Offer := wordPick s 4093 [(1933,0xa80d8c33581c006018061f00b),(613,0x4d2268753000818083d01f),(1384,0x4c0367012010018063d003),(3029,0x1a821542020018061f005),(2725,0x9800000000003014041f001),(2565,0x603d2853840010043d003),(1014,0x450000c80320001081c083d001),(148,0xb018d0000014043d000),(1262,0x4d00bda9c01257804001c0a3d003),(273,0x2b00000001900642801081c063d001),(3983,0x4f802730970037270000020103d000),(1995,0x4004ddc8001810041f011),(2074,0x211300000000000181c061f001)]
private def state171 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,262111,524221,524287,4194271]
private def pick171 (s : State) : Option Offer := wordPick s 16381 [(8395,0x2e00298081c0040014041f005),(14180,0x16000174003014041f00b),(1311,0x62d82c3d80a010041f001),(8135,0xe95b4027a0000180a1f000),(8709,0x26ee420010041f003),(13506,0x3d8003b804010043d00f),(3019,0x16480142800814043d01d),(14249,0x200002004810041f005),(6204,0x300681080020018041f003),(15806,0x7000c01e6a4000018061f000),(15164,0x5710061cf020018061f003),(14719,0x1a0008810041f001),(7188,0x8489410a54a180012020071f003),(11653,0xa52d8e00a014041f00b),(13260,0x5c13f5227001814061f011),(5695,0x6b046684001810043d019),(1157,0x490004400014043d000),(69,0x5591e0015cf29e000000024123d000),(10862,0x2574d0056dc000018063d000),(16103,0x30400007810041f003),(7991,0x880a02820014041f001),(14177,0x1c0000273001014041f015),(8714,0x118000042c994010018061f005),(10103,0x5730c020014061f003),(10329,0xfc85ebc00301c071f011),(5638,0xa002400d1158c000681c061f005),(12187,0x480004a68b000014041f000)]
private def state172 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,262111,524221]
private def pick172 (s : State) : Option Offer := wordPick s 4093 [(1319,0x2c16058c6003014041f007),(1738,0x200295072ace004814041f00b),(749,0x200028e72810014041f005),(2489,0x45ad4010014041f003),(2467,0x6809398a9040014041f001),(3402,0x1403a3c20010041f001),(212,0x7680129002014041f009),(2348,0x75c000001014041f009),(1486,0x25c000014013d40004020071f005),(1201,0xe0650000001814041f00b),(633,0x6c00c75c00000020071f000),(1718,0x3c002d40a00001c061f000),(2479,0x143a802801810041f00b),(2629,0x115b0f1020014041f005),(1068,0x238140001411870010020071f003),(1967,0xecc0601c00005014041f009),(694,0x172208009cac00000020071f000),(3728,0x7cc062a8ea000014041f000)]
private def state173 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,262111,524287,1048573,1605151,3210301,4194271,10389361,33554167]
private def pick173 (s : State) : Option Offer := wordPick s 4093 [(1083,0xe9000a5001014041f015),(789,0x190000002010041f007),(2102,0x1aeb8e0118000201c071f007),(1224,0x100002a0002018061f005),(2075,0x6006c00a2804018063d003),(3421,0xd4000000018043d01f),(1989,0x36c0000000014043d01f),(3356,0x37f80186004018063d003),(2634,0x4480000000018043d01f),(1803,0x604f823bf820001f0a00000000038231f000),(3135,0x202d800001810041f011),(1505,0x5c1f78010014061f001),(1696,0x65000210001001c071f001),(1926,0xc012028000014041f000),(223,0xc6074000008014041f005),(2140,0x1a20000004010041f007),(3832,0x3ebea34d4800000001c101f000)]
private def state174 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071,262111,524287]
private def pick174 (s : State) : Option Offer := wordPick s 16381 [(7993,0x140606c49c4c3c080018061f001),(7403,0x280081a06008014041f005),(2713,0x502602a80a005014041f001),(9974,0xb38a0004018041f001),(13376,0x3181d00000003014041f005),(8758,0x141530107020014041f001),(781,0x4b328001810041f00b),(2918,0x1c5a0003600001c061f000),(3625,0xa180802da00a014041f005),(10127,0x43e37008014041f005),(2767,0x8800004cf3006014041f001),(2501,0x36c040015000003c1a0003824071f005),(3946,0xc09016d5810014041f003),(8317,0x2a400000015400000008024121f005),(3145,0x1600e010010041f001),(7156,0x700098010014061f001),(8106,0x19b0b400430000000028131f000),(11819,0x200001200004014041f007),(974,0x2c0021300000001840000028121f000),(3241,0x2e2740000c80040001820071f001),(3594,0x121f520000520100200a1f001),(11633,0x401b100002014041f005),(7630,0xf01b100000018061f000),(4852,0x1d8004404014041f003),(6371,0x3000065cd0001814041f00b)]
private def state175 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903,131071]
private def pick175 (s : State) : Option Offer := wordPick s 4093 [(424,0x2877a0af000014041f013),(3689,0xf0178000122400281c081f007),(1883,0x200d80e72801814041f009),(1156,0x680aa000001a00001c081f000),(1959,0x1ae004e7668000020071f000),(2530,0x14080b2c0001818041f007),(3042,0x140056a0040014041f001),(3756,0xe801100000003014041f005),(54,0x1d782850e3802001c061f001),(3563,0xe81c100005014043d005),(3361,0x3efa2801380005018083d005),(2500,0x240003800020014041f003),(1552,0x119c0816016000018061f000),(2307,0x324005668001c60000020071f000),(3771,0x240064000002814041f007),(1375,0x8c0280000001018041f007),(2723,0x20000012000008018041f001),(3358,0x4658000030c004018041f007),(1030,0x1229d4b040014041f001),(1032,0x220480002800014041f000),(1457,0x10ce0ea4a5340000020071f000),(1308,0x407c8024800015150000020101f000),(2765,0x7890384c05cd00004818081f007),(426,0x26045840008d3800000000000000034201f000),(2918,0x3350f80629f21800001820071f007),(1901,0x1df89403a800000020071f000)]
private def state176 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,40903]
private def pick176 (s : State) : Option Offer := wordPick s 4093 [(1814,0x241c01c0a0100413003),(3170,0x4600e00e0003018041f005),(1014,0x1e0003600001814041f007),(2852,0x500120340d000014041f000),(3343,0x7f79fd0100180713001),(851,0x140049a67800014041f000),(1916,0x4494690200140613001),(1914,0x5803fc2f800010041f000),(1750,0x2a772c030140613003),(3961,0x18000110000001c0713000),(2754,0x7026e038000140613000)]
private def state177 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113,8191,65257]
private def pick177 (s : State) : Option Offer := wordPick s 4093 [(2786,0x13c0000d4000000201013011),(3470,0x100c0c080100413005),(2210,0x3c2d7000010041f013),(811,0xc01484000014041f000),(2906,0xf012000000004014041f007),(3915,0xa58000a802014041f005),(3427,0x1a02cc40000000818061f00b),(1875,0x94e480000000018061f000),(2805,0xb800d01800020014041f001),(1093,0x1b02d28020014041f001),(48,0x5e51008014041f005),(2532,0x6780038007001814041f00b),(3460,0x168000688002a892198900002828121f007),(847,0x1c002400010041f000),(2334,0x16c000165804014041f005),(3950,0x1fa000005001814041f005),(2375,0x20001800c010014041f003),(437,0xb80e000000002814041f007),(3272,0xb0e05203e5ca000018061f000),(555,0x2807bc040140613005),(3268,0x1400e0e000100413000),(2718,0x241c1c080100413005),(3820,0x5c1188040140613005),(2397,0x2c00020790000140613000)]
private def state178 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5113]
private def pick178 (s : State) : Option Offer := wordPick s 32749 [(21329,0x16cc1e0060100411001),(22673,0x3819ea00000100413011),(17962,0x19808ac10014041f001),(29158,0xdca5bc5801818081f00b),(17403,0x2a0900a01014041f00b),(8782,0x5c00294000140413011),(3670,0x280220080100413005),(11660,0x138063430000180613011),(23026,0x202ad4080100413005),(5583,0x2c000040100413005),(9397,0x30001c603000000001c0713000),(21927,0x2c000198030100413003),(18729,0x85c06000000140613000),(30276,0x4b802024992c000002020101300b),(29531,0x5828000002abaa3108800050302013003),(14092,0xe00600528000140413000),(30042,0x117e0080100411003),(11319,0x16160030100413005),(206,0x1149a009a000010201011009),(22751,0xea120a08010041f003),(4007,0xb6140000010041f013),(32537,0x69ac003401014041f00b),(14787,0x700293c00000881c061f001),(27114,0x22a700001014041f009),(31241,0x8bc500004020101f001),(2408,0x5af029240020018081f001),(15884,0x16600090002014041f007),(30168,0x60120008014041f005),(30491,0x98000a80420000401c061f007),(22411,0xd4098500a020018061f003),(15118,0x1640010810041f001),(26850,0x220000e73000014043d000),(16173,0x18cec0000010041f000),(25383,0x1206201400000180611000),(10507,0x8d838e00010180611009)]
private def state179 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5503,8191,34303,131071]
private def pick179 (s : State) : Option Offer := wordPick s 4093 [(3547,0x2475d4fb0200140613003),(2142,0x6a8028100100413003),(1208,0x4802db86800010041f013),(2287,0x36020f2a05c000018061f013),(2256,0x38140c9ce000014041f000),(2075,0x4e000050002010041f005),(57,0x1d80000062000001818081f005),(1575,0xea000001e0000001c063d000),(2628,0x4c075800e020014041f005),(2705,0x3acf8000000059988010020101f005),(568,0x59e000009a6001018061f00d),(514,0x90009c01c000002818041f003),(155,0x1d0004a15c0cc080018061f001),(3971,0x2b00068084084004818081f001),(3910,0x2a0000000230c0001001c061f003),(1151,0x41dea00000000006486e0000028121f000),(2409,0x2600180c401e000014041f000),(1964,0x2801238007000014041f013),(3193,0x1c7003292814000014041f000),(3232,0xc80096a1300028140613003),(2908,0x3980202000010041f013),(911,0x13395465800014041f013),(1008,0xc43d54040014041f001),(3948,0x13601ef002814041f001),(3472,0x700000005c2002001c061f001),(1829,0x24400000000079000002024101f003),(3527,0x2e0020003001014041f005),(3079,0x6794000000c40009d0000028121f000),(1636,0x11501ad002814041f001),(2454,0x3c20000002a2c9110000024121f000),(468,0x3ed19e8012a817af0000020101f000),(2868,0x3045bc7000010041f013),(1520,0x200415465314004814041f001),(2311,0x5402a63a03a000018081f000),(121,0xc6008d89f000010041f000),(2488,0x2400012658100140613001),(3075,0x60200020a9000014041f000),(1586,0xb4e87dc200043ee10000282c2013003),(3092,0x530a089c07000014041f000)]
private def state180 : State := follow initial [31,43,61,67,103,127,487,1279,2557,5503]
private def pick180 (s : State) : Option Offer := wordPick s 32749 [(11920,0x15edec040140811005),(11951,0x290000994375a00281c1011003),(28157,0x176000a000a0018200713003),(16585,0x2c03802408010041f005),(30129,0x1ac40000028004018061f009),(26192,0x2c00000008400801c061f005),(26882,0x2000a000000002018041f007),(6121,0x380040a00010014041f001),(12322,0x60074535002810041f005),(20880,0x26488012003a1f8a8001820071f009),(30684,0x14001697801014041f00d),(12507,0x5000007a896010018061f005),(18567,0x3560f002fd507400020240b1f00d),(21246,0x1000000c808014041f005),(32115,0x1201ac03020014041f001),(28643,0x1b021204802014041f009),(29761,0x118058000e00e000018041f000),(24546,0x2809000020140613005),(3171,0x39802020100100413005),(1928,0x113800000080140413005),(189,0x120291c00070000180613000),(17110,0x1c7e00862808a00001c1013000),(20231,0x400002c000140413011),(10871,0x301481600000180613000),(30828,0x9000060000140413000),(26896,0x9000660000140413000),(11658,0x6a778020180611005),(29104,0x2ab80ca10800018081f013),(16608,0x183c17c01810041f003),(30030,0x183817801810041f003),(19775,0x200481466000014041f000),(29781,0x9054030140411001)]
private def state181 : State := follow initial [31,43,61,67,103,127,487]
private def pick181 (s : State) : Option Offer := wordPick s 4093 [(2760,0xa0019208810040d002),(993,0xcb6f600010041100d),(3965,0x1645924c010180611007),(1874,0x4b41100000814080d007),(3008,0x34f138000014041100d),(2761,0x173300200100411001),(2493,0x402067801814041f007),(1421,0x34caab003014041f003),(1150,0xc000d32526002814041f003),(4030,0x260002252810014041f001),(921,0x3a84010014041f001),(3453,0x7e0000c0413000),(3140,0x1c095d7c00100180611001),(3702,0x281800060140411001),(512,0x2840000a4a40000201013000),(291,0x991c7c00000180611000),(3589,0x3b8017e2952e51c0000200b11000),(295,0x68e6426800818060d00a),(4079,0x640000814060d007),(3881,0x404557900001c070d000),(424,0x2c0503600014080d000)]
private def state182 : State := follow initial [31,43,61,67,103,127,823,1279]
private def pick182 (s : State) : Option Offer := wordPick s 32749 [(29854,0x2800004408014040d001),(18325,0x1f600000810060d007),(8967,0x394564000140613011),(17545,0x264028100413003),(11751,0x6800002252000014041f000),(27390,0xd30012048000140413011),(23812,0x3f708806255b401001c1013005),(17214,0x485300338028100413003),(28566,0x2c2c000000100413000),(22703,0x2a020000100413011),(32526,0x762e0000100413000),(31508,0x70000080c040d007),(18075,0xde01000010041100d),(26845,0x2c01bc200100411001),(11958,0x2070018044be140100200711001),(9446,0x30180000000100413011),(14160,0x9940990009010814041f001),(26747,0x31c4800004402d4000020071f000),(20721,0x4809000000000140413000),(14425,0x7003a048000140613000),(7403,0x1802800000100413000),(17812,0x384568000100413000),(27122,0x2018746c0000180611000),(5712,0x3267000800000140411000),(16493,0x4008014040d001),(24638,0x804040d007),(21440,0xe00d6c00810060d007),(2210,0x39c00c8000001040018200711001),(29643,0x3480000007500001c100d000)]
private def state183 : State := follow initial [31,43,61,79,103,127,271,487]
private def pick183 (s : State) : Option Offer := wordPick s 16381 [(7294,0x10aaa010014041f001),(4441,0x1b0002e5326000018081f000),(3503,0x964f12004e0090201013003),(4428,0x7010674000014041f000),(15045,0x7348e6a80a0140613003),(1400,0x1401e0001810041f00b),(15331,0x2ef000000814041f007),(2728,0x28032c000002814041f007),(2998,0x1881472d200000020071f000),(11648,0x1c008bc0000018081f000),(15257,0x316058000014041f013),(7887,0x880aa39927002814041f007),(9897,0x1601d804800014041f000),(3152,0x3c1615c002810041f007),(9183,0x480652000014041f000),(8188,0xe38100c041300b),(11384,0x118b18000140813011),(7682,0x205000e03801814041f007),(1913,0x1e7363c000140613000)]
private def state184 : State := follow initial [31,43,61,79,103,127,271,541,5503]
private def pick184 (s : State) : Option Offer := wordPick s 32749 [(4855,0x480701c008140411009),(21705,0x10038000e802014041f00d),(24108,0x1041000fc160b818000024071f000),(5266,0x2c0039000014041f000),(25595,0x2c000814786000018061f000),(11919,0x14ef4000100413011),(14695,0x44100140413001),(11738,0x2a002c10014041f001),(25676,0x2955c015c0228001020101f00f),(4492,0xb87d8002110884000824121f013),(1176,0x1405e008014041f005),(6167,0x901003c800014041f000),(4810,0x606003828eac00001c061f000),(24748,0x18265400010041f013),(31872,0x980ca039c8000014041f000),(2322,0x68385530000010041f000),(779,0x176e000810061300d),(13202,0x2000016b3800014041f000),(23658,0x222000140413011),(9702,0x12c0d06956e00000241213000),(26811,0x1c0200c0411007),(7758,0x22002c0000140413011),(28148,0x4a2113e00027ac06610000003c2313000),(28863,0x2a0000ed2bb00001c0a1f000),(19452,0x70022b8820014041f001),(24157,0x9e0000500000201013011),(10580,0x48040140413001),(23768,0x2800180e7000014041f000),(1276,0x168028ab8000180613000),(25318,0x1516000100413000),(18458,0xaa000100413011),(405,0xcf00a00010041f013),(24468,0x482c000000814041f00f),(1092,0x780007013800018063d01f),(9584,0xc00170008014043d007),(8892,0xb200ec018100613003),(20118,0xf3ae46960000000020101f000),(31384,0x1ae0400c0411007),(24208,0x12010d0000100411000)]
private def state185 : State := follow initial [31,43,61,79,103,127,271,541,6793,8191,131071]
private def pick185 (s : State) : Option Offer := wordPick s 65521 [(3169,0x1a5180a0000814061300d),(63219,0x606800b020014041f001),(20151,0x7c0270000818061f011),(15426,0x34026a000810041f011),(16324,0x260000ac9803014041f005),(6138,0x9e40000000814041f013),(40124,0x980cd7820014041f001),(31949,0x25828b55604000020071f000),(26960,0x333884ab003018061f001),(49765,0x2d8f011c03c00001c0a1f000),(41826,0x3201d1446000018081f000),(30192,0x23002018041f00d),(10517,0x240181a400810041f011),(60733,0x14001ad0001814041f00d),(42531,0x50020d7800014041f000),(24521,0x50000000004e002018041f00d),(60701,0x54800300ca000814041f011),(11502,0x580003de0001814041f00d),(29555,0x821c0000014801480400200a1f001),(38506,0x70000044044010018061f005),(30021,0x70005050000010041f000),(57460,0x4400318c9000814041f011),(64177,0x3c00292a040014041f001),(64588,0x1800045d1010014041f005),(51724,0xc8007c8a2002818081f001),(35614,0x9000a00000000018041f000),(29040,0x6840200000018041f013),(48668,0x238000540003e0000401c061f007),(29426,0x90360040014041f001),(36746,0x70070484800010041f000),(29020,0x684c4800010041f000),(16567,0x10c44009e853be1700000240b1f000),(10615,0x1300171c011002800001c061f000),(7528,0x14c6801a00001c081f000),(18655,0x3c1408000014041f013),(57752,0x1206c00004814041f001),(46040,0x880105014b004814041f005),(8128,0x1ea8c00026c0000000020101f000),(19089,0x7d4d5002810041f005),(18922,0x1c50024d3000014041f000),(32699,0x11024a00001014041f00d),(52324,0x1a9440000032800000020071f000),(8909,0xe0680d0000014041f000),(43122,0x893012040014041f001),(64159,0x3801fc9af04cb8000020071f000),(14885,0x11258246040014041f001),(55132,0x14080009009014041f001),(10649,0x21000019a6c0158000020101f000),(26242,0x800ab38160000014041f000),(534,0x9822701c00014041f013),(63546,0x1c0008741380138010020101f001),(6561,0xb0d01f01f004018081f007),(7540,0x2e8018d7f80fe00801c071f001),(17913,0x1a03c000002814041f001),(50887,0x1800000012a0c004020071f001),(59838,0x6001649809000014041f000)]
private def state186 : State := follow initial [31,43,61,79,103,127,271,541,6793,8191]
private def pick186 (s : State) : Option Offer := wordPick s 32749 [(13540,0x1c29e00b30100180613005),(27941,0xb014e00810041f011),(32641,0x3b174c05600401c0a1f007),(25,0x2348d0192dd004818081f003),(11727,0x602405ac08014041f005),(21486,0x4800c3008018041f003),(13766,0x7006a2802802818061f001),(7130,0xe00007020014041f001),(23531,0x1656dc00810041f011),(6823,0xe006c10014041f001),(6335,0x1c2bc00814041f011),(11618,0x600000b008014041f005),(11915,0x32429c00810041f011),(11211,0x49a66820014041f001),(2182,0xbe13e2000018061f000),(25004,0x1c300067005014041f001),(7740,0x802a002c00014041f000),(15047,0x175e1ea00010041f000),(3083,0xa00000810041300d),(30555,0x8a68d00001c0713000),(29683,0x90028128028180613003),(28134,0xd000600000814061300d),(11571,0x8b0007f4000000000281313000),(6559,0x2438000f18048180613003),(18538,0x2a800000000401c1013001)]
private def state187 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,16381]
private def pick187 (s : State) : Option Offer := wordPick s 131071 [(114607,0x41000b0800018041f000),(79338,0x74d03000014041f000),(123681,0x9030b2b600010a49000020030201f005),(52810,0x1c6c04400101c061f00b),(119072,0x1a644c9fc00201c0a1f00b),(84376,0x2181b5c08010041f00b),(89462,0x1bd191ab12c004020101f00b),(130968,0x518b14800014041f000),(120271,0x564038002814041f00b),(84073,0xd65930da5000000820101f013),(80341,0x22226000010043d01f),(33092,0x480063800014043d01f),(9903,0x2aaae800010043d01f),(106022,0xe65dc2e0ee60000024123d000),(11621,0x5d5e5800010043d000),(19711,0x54000584a509058900028200a1f007),(55687,0x65a800005014041f001),(47425,0x8fc002802014041f00b),(102960,0x64e03802014041f00b),(74528,0x2256a18001010041f00d),(86172,0x1bf3f995000014081f000),(47786,0xa800a000c0004814041f007),(130482,0x440000f002200001c061f000)]
private def state188 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,26161,52321,131071,1048447,2096893]
private def pick188 (s : State) : Option Offer := wordPick s 4093 [(1899,0xb2408c0008018041f007),(4024,0x10d4002651f3cbfd8bcbfc0001030201f011),(697,0x12000120004014041f00b),(1212,0x4008c0000002018041f00b),(2290,0x2cdea0001014041f011),(1485,0x60f009bd510000101c0a1f011),(1143,0x3bb05000009008018061f005),(3256,0x119138000000138008024071f005),(797,0x46000001d005801001c063d007),(1697,0x180006404c010018063d005),(3375,0x545000c3022400020020071f001),(2552,0x3740000f000000018061f000)]
private def state189 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,26161,52321]
private def pick189 (s : State) : Option Offer := wordPick s 262139 [(72908,0x17bc00224c0004018061f007),(131894,0x4800e010400004818041f007),(80746,0x500a028200022014041f001),(156303,0xdb3000f4157c14000020073d01f),(55919,0x420000180010014043d007),(229832,0x3532c000000004020103d007),(68941,0x1995020b0001014061f019),(18667,0x3ba000002814061f001),(6586,0xef00000005014061f001),(233352,0x38377809010041f001),(202186,0x4e50002aeb3074992b552b0600020038231f003),(231501,0x449c687614009020071f001),(254115,0x140150000010043d01f),(7169,0x1c01f400010043d01f),(179337,0x25186f11b428010020071f005),(9225,0x362c040b4c400002028121f00d),(171436,0x1e000dc0940003818061f003),(245787,0xb9eea000014043d000),(25118,0x23510001014041f011),(135431,0x18c003800000014041f000),(40391,0x818180002014041f00d),(56214,0x1c6c020ccb3000000020071f000),(55256,0x9068000014041f013),(25666,0xb9600810041f011),(245005,0x71c1160002014041f007),(235165,0x740480007001018061f007),(56637,0xc800803002014041f005),(176412,0x1b4e00810041f011),(49045,0xc02d808014041f001),(6844,0x1e1f400810041f011),(62749,0xa0006010802018041f005),(98070,0x64120020014041f001),(94356,0x345940004018041f005),(50897,0xe0074e03801014041f00b),(225120,0x12000118802014041f007),(243816,0x24000000020018041f001),(85912,0x12121010010041f003),(36443,0x14804900801c071f005),(90851,0xc022a0020014041f001),(233772,0x1186f11b428008020071f005),(36424,0x5c45b1000201c061f00d),(224548,0x3510001014041f011),(71989,0x280601250000014041f000),(7289,0x2a704c000014041f013),(65601,0xcc007e0d7a00008020071f001),(181909,0x43520000000101c061f007),(94483,0x420005000002018041f005),(175639,0xe2008c01a264000020101f000),(127567,0x1c0483260000014041f000),(175309,0x146048a00000014041f000)]
private def state190 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,26161,69247,131071,262111]
private def pick190 (s : State) : Option Offer := wordPick s 16381 [(6077,0xda8e55004014041f005),(8719,0x70026b3804014041f005),(3494,0x2a0a14002801014041f00b),(12691,0x888008010018041f003),(8497,0xa8022600208000080240b1f003),(7649,0x49cb54810014041f005),(4966,0x3a9d801010041f011),(13428,0x180002ae0004014041f009),(5288,0x2c0002c0000004818061f003),(4429,0x1a81402ada814003020071f005),(8475,0x38000263600002818061f003),(3332,0x7805c88dee5c00001c0a1f000),(768,0x3000a396ea010014041f005),(7795,0x300082d06001014041f011),(12356,0x6800006200010014041f005),(8585,0x44000038000e001018041f00b),(12239,0x1700016000000008818061f003),(2410,0x880a8000000000001c061f000),(7802,0x480004010010014041f003),(1158,0xd80048000044010018061f005),(2437,0x1900000c001014041f00b),(5471,0x500028285002014041f00b),(3381,0x2680000009400020020071f003),(2211,0x5b840012db148000020071f000),(4632,0x48010073190003018061f005),(2909,0x1f81000500d80002018061f009),(8283,0x58079810014041f001),(12606,0x1501e40020014041f001),(15300,0x6e023700000018081f000),(7526,0x2006523e6008814041f001),(7002,0x168325800810041f011),(5801,0x2501c9d280170fc000020071f000)]
private def state191 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,26161,69247]
private def pick191 (s : State) : Option Offer := wordPick s 16381 [(15180,0xa00094800020180613005),(5309,0x3120011000018041f013),(12925,0x6d4000020014041f001),(11606,0x6070082802014041f005),(9222,0xf014136804014041f005),(9743,0x700b16002014041f005),(2056,0xe01050004014041f005),(12848,0x162c0004014041f005),(14602,0x54001e0000014041f013),(11186,0xf812f00000001014041f007),(335,0x180c039710294020018061f001),(14172,0x1e5a0cb004014041f005),(2352,0x1055cdab004814041f001),(8715,0x1d80070000000004818061f003),(10748,0x2a0000026800001001c071f005),(5353,0x3d20c001014041f009),(14998,0x5003700000814041f00b),(13819,0xb000024001018041f007),(12896,0x2a6000a02802014041f005),(7931,0x82d587004014041f005),(14030,0xb8000b0000001014041f00b),(13156,0x460a488000040c44000000024101f000),(90,0x4da93801014041f011),(622,0x27800a000220a00201c061f009),(16246,0xe800028008014041f001),(181,0x11911000000000000000024101f000),(14747,0xc9c0000001014061300d)]
private def state192 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111,31231,69247,131071]
private def pick192 (s : State) : Option Offer := wordPick s 16381 [(2326,0x1a0018487540040180a13005),(4579,0x38028129000014041f000),(10722,0x7600004ac0a0d070000024071f000),(11584,0x300002d404010041f005),(12501,0x1d71c0000000124001020071f00b),(10582,0x12600158001111070381c0002824071f007),(2382,0x550064000000000101c081f007),(2637,0x808003e004900034060010024071f001),(2420,0x70018000c6000014041f000),(2381,0x4a016000000001018041f007),(2574,0x1000000980000010018041f001),(11437,0x682862804010041f005),(2742,0x4080006e000000280001020071f00b),(9706,0xa004def000014041f013),(11665,0x18400000fdc80052b9b4a0010024121f005),(11259,0x28c05bc08080c041f003),(4566,0xc16080007ea2e153f6900000028133d01f),(10080,0xcc81080001814043d003),(12947,0x75ea00005b3d003f0000820103d019),(136,0xb00007380010014043d00b),(11364,0x300334800010041f000),(6512,0x6c0006840ac590040018061f005),(2563,0x96a0000000000000101c061f00b),(11677,0x680000011000014043d01f),(11497,0xfd40000000000814041f00b),(1720,0x25008b001c7c8002018061f00b),(7194,0x680000011479800018a000002c131f000),(5486,0x2680005d280001c5000181c061f007),(9445,0x29800d0005002014041f005),(2804,0x5580004802010041f005),(13315,0xb012d4000046000018061f000),(4734,0x1e02a000e000001814041f007),(6090,0x22c00292180001020000024101f000),(14623,0x23002a88000c2030800181c0a1f007),(5588,0x1a001c0091ea000014041f000)]
private def state193 : State := follow initial [31,43,61,79,103,127,271,541,8191,10111]
private def pick193 (s : State) : Option Offer := wordPick s 16381 [(4858,0x2555940080100411007),(10680,0x1e01aa004010041f007),(15359,0x1484b4110002014041f00d),(7100,0x13040070009014041f003),(2282,0x722a00012a000040200a1f005),(6326,0x18e15104be4be0000030201f000),(1219,0xbd9e44f463c800008024121f007),(12832,0x660000000818061300b),(6540,0x3801a00000014041f013),(15203,0x34d000000002014041f007),(7691,0x280980000010014041f001),(278,0x30000040100413005),(14209,0x3e0480000001014041f007),(10593,0x34003c000010014041f001),(3595,0xa00200010018041f001),(7088,0x72119c0244001020071f00b),(3434,0x6e2c6403482c000020071f000),(6276,0xb00e002800004014041f007),(2244,0xf76022034000000018061f000),(2529,0x28015003e0040014041f001),(2932,0x85500a000014041f000),(6721,0x880a007d00000014041f000),(734,0x1c1a18a00010041f000),(12257,0x158a8000201c0713005),(7755,0x19418000000200713000),(6340,0x248598000140413011),(14772,0x1d3200040140413005),(4953,0x2108010180813005),(8771,0x160000000810041300d),(8627,0x10ee00000000010ed72b000000000342213000),(15757,0x824eb30000140413011),(2950,0xd8b14b001018061300b),(12210,0x560790040140613005),(8230,0xc8000005f1c6000018061f000),(422,0x25dc020100413005),(6330,0x250026000346800001c0713000),(2029,0x5a012f120048180813003),(6357,0x37208001018061300b),(15991,0x24000364000000200713000),(4556,0x330220000180613000),(2468,0xa64a714e000000202c2011007),(15004,0x8000f000000140413011),(1091,0x1544d000002108c718e000002c1313000),(1710,0x2c0a81eb00000140611000)]
private def state194 : State := follow initial [31,43,61,79,103,127,271,541,8191,13183,15493,69247,131071,524287]
private def pick194 (s : State) : Option Offer := wordPick s 16381 [(12899,0xab211801d9144ac8010020071f005),(9968,0x2cb2000b2002814041f003),(1044,0x2862250171a002818061f009),(13466,0x5600a00a000018041f000),(10996,0x59fc9d000001bc501c000000000001699f62d33ec000000005c431f000),(11692,0x13003000020014041f001),(4173,0x582ae0000e008814041f001),(7636,0x68fd5800800138a00028200a1f007),(7789,0x68780055008810041f003),(2314,0x13060000020014041f001),(12076,0x700c6000000000001c061f000),(12519,0x58700007010810041f001),(12045,0xffacc00000000a0280004828121f003),(14742,0xc026609808014041f005),(9260,0x6e00004e0002018061f005),(1790,0x1d12ac005804814041f001),(15983,0xd800000005014043d001),(491,0x27700010014043d001),(15281,0x2a8060000014043d01f),(94,0x1a005ce01014043d00b),(3805,0x34188f86004018063d00b),(2360,0x200075250004014043d00b),(11164,0x780b00004014041f005),(12187,0xc55c8009001814041f003),(189,0x160250a69d6010018081f005),(9021,0x16504a40004814041f003),(7873,0x680008014a008014041f005),(12511,0x5801500000003014041f003),(2604,0x480115800b004814041f001),(13532,0x32220020000000001c061f000),(7867,0x4686ee804810041f003),(4374,0x180092532010014041f005)]
private def state195 : State := follow initial [31,43,61,79,103,127,271,541,8191,13183,16381,69247]
private def pick195 (s : State) : Option Offer := wordPick s 4093 [(2952,0x50000744d03a02001c0a13001),(454,0x9d800568000008828121f003),(2116,0x180089811000014041f013),(1992,0x1a801a800010041f013),(1638,0x1480187451399d735f0040024121f001),(612,0x3002b5a0000814041f00f),(3039,0x158228bc5e000003024101f001),(54,0x400005f406001814041f003),(1421,0x4e01030c001818041f001),(2281,0x3b011740249000018081f000),(2856,0x148804609de000018061f013),(1017,0x4bc074c4e080014041f001),(1507,0x30e041a8e058020018061f001),(2722,0x11155c012001c00081c061f00f),(1679,0x1978000002014041f00b),(34,0x143c140020010041f001),(894,0x42d000002810041f005),(3831,0x6076400000014043d01f),(610,0x96800000d71e800000fc0000028121f000),(2569,0x120232a002400001c061f000),(1010,0x4000f483a0010014041f005),(2338,0x281568000001014041f00b),(574,0xd81bc2000000018081f000),(335,0x6ed1922a560003018061f007),(3568,0x14381d1004014041f005),(14,0x266480064940004814041f007),(3828,0x60ec00146000014041f000),(421,0xc800031da6002814041f007),(203,0xf8000f622456000018061f000)]
private def state196 : State := follow initial [31,43,61,79,103,127,271,541,8191,13183]
private def pick196 (s : State) : Option Offer := wordPick s 32749 [(25650,0x36f2cb0000010180811009),(19084,0x13490765a0000201013011),(22100,0x31c17500020140613005),(20050,0xcd555d7e0981c6e6149800002030201f007),(8493,0x209780ed3804014041f007),(10569,0x17991811010018081f001),(27841,0x1f2d4a9a004018061f005),(6509,0x1419e002010041f007),(7287,0xb24b04803014041f001),(3767,0x398f0001ab500201c0a1f007),(6656,0x181ad4c00010041f000),(27413,0x2e05b0a92800014041f000),(11032,0x3c1e018000010041f000),(23093,0x23300040100413005),(25309,0x140010100413005),(31612,0xb20e100100613001),(26899,0x200015203800014041f000),(29900,0x2c000000030100413003),(14566,0x2047165040800001c0713000),(2980,0x35e2d8000100413011),(17793,0x85800028180613003),(9087,0x100f808014041f005),(21628,0x1c00341c00810041f011),(5962,0x300380063010014041f001),(27006,0x3800b59143c4b400c01c0713001),(22543,0x5a800000180613000),(16884,0x1418eca000100413011),(27048,0x4012000100140413001),(22414,0xb0000a70020200713003),(12953,0x1a001c00c000014041f000),(2639,0x2780081c0713005),(14170,0x302e008140613005),(30911,0x370000080180813003),(7843,0x2c14020100413005),(6960,0x2804000014041f013),(9515,0x1c1f000010041f013),(28123,0x4529b801814041f007),(1133,0x92959001814041f007),(30485,0x68344b004010041f005),(20596,0x200400004001014041f009),(10203,0x11b280073804814041f001),(4998,0x13050108000361400301c061f003),(32464,0x34a300063804814041f001),(19338,0x11004004e0000001c081f000),(12944,0x40000013007700350000020101f000),(16345,0x2f99000070000003b11a9cc99000000382313000),(28884,0x2800020100413005),(31300,0x38029c0538000140613000),(29797,0x18000080140413003),(26292,0x1200020100413005),(17593,0xc0000298000140613000),(6872,0xd0f0000100413011),(24165,0xc00e40108100000200713000),(21838,0x6d01fe4386200001c1013000),(1861,0x9aa5000040140811007),(1352,0x278001307881e00301c0711003),(18139,0x4400800000140413011),(17716,0x18024c001634140000200713000)]
private def state197 : State := follow initial [31,43,61,79,103,127,271,541,8191,16273,16381,31231]
private def pick197 (s : State) : Option Offer := wordPick s 32749 [(29355,0x6bc0092400814041f00d),(2730,0x1ae282274000814041f00d),(13313,0x3c001d5c00010041f000),(31023,0x3c14000002810041f001),(20776,0x50000680510000081c061f00b),(16970,0xc074000001014041f00b),(30409,0x2839818000010043d01f),(14266,0x10078000020014061f003),(22710,0x42029800000081c061f00b),(19540,0x22fc00000010043d01f),(6270,0x16ea0000000014043d000),(27808,0xf86d9921200200200a1f005),(1679,0x2805ab6e802010041f00d),(14625,0x20000e1f554000018061f000),(657,0x8a28ec000833df80000000030201f000)]
private def state198 : State := follow initial [31,43,61,79,103,127,271,541,8191,16381]
private def pick198 (s : State) : Option Offer := wordPick s 32749 [(7418,0x142a0a800010140411009),(28646,0x1e13f9e040100811007),(12639,0x7500d5a00001c0713011),(3520,0x206091582c12000024071f013),(18592,0x121017202010041f005),(30819,0x1be9278406400101c071f009),(15137,0x2c03800a4800014041f000),(9883,0x1940100000100413011),(25700,0x1ec826000140813011),(28058,0x1300e8040180613001),(3999,0x158020180613003),(20747,0x117000b00000140413000),(24473,0xe03088901001c0a11001),(3035,0x400001ad22960000200b13011),(14312,0x3ac00e1c10014041f005),(12401,0x222002c00014041f013),(24117,0x120060090008014041f005),(20604,0x980005c0009400201c061f009),(19629,0x14060000000814041f00b),(21949,0x120354113010014041f005),(15968,0xbbfc00c400e4001020071f00b),(25302,0xc400154004014041f009),(8782,0x1c528033528000020101f000),(16859,0xc812000000014041f013),(32182,0x3350f7c0000010018081f001),(21653,0x1401df80000010018081f001),(465,0xdc6b00440008018061f005),(2069,0x800013801d0000801c061f003),(981,0x72c803b0000010041f000),(3200,0x6600000000000180813011),(31431,0xa300400c0411007),(3917,0x80000400000140413011),(31783,0x170000c00000140413000),(5132,0x1f700800c0411007),(16205,0x280045b100000140611000)]
private def state199 : State := follow initial [31,43,61,79,103,127,271,541,8191]
private def pick199 (s : State) : Option Offer := wordPick s 32749 [(13737,0x34143c00c0100411001),(2141,0xad144080180a11003),(3104,0x90002200000180613011),(30870,0x3100040180613001),(22820,0xe8c80010140613005),(10584,0x3f0049c260c0d8000024071f000),(10020,0x481f10020014041f001),(3535,0x783203001014041f007),(2115,0x2402812a0000014041f000),(27956,0x3540010140613005),(3557,0xc2f030080180613001),(9143,0x127c24010140613005),(7057,0x224e9020014041f001),(17717,0x200015695800014041f000),(22788,0x14420000140413000),(10833,0x19151c040140611007),(4157,0xa000d000000140413011),(17034,0x2a028100140413001),(15547,0x23dbc02010061300b),(7858,0xa000602d00000014041f000),(30276,0x31640000010140411009),(300,0x615ea00080181011003),(11234,0x90000480000140413011),(3729,0x120003492340000200713011),(30575,0x1100014000000001818041f007),(11741,0x3ec02540000000820071f00b),(23825,0x1794100100413001),(2979,0xa005d27c6c00001c0713000),(14191,0x3635c000100413000),(16206,0x79800010100411007),(6899,0xb90b0000100413011),(23941,0xdbd0000100413011),(27129,0xfb22000040201013001),(14823,0xc80020140413003),(26190,0x76c20388000001c1013000),(20628,0x10e000020100411007),(13983,0x2380951000000001c1011000),(19522,0x1600000030140411001),(27136,0xa2e900080180811001),(15259,0x7800010100411007),(26237,0xa08a0000100413011),(2835,0x1c17a0000100413000),(18880,0xa01e0000010140411009),(28284,0xd4000080140411001)]
private def state200 : State := follow initial [31,43,61,79,103,127,271,541]
private def pick200 (s : State) : Option Offer := wordPick s 16381 [(16369,0x1a8d66a250020180811007),(13600,0x10d0a0050100411003),(11780,0x1004041300b),(8844,0x19803c6d9d600281c0a1f007),(10106,0x8a5900010041f013),(9972,0x68c4881e6600281c0a1f007),(8178,0x95001810041f00f),(15158,0x19dc10010041f001),(10661,0x110662000140813011),(15869,0x2a0000801d231830000482c1313001),(15032,0xe1c0e000100413011),(12256,0x16c1810010041f005),(11971,0x62c80c800818081f013),(4232,0x368000a02801814041f007),(1735,0x2dc03402010041300b),(1803,0x2424048100413001),(389,0xc05e030100411001),(934,0xc80c4800008241211009),(4028,0x1200e00008180611009),(9716,0x15bb80018100411003),(2989,0x422ce00018180611003),(11719,0x22000095140000200711000),(9283,0x2c0bbdf4000180a11000)]
private def state201 : State := follow initial [31,43,61,79,103,127,271,631,1951,34687,131071,524287,4194271,33554167]
private def pick201 (s : State) : Option Offer := wordPick s 4093 [(1121,0x4860a280005018041f00b),(1295,0x34838020010041f005),(3846,0x500175003014043d005),(1259,0x480382de800010043d000),(611,0x804634950000024073d000),(1564,0x1427ed400010043d01f),(1533,0x1316dad4006018063d005),(400,0x36406008814043d001),(1648,0x40002d36000010043d000),(3337,0xe066207000014043d000),(3711,0x46ac8000010043d01f),(2362,0x30151330c000014043d000),(1705,0x4805ae0004010041f011),(2940,0xc05166a2801014043d019),(2451,0x829680003814043d005),(2373,0x29000000008000818043d01b),(3988,0x8ce628e800018083d000),(1287,0x1003400d35d0c000020073d000),(2115,0x7004c8040010041f001),(2376,0x66b010010041f005),(497,0x73df6003018101f011),(1428,0x240481082800014041f000)]
private def state202 : State := follow initial [31,43,61,79,103,127,271,631,1951,34687,131071,524287]
private def pick202 (s : State) : Option Offer := wordPick s 8191 [(347,0x91a40380c0002814041f00b),(383,0x9b0480079092b4a21200038240b1f007),(2626,0x38180702a0004014041f011),(2393,0xd007a585240000101c061f013),(2131,0x24045c10014041f003),(3588,0x30000ca400814041f011),(7707,0x4f1690010014041f005),(7660,0x6822f0004014041f009),(6916,0x240e63848bc00002820071f00b),(7312,0x17e002692009e001020071f009),(6949,0x45d254010014041f005),(3816,0x3035ac04010041f009),(219,0x21a049db4000020071f000),(4460,0x23800dac80118ec010020101f005),(1373,0xcd4000655004018081f009),(3408,0x80eaa3008018061f001),(6726,0x2fec001010041f011),(4699,0xc000039713001018061f011)]
private def state203 : State := follow initial [31,43,61,79,103,127,271,631]
private def pick203 (s : State) : Option Offer := wordPick s 4093 [(1836,0xb960703010041f005),(1202,0x1bd3c23d26000024121f000),(3946,0x14b880005802814041f007),(2513,0x16c00c002010041f011),(1656,0x15d3408010041f005),(2609,0xf649400014041f000),(2287,0x582a040003014041f003),(736,0x2e4c528002014041f00b),(250,0xe2503e00000000024101f000),(131,0x300430004001814041f007),(3086,0x2c1c300000100413000),(2128,0x14789800014041100d),(2454,0x458c50200140411001),(1621,0x5c0570030140411001),(472,0x290143603090000180811000)]
private def state204 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191,10111,524287,1048447]
private def pick204 (s : State) : Option Offer := wordPick s 16381 [(2743,0x128a0011dc80c008818061f001),(212,0xa0000017f7a46c50002024121f00b),(7252,0x1003a020018061f001),(5928,0x16806ada210002020101f00b),(1341,0x2d16001814081f00b),(139,0xa0b8288004014041f00b),(10269,0x700244484401001c061f001),(13401,0xdc00026e0d1814000020071f000),(15133,0x15d810010041f001),(10460,0x2a001cc00001814041f003),(1825,0xb800052408014041f001),(7594,0x5020010010018041f001),(190,0x240314a50002814041f003),(3870,0x4970081a0000018081f000),(1312,0x160003a07000014041f000)]
private def state205 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191,15607,34687,131071,499423]
private def pick205 (s : State) : Option Offer := wordPick s 65521 [(22274,0x400601416002014041f00b),(48137,0x1492000000000818041f00f),(22177,0x2fc01c02010041f009),(16462,0x605f200002814041f001),(23875,0x3200280e6008814041f003),(19826,0x13a4812d010014041f007),(13466,0x4e9190c26270000020071f000),(4161,0x300e8c8005000014041f000),(51024,0x27500010014041f005),(38199,0xb3a7202800014041f000),(21527,0x2803000008010041f005),(37145,0x21a480000004014041f009),(45267,0x1a038000008014041f003),(49423,0xd19405020014041f001),(1621,0xe31e605001814041f003),(43019,0x4800006e0002018081f007),(41407,0x4c2e8a000001018061f009),(17247,0x8000800082800002024071f005),(18970,0x2669d800000002018061f009),(50173,0x3d83800000010043d01f),(22689,0x48c080000014043d01f),(57765,0x5900a0000000014043d000),(37384,0x2c004c000010014061f003),(60190,0x18681ac00000014041f000),(15540,0x3a0028002802814041f003),(56481,0x167350004810014041f001),(34567,0x3026039c08014041f005),(64802,0x11780001010041f009),(1431,0x4806e0002018081f007),(16032,0x4cb90180003678000020071f000)]
private def state206 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191,15607,34687,131071,524287]
private def pick206 (s : State) : Option Offer := wordPick s 32749 [(23180,0x10000c0282e002014041f00b),(1309,0x99c800000000000818041f00f),(23297,0x5800328c008814041f003),(26611,0x1400000f0224003814041f001),(24242,0xe00275ae7df000281c071f007),(26098,0x120000ec01a0003814041f001),(23947,0x328c8005000014041f000),(8251,0x1a564dfe800000289000109991a00000034221f000),(31309,0xa099a60000a010014041f005),(16834,0xbb5600000000000f0f00080200a1f009),(17363,0x1c008018000014043d01f),(15842,0x79001f000014043d01f),(25430,0x1504712012000081c063d019),(7777,0x10b2f48006b154880000030203d01f),(7138,0x21100088004818043d005),(3597,0x2a088010000081c063d019),(8605,0x50015044000014043d000),(25969,0x98816001814041f00b),(7328,0x4d2000d000000f000081c061f00f),(15136,0xb0000328c010814041f003),(6416,0x34848008810041f001),(8350,0x1200390001e8003814041f001),(18459,0xbb5600000000000f0f00100200a1f009),(10580,0x21208014001814041f00b),(4873,0x1b8600000000814041f00b),(6919,0x26698000008014041f005),(21888,0x1b8600000040014041f001),(11470,0x2cd024000002014041f009),(18795,0x8c03c0000008018041f005),(17180,0x226698005008014041f005),(24612,0x7000046c810010041f009),(30713,0x46000000dae003018061f003),(32655,0x4d858000010010041f005),(3737,0xb47552000000000018061f000),(7826,0x1b460280a040014041f001),(6011,0x2e0678008001814041f003),(17987,0xb8c00128c04e002818061f007),(15538,0x1880958c0000000801c0a1f005),(10210,0x1407d0000008014041f005),(4312,0x180802c00004014041f005),(14858,0x28e2764980000002001c061f001),(32326,0x51c09e0000010014041f005),(25389,0x7d68000004010041f009),(30200,0x5338450000000000020071f000),(7139,0x509b099a802780330010020071f005),(31483,0x41a1000007020014041f001),(13754,0x9da52003180000004020071f005),(23851,0x116ee001c001c002020071f009),(12707,0x23010c000007c01001c061f005),(26699,0xa140028005000014041f000),(9552,0x166515002300008a00000200a1f000)]
private def state207 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191,15607,34687]
private def pick207 (s : State) : Option Offer := wordPick s 4093 [(358,0x315291129540100201213005),(1266,0x380008be2a008814041f001),(2653,0x8a8000540d005014041f001),(1768,0xa98140034000018061f000),(1933,0x37017000020010018081f001),(183,0x5100883800000081c061f00f),(390,0x6cc00008014041f001),(527,0x25d980001f80000001020071f009),(595,0x1a300024c40000018061f000),(780,0x3e0001402804014041f005),(573,0x188002c05010014041f001),(1958,0x10807000004018041f001),(362,0x4a3e1c0000000081c061f00f),(825,0x150001087000000001c061f000),(182,0x1a8000110002814041f001),(273,0xbc14000000814041f00b),(3166,0x10007000004018041f001),(2737,0x8941b30000014041f000),(3713,0x1ffa0000c041f013),(3484,0x2a69800010041f013),(3411,0x3fbe400010041f013),(746,0x43c00ae0005024101f001),(1763,0xa4400001c000281c061f005),(2992,0x72700b992000018061f000),(662,0x26d001e00001014041f009),(3957,0x308054000000014043d01f),(2238,0x3ca001402800014041f000),(54,0x8c22a040014041f001),(380,0x540e005014041f001),(570,0x3a0000008801014041f00b),(3192,0xb00000000000818041f00f),(2330,0x2a69800010041f013),(116,0x8be2a040014041f001),(2787,0x540d005014041f001),(2134,0x380000008001014041f00b),(490,0x3c4000054022c000020071f000),(1808,0x800005a967000014041f000),(3008,0x3d999c00010041f013),(1931,0x6001542109000014041f000)]
private def state208 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191,16381,34687,131071,249727,524287]
private def pick208 (s : State) : Option Offer := wordPick s 65521 [(35398,0x240a0920000000000818041f00f),(12594,0x5e0094350004014041f00b),(49507,0x33ca532e6020014041f009),(47060,0x909e90000010043d01f),(54021,0x4da5000014043d01f),(28170,0x28005e4ce000014043d000),(5510,0x58172614000014043d000),(51601,0xca0010810041f003),(13098,0x73acf001814061f00b),(34634,0x380040000000002818041f005),(40988,0x12000e02800014041f000),(35625,0x90000300c6004014041f009),(207,0x1200026d000014043d01f),(55841,0xa01b00003a9c000018083d000),(3095,0x4c00739c008014041f009),(21244,0x10001bc0014e003814041f001),(15652,0x427bea014020018061f005),(28575,0x6187004e003c00401c061f009),(6371,0xabba80a002014041f00b),(47666,0x208270c0000024071f000),(16856,0x1b387985090000020071f000),(36718,0x2a800da2600024010018081f005),(32187,0x4500a028000346000481c061f005),(4211,0x7c8c8001810041f00b),(57385,0x1a000017000991166300000200a3d01f),(10130,0x1c01a0bb9a000810043d019),(26983,0xe00002400900080018043d003),(62160,0x580038069a0000002818083d00d),(16433,0x380000eb480001814043d00b),(39123,0xb007c58b8001810041f00b),(65489,0x18e0408145c000083830d90104ef618c00000038223d01f),(7508,0xb855006ed018010043d009),(47138,0x3e45280b0011014043d009),(44390,0x36468378fe16ea0011024123d009),(3006,0x11002409002014043d01d),(65426,0x6d6702ca5018014043d005),(11006,0xb7281b3012014043d00b),(519,0x45800258b001814043d01b),(61953,0xe24b0049cd2b28000818083d019),(1482,0x1480e00467e0138fc0000020073d000),(32886,0xc4e6f020014061f005),(64741,0x1000028003018061f001),(53478,0x4800048002810041f005)]
private def state209 : State := follow initial [31,43,61,79,103,127,271,823,1951,5503,8191]
private def pick209 (s : State) : Option Offer := wordPick s 32749 [(1667,0xd94393014000018081f013),(1648,0xe0b860000000281c061f003),(13866,0x46cc0646040018061f001),(5186,0x95d20008814041f001),(15455,0x2a0018000001814041f003),(628,0x160003a07000014041f000),(14039,0x3802c2c000100413011),(17414,0x1a40000000140413011),(28839,0x10e001400000180613000),(4957,0x1730003a03a0000180613000),(20134,0x8b072050000180613011),(3596,0x4bc4a800010041f013),(7963,0x28000540d005014041f001),(962,0x37c017400000200001020101f00b),(18147,0x29001143c38000008200a1f00f),(15787,0x360000094802014041f005),(15169,0x126000108010014041f001),(22641,0x18580e00000814041f00b),(8871,0x9cc0006d365b40000018061f000),(10655,0x20141dc000100411000)]
private def state210 : State := follow initial [31,43,61,79,103,157,271,313]
private def pick210 (s : State) : Option Offer := wordPick s 32749 [(19104,0x8d5000010041100d),(3772,0xafd0030100611003),(7109,0xc30100c041300d),(9191,0x3a2006b402814041f007),(1208,0xb7280d33008814041f001),(10362,0x2002ef0011010041f005),(20009,0x1000aa03010041f00b),(21109,0x13c50008014041f005),(3254,0x19e080002014041f009),(25633,0x1c002e804014041f005),(23694,0xc160f000810041f011),(14293,0x201001410014041f001),(12112,0x2cb529c00014041f000),(5022,0xe6aa3c00018061100d),(2458,0x1e0cc020100411007),(15053,0x1200aa020100411007),(26104,0x220024000140413011),(31366,0x26a0a1e84c0000000001024071f007),(25272,0xa2fd400020014041f001),(11656,0x1ff0c00000f000018081f000),(25609,0xc4001a0000180613000),(28253,0x1e0d4000100413011),(23039,0xa8041c0000180613000),(15977,0x154040100411007),(13923,0xb0020100411007),(1417,0x1e380c00001814041f001),(21263,0x107236c00034a0000030131f000),(7133,0xc1c0000000000014041f000),(16181,0x2d38000180613011),(23482,0x42d0000180813011),(7346,0x17e0180c0411003),(24822,0xd400d791c0000241211000),(6142,0x18c66bc00784a0020201011007),(14458,0x130598080140411001),(28479,0x87f2fa100001c0711000)]
private def state211 : State := follow initial [31,43,61,79,103,157,271,487,823,5023,8191,34687,131071]
private def pick211 (s : State) : Option Offer := wordPick s 16381 [(13300,0xa5d21204800014041f013),(2928,0xe818068004814041f003),(11330,0x524c009b3d3c000020101f000),(16152,0xb95693004814041f001),(11294,0x1200017aa2a2000020071f000),(7408,0x2ee552810014041f001),(8664,0x5c0b4a401814041f001),(2163,0x1d0064010040014041f001),(5221,0x8814b280ab004814041f003),(3909,0x212380f2020014041f001),(7780,0x640400aaa002018061f009),(1483,0xd000004802014041f005),(6432,0xc2c0016b6d000018061f000),(12836,0x1a33147004814041f001),(11408,0x280020010041f003),(15543,0xeb692a8008018061f005),(6548,0xc00001649200002818061f005),(10882,0x28000003516d6c000020071f000),(9988,0x30005ca00008014041f001),(13576,0x2e558126008814041f001),(13171,0x18038063000014041f000),(6915,0x5916cdc1828e800281c0a1f003),(6593,0x1a402b055885400000020071f000),(15663,0x2960800b6002014041f00b),(4364,0x6f8337802810041f003)]
private def state212 : State := follow initial [31,43,61,79,103,157,271,541,823,4327,5023,8191,131071,262111]
private def pick212 (s : State) : Option Offer := wordPick s 262139 [(159190,0x1b035ac00010041f013),(192515,0xe800039c01814041f005),(199663,0x80800002706100008024071f005),(253466,0x5c6a00fa4f9e008020101f001),(32909,0x22a05001014041f00b),(31011,0x18a8d032001018061f00b),(176775,0x2800400096080000024071f000),(101035,0x31dc35c08810041f003),(122898,0x16f90168010014041f009),(145270,0x3ab3ab00b000018083d000),(196905,0x43185b804014043d013),(237567,0x3802ac000014043d000),(135280,0x165c00e8e00001c083d000),(35130,0x5c08b80c000014043d000),(120384,0x1780000000000018043d000),(154865,0x602afabf80c010041f003),(80696,0x880290890000018061f000),(186898,0x4aa135800018081f000),(126340,0x825335004814041f003),(159320,0x191b5010018061f001),(112321,0x151002018041f005),(36307,0x48000a5400814041f011),(156665,0x1e1e01800010041f000),(122015,0x6c3873808810041f003),(239282,0x7702ae010014041f005),(50198,0x2c0006c9b46000818061f013),(162458,0x40000138c1800081c061f00d),(240342,0x2800121704176680e0004824071f005),(24097,0x9000004e46003014041f005),(111819,0x178000003b4a0010818061f001),(238863,0x8940000000001818041f003),(255337,0x22001810014041f001),(127242,0x8800002004014041f003),(201724,0x29000500000010818061f001),(210753,0xd6b000814041f011),(48569,0x1cd80b200401c061f005),(185631,0x3c00383c02810041f005),(178148,0x4d270004c0000000000024071f000),(236416,0x940369004814041f005),(218832,0x5240a542b2000018061f000),(214597,0x10048a294aa004818061f003),(250780,0xc0393b0020018061f001),(120233,0x26003179800201c061f005),(146032,0x1400500a5001814041f005),(104172,0xd600000a002014041f005),(13518,0x160034000aa00801c061f003),(88609,0xcbc000000014041f000),(2857,0x220040007000014041f000)]
private def state213 : State := follow initial [31,43,61,79,103,157,271,541,823,4327,5023,8191,131071]
private def pick213 (s : State) : Option Offer := wordPick s 16381 [(6549,0x12300e03000014041f013),(10454,0x17c000000014041f013),(12099,0x2ab01c005808014041f005),(11769,0x9402998c000294010020101f005),(6268,0xb070094808014041f007),(7480,0x2000154004010041f005),(1652,0x2b01e000659004018061f009),(9403,0x740210800000018061f000),(10270,0x218928005852e00401c061f007),(8151,0x44545a020014041f001),(725,0x20140208001818041f005),(10780,0x240504400014041f000),(15112,0x154255400010041f000),(12291,0x240000000245606c8f00040280b1f005),(12695,0xd3c00232fa010018061f001),(3253,0x668007b804014041f005),(16287,0x17801801014041f005),(12815,0x1d8001c403800101c0a1f005),(15710,0xa04cc0a5000814041f011),(1187,0x2b3005af00b000018061f000),(8420,0x176002400014041f013),(13612,0x360400008804014041f007),(5744,0x2a140600034010018061f001),(2678,0x32048000014041f013),(13025,0x48009dee002a40000240b1f013),(13827,0xa81a00010014041f005),(8695,0x320400d03804014041f007),(7212,0x23c822400028a8adf6425fb00010034221f001),(3445,0x4d60b010014041f001),(4719,0x1000006a00281c061f003),(1939,0x1e00e0001010041f00b),(11159,0xca0094000014041f013),(11721,0x1600680c80e32008018081f007),(1278,0x8000989411001014041f00b),(12208,0x5c0d02008004814041f003),(4216,0x3803b03e1c0038000020071f000),(4237,0xa156c010014041f001),(12117,0x220000108000014041f000),(5433,0xa5c972dbb0000020071f000),(15977,0x1b402d02d982c00000020071f000),(4096,0x5000580e7002814041f003),(16058,0x39916aa0802480208000020101f000)]
private def state214 : State := follow initial [31,43,61,79,103,157,271,541,823]
private def pick214 (s : State) : Option Offer := wordPick s 32749 [(24137,0x28000200c0411007),(4126,0xb6505000100413011),(14709,0x412701c000140413000),(6833,0x2028034428048180613001),(27151,0x180000001010041300d),(30532,0x90040100613001),(4653,0x280800c0413001),(31285,0x3802026000010041f000),(14033,0xa00000810041300d),(4935,0x900000810041300d),(8587,0xa80e000140613000),(13093,0x1e00ab0000100413011),(32254,0xb0000e3980000180613000),(21559,0xd18007809014041f001),(32288,0x5600182800000001c061f000),(22987,0x50001d8802814041f003),(4746,0x1670000000007ae154000008382311007),(10047,0x6c00028100180613001),(298,0xa70680048040140613005),(7174,0xd01480003800001c061f013),(12288,0x88000004a040018041f001),(23881,0x150184000000004001c061f001),(23691,0x3be2b040010041f003),(32191,0x1c008b6000048000018061f000),(3314,0x880a90000b000014041f000),(32408,0x2e0020040140613005),(24005,0xad00002c000140611000)]
private def state215 : State := follow initial [31,43,61,79,103]
private def pick215 (s : State) : Option Offer := wordPick s 32749 [(18918,0x68b0500810040d004),(11909,0x1e181804010040d003),(17937,0xc6fc8804018060d003),(25101,0x241f02c00814080d007),(12296,0x2c02607e0000018061100d),(5454,0x5011000008140411007),(7206,0x160000000100413011),(24887,0x1a007000040014041f001),(7721,0x13000052286002c00281c061f005),(10468,0x385ae0000100413000),(28270,0xa0028a8930df40000034220d000),(3110,0x16c004d1a002020100d003),(13746,0x1404a0000818080d006),(806,0xbc00010040d000),(15058,0xf578cde00001c070d000),(22716,0xba01008014040d001),(31973,0xac0a08014040d001),(15076,0x80a01010040d003),(7606,0x140000028100413003),(20891,0xb1412100100613001),(3795,0x4a00a00a2800018041f000),(4660,0x3816242400010041f000),(22296,0x11020a540000140413000),(22329,0x12000ee010100411007),(12173,0x4406018000140413011),(28752,0x3100f1d10000180613000),(5921,0xa700901010040d005),(24223,0xa5d04010040d003),(16121,0x2d8e3eb10000200b0d000),(3575,0xb0e0f04010040d003),(29327,0xa1640002018060d003),(7906,0x1a1a000000100413011),(3468,0x120480028000140413000),(28025,0x1a0a00000240000240711000),(27712,0x5e02010040d003),(754,0x5068000810040d007),(22888,0x707a00010041100d),(20332,0x901205b8000140411000),(23091,0xf00010040d000),(17934,0xe8af000010040d000)]
private def state216 : State := follow initial [31,43,61,79,127,157,271,313,487,8191,15583,131071,262111]
private def pick216 (s : State) : Option Offer := wordPick s 16381 [(6079,0x3b2efb000010041f013),(15829,0xb800700000014041f013),(373,0x4645c5600000000024101f013),(2673,0x43a00020014041f001),(13084,0x2e001d800010014041f001),(9981,0x2a22400010041f013),(5651,0x4b32b38b6348001824121f00b),(2142,0x1000f8000010041f013),(6918,0x14002400001014041f007),(2843,0x27a00028002018061f009),(7953,0x201dc10010041f003),(6224,0x37400b0b86c010c000020071f000),(4468,0x931c0002ac00000020071f000),(10972,0x3c58c6000014041f013),(10337,0x10e80e7004814041f003),(4354,0x375078b2ab28004020071f007),(4820,0x573e6c004814041f003),(8650,0xc300028004014041f005),(8269,0x106003000001014041f007),(12878,0x4f53a0004800818061f005),(117,0x11600084001014041f005),(4090,0x205074003008014041f003),(6749,0x421e0000e3400401c061f005),(1199,0x54e0004804814041f003),(14231,0x3506c6024002018061f007),(7091,0xe5002e00000014041f000),(14478,0x79b5ad040014041f001),(715,0x1ccfa42c270003820071f003),(11553,0xed40000010041f013),(8,0x832c00020014041f001),(1512,0x3fc00000002018061f007),(14130,0x200021000002818041f001),(1130,0x288019600000014041f000),(15867,0x28002d19e8e0040018061f001),(1140,0x13035ef004814041f007),(1112,0xa0006614ac001814041f007),(2841,0x196a82801810041f007),(7799,0x18a90000002814041f007),(7936,0x5062a00001014041f007),(2976,0x2a7ea000018061f000),(7446,0xf220004d0000201c081f003),(4806,0x7c0050001014041f005),(11104,0x320048e03808814043d001),(2096,0x109a01a020018043d007),(7470,0x120002c8002818043d007),(9259,0xa0981c07000814041f013),(16102,0x12bfd00514002818061f007),(3773,0xc000d6d000020018081f001),(2702,0x1a000005e0a00201c061f003),(6087,0x190006d7a80000018081f000),(8177,0x99c065ac0b001814041f007),(7052,0x194810e0000014041f000),(12481,0x1282c288000014041f013),(6263,0x266002d3e9366921b9d3c0003024121f007),(7526,0xfa021c00000014041f000),(9448,0x6601f40002a000018081f000),(4170,0x1b600202b8e84c7cda0ea0000024121f000)]
private def state217 : State := follow initial [31,43,61,79,127,157,271,313,487,8191,15583]
private def pick217 (s : State) : Option Offer := wordPick s 16381 [(4101,0x15da1e24100100413005),(3574,0x2d2c000001c061f013),(3763,0x128029100000000001c061f000),(8916,0x3a6e001c028140613007),(8496,0x10ea00005804014041f007),(7335,0x4a99440098002820071f001),(1617,0x176b02800014041f000),(2814,0xb00c701800014041f000),(4451,0x4aaa400285001800801c061f007),(1936,0x6d20420a5010814041f003),(5808,0x49287553b30f800001c0a1f000),(6088,0x11599af361305f8ce07a000402c131f005),(9519,0x9994a2810014041f003),(1778,0x8a80ad2800814043d019),(614,0xb9c0c6020014043d001),(8584,0x2a10d454854000020071f000),(7260,0x1128000000c008018041f005),(4840,0x7d3b85008010041f005),(2723,0xb80c04010d006014041f003),(406,0x9050046001104720000020071f000),(429,0x43b400d814157c000020071f000),(11056,0x363ef1c80001200481c071f003),(11107,0x1ba00008014041f001),(7596,0x8cc000010041f013),(6243,0x60880e340000018061f000),(12248,0x248014df40000cc000020071f000),(10025,0x3c26c01c00010041f000),(13521,0x580c698000014041f000),(12418,0x680550000010041f013),(13068,0x1a01c0000010041f013),(3205,0x1201a600014041f013),(9617,0xc600003a6d70004020071f001),(7537,0x1c20084f200000820101f007),(16163,0xc800070000814041f007),(8111,0x1c3c03c68000024071f000),(12885,0x17301a800000014041f000),(10494,0x17d55400010041f013),(3752,0x1f00027934d000018081f000),(13566,0x1e50151c0000014041f000),(14070,0x60008a98c7000014041f000),(14600,0x5642799c00000000201213000),(14271,0x58014301d0000014041f000),(14742,0x58006999cf000014041f000),(278,0x120344a5634a000014041f000),(12372,0x26a035ad780a0140813003),(16357,0x89000018100413003),(1378,0x4806010140613001),(10405,0x514e344000140613000)]
private def state218 : State := follow initial [31,43,61,79,127,157,271,313,487,8191,34687,40063]
private def pick218 (s : State) : Option Offer := wordPick s 4093 [(1845,0x9a00040000140413011),(2569,0x48c042004814041f001),(94,0x2dcb0280e7004814041f001),(2764,0x1a088220002014041f009),(1017,0x1e600340000014043d01f),(4062,0x5d800300001014043d019),(1127,0x480008000014043d01f),(2329,0x341102629004014041f009),(904,0xab340d6002814061f007),(2341,0x51fa56140000000020071f000),(3718,0x32004010005014041f003),(1810,0x27c001b7c000000001820071f007),(2277,0xcba8027c0000000020101f000),(1100,0x1c00b1c04014041f005),(3012,0xc1601801010041f007),(2027,0x26b021806000014041f000),(3600,0x320015204801814041f007),(518,0x1200020c6000014041f000),(66,0x1e0000000180613011),(2177,0x7801602f800000201c0713005),(2649,0x282c079400040014041f001),(450,0x980cfa032000018061f000),(3369,0x6c4965920048180813005),(864,0x201426e884940000200713000)]
private def state219 : State := follow initial [31,43,61,79,127,157,271,313,487,8191]
private def pick219 (s : State) : Option Offer := wordPick s 65521 [(27311,0x38a07e1080c0411003),(4103,0x25a19ec000100413011),(29750,0xdc01d401010041f013),(6727,0x94940c8003814041f001),(31531,0x302b3044048140613005),(60543,0x12d442e0011c21b98008024121f005),(8574,0x4a2e54810014041f005),(11760,0x321187008818041f003),(37385,0x153382403808814041f001),(7373,0xd5d4000020014041f001),(43855,0x17a00000004014041f005),(48621,0xa196000000004814041f007),(62641,0x25c4f700000000018061f000),(53466,0x38344480a0100413003),(60770,0x502012b0050140613003),(8429,0x17a06fd140060201213003),(14889,0x13200000125240000201213000),(59325,0x3987a8000140613000),(30726,0x540e2b8020140611007),(32711,0x2a0000000140413011),(31325,0x241dc040100413005),(59523,0x3000001188000140613000),(34039,0x295c1d4018100411007),(26376,0x285280000140413011),(53593,0xc1c009d000000200713011),(11083,0x1dbd00000014041f013),(8457,0x4004d240080002001c061f001),(17467,0x320438000002014041f003),(49181,0x1603bc140000014041f000),(44173,0x1821e18040100413005),(13293,0x2a0700ce80030140613003),(48694,0x6010000000140613000),(14396,0x50a500000140413000),(43398,0x300318000140611000),(25414,0x4b000004b9600881c1011003),(48334,0x320294100140611001),(52485,0x50680528000140413000),(6386,0x1b0c00c000100411000)]
private def state220 : State := follow initial [31,43,61,79,127,157,271,313,541,2503,131071,499711,699007]
private def pick220 (s : State) : Option Offer := wordPick s 16381 [(9758,0x1b1401401010041f00d),(13633,0xa4819975804018061f007),(14580,0xe140949400814041f017),(13217,0x51400a3c02014041f009),(12066,0x48d800015001018061f00f),(4737,0x382e001408014041f001),(9227,0x7c0a500002814041f003),(15939,0x965d874000001c071f000),(4881,0x2a6ae8a00000f0000824121f017),(8358,0x120b0c00000401c061f001),(10675,0x380005401014041f00f),(2009,0x31a8000000814041f017)]
private def state221 : State := follow initial [31,43,61,79,127,157,271,313,541,2503,131071,524287,699007,4431871]
private def pick221 (s : State) : Option Offer := wordPick s 32749 [(15004,0x29113010014041f005),(17413,0x2a6840038000078000820071f017),(5454,0x20242420010041f003),(13623,0xc4019806600281c101f007),(1414,0x2401900c01a010018061f005),(3955,0x104e80127401081c063d003),(31219,0x5a82e0b810014061f003),(13781,0x5a81605800014043d01f),(5707,0x2205024a010014043d005),(29565,0x881204800014043d01f),(20023,0x1380b0000000000008024071f005),(4019,0x700039d804018081f005),(25644,0x89e0000b00001c061f000),(4488,0x880010400900001c081f000),(25471,0x7041a05001014041f013),(6577,0x4801f01401014041f00f),(22862,0xc16c00810041f019),(5153,0x1540a2800014043d01f),(6986,0x71c07a802014041f00f),(31194,0xb81405004814061f003),(8355,0xb8000052c003bff8002024121f00f),(19512,0x2ec021e402010041f005),(10195,0x1c098010014041f003),(25375,0xf805a0000081c071f019),(26907,0xc40470000001c063d01f),(29350,0x34c1b3000814061f019),(17362,0x2980084c954c8008020101f003),(21506,0xe800b8000201c0a1f003),(13500,0xba3778c00801c101f003),(8830,0x440b00002818061f003),(20360,0xa004d4a0000814041f017),(19970,0x5508802969d6000000240b1f000),(26053,0x7a0132fa000020071f000),(2675,0x514158002014041f009),(16461,0x5c001d4802a1f8002820071f003),(4202,0x6e00760001ac000020071f000),(11750,0x180e5e000014041f000),(17924,0x2c06d6bd1000018081f000)]
private def state222 : State := follow initial [31,43,61,79,127,157,271,313,541,2503,131071,524287,699007]
private def pick222 (s : State) : Option Offer := wordPick s 8191 [(3681,0x2f6001e001010041f011),(2134,0x240024123810014041f005),(136,0x6406c04a1020018061f005),(59,0x3e0a000000814043d019),(3614,0x3eab00004014043d005),(7926,0x8202e3d436000c60001028121f013),(333,0x5a380000b800018061f000),(7248,0x15280005800014041f000),(5962,0x527632d008018061f003),(3914,0xe0002940000814041f017),(5298,0x700d00000814041f013),(6383,0x1b034005001014041f013),(326,0x89124180003624f4a7a40000034221f000),(4018,0x2a58008014041f003),(5911,0x2980198000810041f017),(6766,0x2815000800028001820071f001),(1944,0xa80013001d00401c0a1f003),(3423,0x700941804014041f005),(908,0x6b0008010041f003),(523,0x1172804014041f005),(1449,0x95400000000000282c201f003),(1317,0x11998a00020014041f001),(5453,0x2b830008014041f001),(3050,0xb723cc00a000018061f000)]
private def state223 : State := follow initial [31,43,61,79,127,157,271,313,541,2503,131071,524287,1048573]
private def pick223 (s : State) : Option Offer := wordPick s 65521 [(16048,0x100661c9008014041f00d),(55133,0x2465ac003006814041f007),(41914,0xf403c0200000018061f000),(49994,0x14280c03008814041f005),(1260,0xd01e00014043d01f),(46032,0x900a040001014041f011),(25085,0x4290072c0005018081f001),(32611,0x685000010041f000),(3229,0x2814589580002014041f011),(4328,0x1c009a26500c014041f005),(11008,0x3c1d7c03010041f005),(18685,0x1d01b000dc0004018061f003),(45000,0x2c1810010041f005),(27210,0x301d80020010041f001),(36320,0x208011d000088020020101f001),(33430,0x16e8805601001c101f005),(2626,0xf8001d0020180a1f00b),(34819,0x16000ec00010041f000),(53392,0x138058028028a003018041f00b),(43972,0x364086800014041f000),(43261,0x2a0038072810014041f001),(37783,0x35c0b4010014041f001),(49139,0x480127004014041f003),(3404,0x44c0d001014041f00f),(15211,0xe00d0363d3000818081f017),(22675,0x35c000001010041f005),(5563,0xa00014008018061f003),(8951,0xa5595ac000a2f000593ddce24200000034221f000),(42765,0x2a5f15800014041f000),(13434,0xc989586002014041f011),(12672,0x21000005000001818041f005),(411,0xa800703de7006014041f005)]
private def state224 : State := follow initial [31,43,61,79,127,157,271,313,541,2503,131071,524287]
private def pick224 (s : State) : Option Offer := wordPick s 32749 [(20472,0x38b52b0c600c814041f001),(18877,0x11939c04014041f009),(24306,0x5800d3088500001c061f000),(22658,0x1466e503caa003020071f005),(13892,0xa72e0c000a2a000020071f000),(22349,0x2d80058002014041f005),(6171,0xd800746804018081f003),(8378,0x8298dd3004014041f00d),(7018,0x703ae02014041f005),(23685,0x468c148087040c9026021a4c2d7000006840231f003),(1389,0x6c0d096ca003818081f007),(19211,0x18b014008808014041f003),(22808,0x1b2a8002808014041f005),(26349,0x16c0010010041f001),(15479,0x10368e800042c0010030201f001),(27430,0x180c04010041f005),(22951,0x800000002014041f009),(15500,0x31000030b005a00401c071f005),(14115,0x23c0094540000280020200a1f009),(30033,0x2003600010010041f001),(24806,0x17002c05804014081f005),(17167,0x10001e03800014043d01f),(16453,0x2e002cc0150000020103d01f),(31034,0x2a00500a000014043d000),(14379,0x3c3c1c00010043d01f),(12789,0x183c00008010041f005),(29611,0x3a0400a52804014041f009),(18882,0x1802995c10010041f001),(5615,0x34f066078001814061f013),(2899,0x7600e0000014061f000),(18341,0x80e700810041f011),(21269,0x2e01a001010041f011),(7325,0x2eb859044bb91706232e000002c131f000),(29594,0x25401ea004010041f00d),(5347,0xbf90001010041f005),(22594,0x3c8d0d7300002020071f003),(28923,0x2dc27a804010041f00d),(13037,0x5825ad0001814041f00d),(25533,0x2d827a400010041f000),(16281,0x20068000014041f000)]
private def state225 : State := follow initial [31,43,61,79,127,157,271,313,541,2503]
private def pick225 (s : State) : Option Offer := wordPick s 16381 [(4667,0x1bedae9806810041f003),(12088,0xb3a1b202010041f00d),(4648,0xd2d0a52806814041f001),(7918,0xa40004014041f007),(13356,0x1e005c002014041f009),(444,0x3001902408014041f003),(5697,0x14001e02010041f007),(5683,0x460345014800018061f000),(13133,0x890d802810041f003),(2566,0x2b01401014041f005),(5900,0x25ad80000014041f000),(9627,0x1ceed210010041f005),(11727,0xd1a4c04018061f005),(16368,0x40d29e7e88eb3a000002c131f000),(15584,0x6cf02e33a18002824121f005),(3785,0xb80e001814041f001),(1745,0x2055ac000014041f013),(1965,0x600ef90008014041f001),(8515,0x281977c000010041f000),(13579,0x21431edc00010041f000)]
private def state226 : State := follow initial [31,43,61,79,127,157,271,313,541,3301,26407]
private def pick226 (s : State) : Option Offer := wordPick s 8191 [(1157,0x5d223c880801c0a11001),(111,0x2c72814a5000014041f000),(1337,0x1801dc10010041f001),(6077,0x110001800014041f013),(6955,0x8b6000100413011),(6658,0x14002700080180613001),(4579,0x2a0038000014041f013),(1792,0x10500c00004814041f003),(6840,0x1b801200004814041f003),(1325,0x1c80004014041f007),(5712,0x42050c1a0000018081f000),(1122,0xb880e90020014041f001),(1003,0x94d3197d1008018081f005),(4769,0x2d1dde4914008020071f005),(7253,0x5000140905002018041f007),(701,0x200262401010041f011),(7122,0x3a10e78000db7bbb36dc0000034221f000),(2576,0xd000638000014041f000),(6033,0x3800b3fa2a00001c0713000),(8099,0xf0080000100413011),(6811,0x168002e00000180613000),(7972,0xd70400c0411007),(4639,0x24800c94300281c0711003)]
private def state227 : State := follow initial [31,43,61,79,127,157,271,313,541,4327,8191,31231]
private def pick227 (s : State) : Option Offer := wordPick s 16381 [(7806,0xad028a4000000180813011),(2107,0xd80002356a84d8020020101f007),(12186,0x140cabc02814041f005),(530,0x16000018100413003),(12190,0x60008c9009000018041f013),(11380,0x300005111040014041f001),(12557,0x16a0039c5040014041f001),(13430,0x1128000e00e003018041f001),(7950,0x1010100100613001),(3478,0xa07800000000180613011),(1449,0xc0e46c016200000020101f000),(14470,0x5040000000014041f013),(4146,0x23d731400010041f013),(6166,0x491d00629e248003020101f005),(3350,0x5c02d96401c0000020071f000),(13253,0x800285006004818041f003),(3367,0x7074063002014041f005),(11730,0x1040005be4011b5400000240b1f000),(484,0xe04000c30a000018041f000),(12452,0x130335a6040014041f001),(10945,0x19840008003014041f001),(15027,0x680e0b98c0000014041f000),(13777,0xa10d0c040100413005),(5632,0xa040ac6000014041f013),(2575,0x41385a0000fdf096b4280000034221f013),(9151,0x375019019001818081f007),(15247,0xa001e0b004014041f009),(14046,0x260000000008814041f001),(5431,0x3c05002b5008014041f005),(11202,0xd180001806010014041f005),(16170,0x740008000814041f013),(3160,0x7806ce020010041f003),(1586,0x580f0a04af9c011018061f001),(2213,0x281a000e0009014041f001),(8936,0x288000094800014041f000),(1859,0x352c0c80000000018061f000),(15291,0xc81000380e008014041f003),(11823,0x9c0300000002018041f003),(1317,0xb05415020014041f001),(15170,0x1c0a8000014041f013),(16003,0x128016000450000401c061f003),(10848,0x601c0b1c07001814041f007),(13893,0xd040180000014041f000),(10083,0x142c4005ed6f20030201213003),(14879,0x465600000001c0713000),(15728,0x23464fa00100140613005),(6586,0x2dd8000000000040b816000000902c2013001),(1347,0x1b0000000030140613001),(15848,0x5c00000000140813000)]
private def state228 : State := follow initial [31,43,61,79,127,157,271,313,541,4327,8191]
private def pick228 (s : State) : Option Offer := wordPick s 65521 [(1619,0x2625e7d7248a9405bf191000028302211007),(31599,0x64e0380030140613003),(64598,0x140040ce0008014041f007),(21205,0x63d0635f020010041f005),(2870,0x3740065d003818061f001),(735,0x6f005b98e9e4cde70005020121f005),(56433,0x5038b24801014041f013),(46263,0x54e6a2009002814041f00d),(6014,0x29ff808010041f003),(39530,0x4108f3005018061f003),(48417,0x1f886808014041f003),(38171,0x268008825ae039ac000002c131f000),(39977,0x148023c70021c70000020071f000),(52322,0x90034a861000018081f000),(28589,0x1002d600020014041f001),(17418,0xbe64c3284000020071f000),(28153,0x5f250dd122e00001c0a1f000),(50382,0x7d0040000014041f013),(49894,0x13aaaa0a805018081f005),(6241,0xc576c00018061f000),(64562,0x21081068b880000501c061f001),(34801,0x16c615499005018061f005),(24822,0x17b99bf00001c0a1f000),(40664,0x2504a400014041f000),(61728,0x113012600000140413011),(60560,0xe01c040100413005),(52694,0x64e70000814061300d),(14058,0x1103000001814041f001),(55696,0x300046594008018041f005),(65165,0xb8002c02354c002018061f007),(41567,0x60300033002810041f005),(42180,0x7e00f80132600001c071f000),(50336,0x500252000014041f000),(36296,0x901400e802014041f005),(34119,0x120881200000814041f007),(64550,0xc80080158c000014041f000),(42095,0xc00e02b186000014041f000),(41218,0x60000058c6000014041f000),(62616,0x2400028b18000180613000),(517,0x5671290000180613011),(14993,0x281dc028100413001),(11685,0xf490200140613001),(21980,0x2a0580000140413011),(47731,0x1825c1c01010041300d),(43838,0x7822088200140613001),(57320,0xb1000080140613001),(24447,0x328000003c8046c68000020101f000),(26390,0xc140000100413000),(30590,0x640273b7600001c1013000),(21045,0x3caec80100100413005),(44047,0x8001267f070000140613000),(65462,0x5c06330000140611000),(6689,0x550d2bc000140611000)]
private def state229 : State := follow initial [31,43,61,79,127,157,271,313,541,5503,8191,15493,40063,131071,262111]
private def pick229 (s : State) : Option Offer := wordPick s 16381 [(2896,0x1ea6a800014041f013),(1498,0xe00c002400014041f013),(10680,0x18804808014041f001),(11262,0x3520a020014041f001),(12471,0x2c0023000000818041f00d),(2079,0x182a22002810041f003),(933,0xb1e0410c0004018081f007),(11087,0x2052c0003c00000000820101f00d),(7588,0x13fe5000000002018061f007),(8927,0x2a6098000814043d019),(1035,0x1e900c00001014041f007),(12527,0x4ab3000071000002820101f005),(4208,0xc3f0162e270008024071f005),(15900,0x2a0002400000814041f00d),(6847,0x8e80031000000818061f00d),(1149,0xe502a0002814041f005),(14871,0x14400540191125c000020071f000),(634,0x10dfa10010041f001),(11414,0x1a904c01014041f007),(13024,0xa00c05a529002814041f003),(13939,0x24f17020014041f001),(13511,0x603d60b801014041f007),(7316,0x22000208c00201c061f005),(7453,0x3d40b001014041f007),(14551,0x50003e0002018041f005),(14573,0x4c00008c01c7ec000020071f000)]
private def state230 : State := follow initial [31,43,61,79,127,157,271,313,541,5503,8191,16381,31231,131071,318007,524287]
private def pick230 (s : State) : Option Offer := wordPick s 32749 [(5772,0x28280003a0008814041f003),(20666,0x180a814b001014041f00d),(32522,0xe3700880c041f005),(20405,0x702c004401814061f003),(24649,0xd10001d003814041f001),(23564,0x506dca000014043d01f),(30973,0x6e00005c0000018061f000),(10376,0x1a200001d003814041f001),(2178,0x1482a15120000000020071f000),(16033,0x401150000d002014041f00b),(23689,0x154193b541818000020071f000),(22779,0x38ad00015004014041f009),(30529,0x3028798007000814041f017),(22143,0x2007406a000000018061f000),(32662,0x2c6000062800814041f00d),(20530,0xbe400093000814041f00d),(26922,0x1c3403408010041f001),(28641,0x12000020004018041f005),(28473,0x8807000000818041f00b),(30718,0x74022498033c000020071f000)]
private def state231 : State := follow initial [31,43,61,79,127,157,271,313,541,5503,8191,16381,40063]
private def pick231 (s : State) : Option Offer := wordPick s 65521 [(19054,0x3241230060140413001),(11519,0x905c700810041f011),(27671,0x17015c00810041f011),(63657,0x10d4b41d000818081f011),(9943,0x1c2a420010041f001),(8456,0x2c21801810041f00b),(5907,0xd88004014061f00b),(42207,0x17e800010043d01f),(43775,0x395d000000000001c0a1f000),(6657,0x29c003ec02014041f007),(50230,0x3440582800814041f011),(26055,0x11414c00810041f011),(20828,0x17e1c10010041f001),(35961,0xb000026568fa6c000020101f013),(55727,0x200369c02810041f003),(13892,0x2070380e003014041f001),(50321,0xb0007d002b000018061f000),(37477,0x125980a0002014041f007),(54439,0x3f0128c5004018061f005),(16354,0xea05016010014041f005),(2275,0x7017894810014041f001),(14410,0x1400381a2802814041f005),(23294,0x3600099000b000018081f000),(20494,0x924007aca8003814041f003),(27424,0x20a0a2507c1200130010024071f001),(12909,0x59a0005010014041f001),(9695,0x32548642994000020071f000),(16841,0x1c143ebc00010041f013),(38449,0x3c0b002e0002814041f001),(4994,0x19480c0001014041f00d),(42968,0x680013d0001a2800101c061f00d),(36753,0x38055e80b000014041f000),(32058,0x139800a000018041f000),(26296,0x3a1480000107182490008028121f005),(61871,0x3490000a3002014041f007),(23542,0x126800144810014041f001),(56371,0xc3463c00000000000820071f00b),(35229,0x1202ec000008014041f005),(59107,0x100064000000014041f000),(2095,0x2a000004b0000181c061f001),(26265,0x17c340000810041f00b),(19923,0x2c0000c00001014041f007),(15534,0x1402c0022008018041f005),(19641,0x5700114010014041f001),(2580,0x5382e82800814041f00d),(26428,0x2088b9000338f4000020071f000),(28398,0x1533536001014061300d),(5333,0xb40231040014041f001),(35341,0x26b300005001014041f007),(607,0x1a003000b810014041f005),(17614,0x12044000000814041f00b),(34858,0xf0f2c7400000000824121f00b),(41894,0x2e8c0000401c061f003),(42838,0xb82c00000014041f000),(13313,0x19c01883402ec000020071f000),(50567,0x32000e8208db8008020071f005),(7871,0x3408c808014041f005),(25397,0x1bc390b50000020071f000),(19022,0x1470000001814041f005),(13582,0x2c0000133002014041f005),(10861,0x1a4019036f8000020071f000),(42307,0xa00c0024a9002814041f003),(22515,0x183e83410010041f001),(28969,0x1713fc004018061f005),(56174,0x1c00171c00810041f011),(13731,0xe0001a7000814041f011),(52905,0x4400000054400001c061f000),(54519,0x4c400002a20000001c061f000),(30361,0x200001c66800014041f013),(9304,0x5800005111020014041f001),(64935,0x7a805cb802810041f003),(27753,0x3f0252c0000000018081f000),(50260,0x1400001229de000014041f000),(48142,0x16b8000c3b700ec3b000000382313000)]
private def state232 : State := follow initial [31,43,61,79,127,157,271,313,541,5503,8191]
private def pick232 (s : State) : Option Offer := wordPick s 32749 [(16487,0xc0a000528040140411007),(23640,0x3e0c0024020140611007),(20989,0x10ee16040100413005),(24663,0x16b815402010041f007),(6117,0x274002401810041f005),(18463,0x3dbb80024001818061f005),(23937,0x40e073810014041f001),(24756,0xc98cc04014041f005),(16158,0x766002bf900001c071f000),(2223,0x17b43400010041f013),(6284,0x7001100000014041f013),(4610,0x1c0003403010014041f001),(2287,0x23161e0802000001c061f000),(18589,0x52a0bfc414594997464491519100000034221f000),(8767,0x980d12c4048140613001),(8224,0x215000a000140613000),(22183,0xc09000000140413011),(26275,0xe6a1b5800000000200713000),(7566,0x1a40018100140413001),(10717,0x21dc28040100413005),(12052,0x3d680a0088140613001),(24638,0x320001000008014041f001),(17653,0x1f7000a00000014041f000),(11061,0x7802cb83802810041f003),(15769,0x321d80000890000000020071f000),(12483,0x6000034c13000014041f000),(5975,0x98017000000140613000),(30861,0x2402c600d8000140613000),(1034,0x471a4200720000200713000),(25293,0x3433c0018100811007),(19803,0x603c532ef10050180713001),(11520,0x1939535000014041f013),(6504,0x1d42aec02810041f003),(11695,0x3f00600000814041f00b),(19166,0x60022c3b52080014041f001),(28064,0x12004d40040014041f001),(14738,0x153880007a34800020020101f001),(1118,0x1c0075a0000014041f000),(2284,0x10280ad925f64006018081f003),(23019,0x680485c06786f000001c0a1f000),(1083,0x200000e03802814041f003),(17762,0xc00014000100413011),(22190,0x2401dfc000100413000),(15102,0x2600000a00000140413011),(15863,0x178001658000180813011),(10761,0x264080100413001),(16673,0x880a00300c000014041f000),(19184,0x333730200100413001),(21589,0x220153a20060180613003),(18261,0x282801010041300d),(25719,0x3c0e002000020180611007),(31259,0x2c1980020100411007),(5570,0x28010000000140413011),(24762,0x7002e000000140413000),(14069,0x2200400000000140413011),(7207,0x5b0002c15125000001c0a13000),(4100,0x380cc73490000180611000)]
private def state233 : State := follow initial [31,43,61,79,127,157,271,313]
private def pick233 (s : State) : Option Offer := wordPick s 32749 [(19740,0x5c0222a09002018060d005),(17923,0x3aa4001c100140411005),(23030,0xb2acb0000100413011),(24302,0x1da02240a0100413001),(6427,0x12012030100413003),(10637,0xee801038000180611000),(4035,0xf8800010140411009),(10240,0x1f8022a000008240b11007),(16169,0x1b78016a8000000281313011),(31682,0xb000010140411007),(10200,0x311238000014041100d),(19325,0x57558000100413011),(29342,0xa998052800014041f000),(8419,0xe00f4048100413001),(30,0x132fa000010041100d),(26545,0xb801c010180611007),(942,0x1f0000100140411001),(6123,0x34e46199400020241211007),(15739,0x1b50200c0411007),(8206,0x19000c530000140413000),(28247,0x3d3d00162400060180611001),(5884,0x4e8cc66b100580000240b11000),(24344,0x8908000010041100d),(25792,0x17ec40000b4000040201011003),(13122,0x7bc4800002a4001024120d005),(24053,0x4004014040d003),(11997,0x361400080c040d007),(15213,0x2805b00a00000140411000),(7705,0x5000f00010040d000)]
private def state234 : State := follow initial [31,43,61]
private def pick234 (s : State) : Option Offer := wordPick s 4093 [(1587,0x180898e08014040d001),(3468,0x70d0800010040d007),(2485,0x401532a000814040d008),(2748,0x15c11802010040d005),(2964,0x3c00300000818060d005),(3448,0x19a000c00814060d005),(1199,0x12980000014041100d),(3186,0x5196400500001c061f000),(3631,0x6441cc0003f014020020071f001),(2078,0x46800000020140611005),(963,0x2c00016e0010014041f005),(265,0x2150010014041f001),(385,0x4e78048000000180611000),(3611,0x1a054002014040d005),(2603,0x1b402810040d002),(2915,0x25003002e80001c070d000),(2147,0x9000c01c01014040d005),(1658,0x160033a8000018060d000),(2284,0xa7048008014040d001),(3558,0x2160f8008014040d001),(1958,0x26641c10014040d001),(605,0x181418002810040d001),(440,0xe00100c040d005),(3571,0x6800400000140611000),(3330,0x4c600000126a0002030200d005),(1550,0xe000080c040d007),(764,0x11740000000000830220d007),(2592,0x1c00080c040d007),(3814,0xad04010040d003),(202,0x5002001014040d005),(3675,0x407b880001c070d000),(1783,0x300d32b801814040d001),(2997,0x121919804010040d003),(2431,0x38ab04c01014040d006),(2512,0x24734401814040d001),(2497,0x6b4500c500000020100d000),(4069,0x1540d1800014040d000)]
private def state235 : State := follow initial [31,43,67,79,103,127,157,2143,3967,5503,131071,517471,524287]
private def pick235 (s : State) : Option Offer := wordPick s 8191 [(5051,0xf502800004814041f001),(7173,0x10021000004818041f001),(4672,0x1d400da60026000002820101f005),(1588,0x65580a000001818061f001),(7735,0x14700bd400018061f000),(4846,0x12009ac00018081f000),(3440,0x280fe00010014041f001),(5792,0x3ad27d4a4c4000001002c131f003),(4950,0x7000081c01014041f007),(8101,0x170320325801818081f005),(4494,0x1ca01a01010041f011),(6989,0x3a0001aa7c54000020071f000),(668,0x1a800000002014041f009),(7833,0x14e0116422e000020071f000),(5582,0x1400ab800014041f000),(5158,0x1a0bc033074741c000020071f000),(5799,0xab87dd08f000000010240b1f009),(3173,0x1c90008014041f001),(6795,0x898c0d0002014041f003),(4363,0x265f448050000101c0a1f005),(1172,0x400d078008014041f001),(5279,0x3940d8002014041f003)]
private def state236 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,16381,126943,524287,638047,1048573]
private def pick236 (s : State) : Option Offer := wordPick s 4093 [(940,0x6400b83004014041f00b),(3357,0xc00e63008814041f005),(3564,0x5c10e5001014041f013)]
private def state237 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,16381,131071,517471]
private def pick237 (s : State) : Option Offer := wordPick s 4093 [(2924,0x388040000001814041f007),(2503,0x3036630128020014041f003),(997,0x76806000001810041f00b),(3336,0x5a9f560310058020020071f003),(326,0x419c069e8c80040200a1f00b),(2356,0x76d801a1800901c061f001),(758,0x41cc70106587968c6400004038221f00b),(269,0x2c008ad6020814043d003),(1063,0x80000e8000010014041f005),(2012,0x6400380e0004014041f00b),(3139,0x6000380e0004014041f00b),(2440,0x190780ae0000014041f000),(2094,0x9a008401aa010014041f005),(3144,0x3200180b65e802bec20020024121f001),(2074,0x263000000005014041f005),(1147,0x220602a00004014041f005),(179,0x178014266440000000020101f000),(3709,0x5dc000001014041f009),(2717,0x12490d7c909c2383d000002c131f000),(2690,0x5a9448764240000000240b1f000)]
private def state238 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,16381,131071,524287]
private def pick238 (s : State) : Option Offer := wordPick s 65521 [(20441,0xa0500f5012009014041f003),(52649,0x16e528005001814041f007),(28823,0x5267d2e2407a290cc0010828121f001),(10235,0x2a02800b3004014041f009),(41933,0xc4c5945001818061f00b),(13260,0x31555400010043d01f),(52150,0xa09c010001814043d00d),(37028,0x1131ce7000014043d000),(50726,0x240014092802014041f009),(29616,0x1113810014041f003),(14473,0x300001010041f013),(28167,0x980254c880000000181c061f007),(19369,0x310eee800010020101f003),(36072,0x3884c22700000000301c061f003),(31334,0x38b0000c0010014041f005),(20815,0x6b800e868e8cc3080008020071f00b),(21183,0x8749e8001014041f013),(44302,0x283b4f5802010041f011),(58411,0x1800620273d013800101c101f013),(28536,0x2f24a404c00d800181c071f00b),(42298,0x461c0fe56000020024101f003),(56164,0x3006f353806010041f005),(23230,0x1d03c15a802814061f005),(51517,0x1c800002e800000801c101f005),(22236,0x4c0000220004018061f005),(8030,0x18032378802014081f011),(18485,0xc0001310008014041f005),(61054,0x27001dffe0e00001c071f000),(21163,0x344e40001040104003020101f003),(64528,0x750000000014041f000),(29430,0x63fce00001014041f009),(28822,0x1be109df400020020071f003),(42100,0x27400e2c800004020071f005),(11332,0xbb58b6e1988908020020071f001),(64844,0x32d5c4b8003818081f003),(27631,0x4400007b8011aa800006020101f005),(61536,0x4900000065a00201c061f00b),(1272,0x3401ec0001010041f011),(25938,0xc000014800010018061f005),(24130,0x10003400001014061f00b),(12502,0x1a000100002014041f00b),(8470,0x7044e9008814043d003),(12034,0x48108000014043d01f),(41054,0x24000210004014041f009),(32928,0xc815dc300320000018061f000),(25844,0x5368c00001014041f009),(4387,0x3c33834002010041f005),(60559,0x314db30000001814041f007),(30582,0x32ac2c002010041f005),(44442,0x1a000ac0b80002018061f005),(61484,0xe00017715c010014041f009),(25053,0x260044d3003014041f007),(42355,0x3801e30129002814041f009),(7879,0x279300003110000201c061f005),(31002,0x1208800f0010014041f001),(55109,0x100001d2808014041f003),(39897,0xa800000208001018041f00b),(29011,0x480ae000050000001c061f000),(62734,0xa0980123968006014041f007),(21376,0x181b30108000014041f000),(29134,0xab0b646b2c000018061f000)]
private def state239 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,16381]
private def pick239 (s : State) : Option Offer := wordPick s 32749 [(9364,0x3d65e23a60050180a13005),(2813,0x1c25c2a810010041f003),(13159,0x59b540820020018061f001),(19077,0x10a3c000001814041f00b),(19524,0x4005204e0002018061f007),(4882,0x5fd5c840010041f001),(4373,0x11372000010041f000),(25592,0x78ab0008014041f007),(26370,0x21120004014041f00b),(4485,0x15058004008014041f007),(227,0x7c005808014041f005),(30504,0x31667a803014041f007),(14571,0x305b43b2802810041f007),(30005,0x1c39da400010041f000),(14317,0x1a67b800010041f013),(15183,0xe8002401d4d0006018061f001),(28183,0x2641837400010041f000)]
private def state240 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,26161,52321,126943]
private def pick240 (s : State) : Option Offer := wordPick s 16381 [(4460,0xbf10000010041f013),(4294,0xaa80000020014041f005),(7469,0x165100010014041f001),(11533,0x3810804002014041f00b),(8452,0x980050004014043d009),(7610,0x1d4647249000020024103d001),(6055,0x701d20004014043d007),(8094,0x2830631800014041f000),(4027,0x54ca000002014041f009),(7121,0x600c00004014041f009),(11817,0x6032501802014041f00b),(1343,0x36c00000814061f013),(15175,0x988c00000001c063d01f),(11013,0x44a002002014041f005),(5978,0x8000702c04014041f003),(8366,0xa010008018061f001),(10938,0x7a28c180000c00001c061f000),(6869,0x100554000001814041f009),(5230,0x3c1290010014041f001),(16143,0xf01800010041f000),(10599,0x504402814041f001),(5411,0xcc800014043d01f),(16053,0x3c0013280224400301c0a1f001),(6066,0x2802d20008018041f001),(2291,0xa016b03400014043d000),(14175,0x1800fb16580000018081f000)]
private def state241 : State := follow initial [31,43,67,79,103,127,157,2143,3967,8191,26161,52321,131071,262111,524221,524287]
private def pick241 (s : State) : Option Offer := wordPick s 16381 [(13198,0x383d000000001814041f009),(6516,0x322e828e770002800008020071f005),(6662,0x6a0014580180000001c061f000),(11184,0x27920018a800000201c061f007),(13359,0x120802600010014041f001),(8126,0xa840000000002018041f009),(8747,0x190000d3001814041f005),(15750,0x2400000b0000814061f013),(11050,0x14000083808014041f003),(12285,0x3600003001010041f011),(9029,0x17000026010018061f005),(13042,0x840400000004018043d007),(14595,0xb015000023010018061f005),(12250,0xed80000000814061f013),(1495,0x380a00c00000014041f000)]
private def state242 : State := follow initial [31,43,67,79,103,127,157,2143,3967]
private def pick242 (s : State) : Option Offer := wordPick s 262139 [(144445,0xb41200810041300b),(182863,0x11572000010041f013),(149670,0xf0b0b00010041f013),(124097,0xda024008014041f005),(49658,0x2c4d87c677ac26200000000003c231f000),(72933,0x2501835170d006018081f001),(85598,0x262f25400010041f013),(63077,0xab8a601400014041f000),(155663,0xa392502800014041f000),(93287,0x11012058b00001c081f000),(69411,0x8956a02c00014041f013),(246104,0x36e3cfb840010041f001),(201525,0x4022a5010014041f001),(18118,0x69b403001814041f003),(47525,0xc8404400001c061f000),(197983,0x109e1947010018061f001),(220043,0x617202805014041f001),(97162,0x1f60000d20010001020071f009),(188455,0x102800400008018041f001),(249029,0x3480029810014041f001),(170247,0x5ca031400014041f000),(251683,0x43fce54811010041f001),(46651,0x2804c8084002814041f003),(76953,0x16c00993a00000020101f000),(201147,0x2c21eaa000010041f000),(147255,0x80000280060140411001),(77616,0x6b40000c0413011),(116424,0x469326d4d64e000020101f013),(261399,0x9900094820014041f001),(117360,0x2ed5c21212008020071f001),(24334,0x282cd1ba0000008020071f001),(139493,0x1c3a03b804010041f005),(12130,0x1204c000008014041f005),(180353,0x3a070010014041f001),(137447,0x16000004b2200004020071f003),(196562,0x30048000814061f013),(45832,0xc000e1f5c0000000000024121f000),(12499,0xc2d8000001814041f009),(64538,0xd81e600001014041f005),(149757,0x2801648008014041f001),(131166,0x99c0068002014041f003),(249559,0x142a820013938000020071f000),(257587,0x22800180060100411001),(188373,0x540e2c58000401c0711005),(223750,0x100000080100413005),(73486,0x6899080000014041f013),(39504,0x16abfd400010041f013),(107523,0x88c4084003014041f001),(135250,0x3e4600000201c061f005),(93397,0x13398129040014041f001),(158003,0x5801a0e75c00002020071f005),(64661,0x169000004018041f005),(192183,0xcc00af50034f340000200b1f000),(72097,0x82ca900000814041f011),(227917,0x24076ede58080180a1f003),(200090,0xe160001010041f00b),(176118,0x22002c01014061f00b),(90427,0x7c090020014041f003),(14915,0x2896538027a78008020071f005),(128686,0x5180004f4f0004020101f009),(180121,0x400001180000001818041f009),(131549,0x27d25400000000a40000010280b1f005),(137096,0x6811840000003014041f001),(78616,0x1d4488121b65d18c0000000030201f000),(26336,0x1600aa0000100413000),(52020,0x240000000140413011),(78030,0xe071c00000180613000),(142223,0x3d9e0148900001c0711000)]
private def state243 : State := follow initial [31,43,67,79,103,127,157,2143,5023,8191,16381,26161]
private def pick243 (s : State) : Option Offer := wordPick s 65521 [(31234,0x3b0383820810041f001),(59157,0x200e80000010014041f009),(32775,0x88000814041f017),(55287,0x203a01c382468000020071f000),(53682,0x169101401814041f007),(41046,0x13812012000018061f013),(58317,0x930280a008014041f005),(61719,0x3e8141402810041f003),(48892,0xe9d204802814041f003),(10964,0x33130010014041f001),(6522,0xfd6004010041f005),(60693,0x184c2804800018061f000),(56393,0x2680015620000001c0a1f000),(25503,0xa80b000000014041f000),(42312,0x3601c1c000010041f000),(45169,0x33400e366066040018061f001),(25130,0x6c0731c07002814041f003),(37698,0x480008820014041f003),(5852,0xe00073800814061f013)]
private def state244 : State := follow initial [31,43,67,79,103,127,157,2143,5503,7873,8191,131071]
private def pick244 (s : State) : Option Offer := wordPick s 16381 [(778,0x10001080000014041f013),(8796,0x160006006001818041f001),(892,0x26246180004818041f001),(189,0x10a0004d8003892a001c40008028121f007),(11907,0x1c0e040c8a2ac002818061f001),(6226,0x150e2690bfc5fe00000004834201f001),(631,0x900037000c2400881c061f001),(9689,0x3aa5004814041f001),(93,0x275e20005400010020071f001),(8344,0x282e60010014041f001),(10997,0x1d8022c40000000024071f000),(12106,0x59c000008014041f001),(4277,0x9a4858b00001c061f000),(5201,0x1803c000020014041f001),(13446,0x28029dc04010041f005),(5067,0x1459000c6002014041f00b),(4907,0xc300108004014041f005),(129,0x150a0c1801001c061f003),(9343,0x166c6020014041f001),(15031,0xb80120000814081f013),(8139,0x2415a802014041f00b),(10810,0x34a3a6a91000018081f013),(11328,0x20c3822c002814041f003),(2655,0x2c00018003010041f003),(11462,0xba1c11010014041f005),(4736,0x4801363006004814041f003),(9371,0x1be000c03002014041f00b),(14819,0x44000014041f000),(3038,0x280be501f000018061f000),(11123,0xc81064214a003014041f001),(2351,0x136001680025128000024101f000),(12982,0x5022000000014041f013),(4715,0x1c5d08744000000000020101f000),(8386,0x602c02ad60000014041f000)]
private def state245 : State := follow initial [31,43,67,79,103,127,157,2143,5503,8191,13183,16381,253951,524287,1048573,32505727]
private def pick245 (s : State) : Option Offer := wordPick s 4093 [(1762,0x320b152d004814061f00b),(2654,0x1a0003473000014043d000),(3467,0x2872d000010043d01f),(196,0x1690000814061f013)]
private def state246 : State := follow initial [31,43,67,79,103,127,157,2143,5503,8191]
private def pick246 (s : State) : Option Offer := wordPick s 32749 [(25871,0x80001499aa4600301c0a11001),(28131,0x6000040100140611003),(12686,0x4800030000140413011),(1729,0xd80000000814041300b),(27583,0x2403445000500000200713000),(9307,0x4400000250030180811001),(25705,0xe00400ca003014041f001),(27102,0x2d0ad0000d001814041f007),(7613,0x2fe7c00008010041f005),(23064,0xf2060000008014041f005),(29145,0x339c802814081f007),(28057,0xad80c03004014041f00b),(29880,0x37207001c00001c061f000),(12719,0x2da9c1c08010041f005),(8566,0x10e0004014041f005),(7268,0x3e0ef2609800014081f000),(22841,0x8e9c052800014041f000),(10973,0x380984c000801c061f001),(7071,0x110032acc8d00000018061f000),(32128,0x400088000140413000),(20791,0x580060140411001),(17959,0x12132c0100200711001),(31280,0x50000140413011),(6749,0x120b9a000100613011),(14940,0x15802dc01a401a4001820101f001),(8776,0x150c4205800001c063d01f),(21825,0x12704126040014043d007),(25120,0x7b9d53009014043d003),(26694,0x123849362e002018063d017),(26809,0x7c1d53009014043d003),(6939,0xc95cb4004014043d011),(20642,0x3a07540e002014043d013),(14414,0x2920003c0002814043d001),(23145,0x840000d800014043d000),(26190,0x21a25f413000cb8eb100002830203d00d),(1001,0x3c019a8000010043d01f),(24383,0x16001297800014043d01f),(1243,0x5000421a5000014043d000),(26013,0x34c3aa000000038001020071f00b),(23482,0xcf00170040014041f003),(577,0x4002fb008810041f003),(5114,0x3800480ce800014061f000),(25555,0x5e0001c6a800000020071f000),(20821,0x2c00004042000000200a13000),(9023,0x1938000180611000)]
private def state247 : State := follow initial [31,43,67,79,103,127,157,2143]
private def pick247 (s : State) : Option Offer := wordPick s 4093 [(3554,0x10dd3800010041100d),(819,0x2c4030140411001),(1456,0x5dc0001400014041f000),(706,0x1e0016000100413011),(3609,0x11a000e00bc0000200713011),(3136,0x2c0000080100413005),(2495,0x1001840000000401c0713005),(3371,0x2e8e001c7802400001c0713000),(1582,0x2c00001e0000180613000),(1145,0x16000a5b800814061100b),(2872,0x17000a50000140413000),(3466,0xc0a0060140411001),(1308,0x12ab94048140411001),(3573,0x1000110100100413005),(2040,0x1600aa080100413005),(3273,0x1600aa0018100413005),(3276,0x1750000000140613000),(1398,0x3804252000020140411007)]
private def state248 : State := follow initial [31,43,67,79,103,127,157,3967,5023,5503,7933,8191,34303,524287,1015423]
private def pick248 (s : State) : Option Offer := wordPick s 32749 [(23067,0x6283c407805010041f001),(12680,0x1201a4d004814041f005),(16461,0x3d3ed008810041f007),(4639,0x142e4000010043d01f),(9467,0x8581144802014043d013),(13915,0x2100020a002814043d00d),(10632,0x2c8800000a30009024103d003),(32037,0x630193805014043d005),(7120,0x1600a1a00010043d01f),(4321,0x2b87e2800010043d000),(10617,0x154241c02810041f00b),(25603,0xa502cd8009014041f003),(4461,0x24001a4d004814041f005),(5613,0x396a02634c92c01081c101f007),(1552,0x3803ea8510080180a1f00b),(1360,0xe4800102acee3551440000030203d01f),(8335,0x80800000026934000824103d013),(25994,0x5ca49db893e0005824123d005),(30839,0x1a05c1aa001014043d019),(24923,0x140001800010043d01f),(30443,0x340004000014043d01f),(23328,0x5b6664004020121f00b),(32746,0x1769400010043d01f),(30586,0x63c9c8000014043d000),(10675,0x279a7e0020a800678000282c201f00b),(9260,0x13f680000002814041f003),(14263,0x3381300004014041f003)]
private def state249 : State := follow initial [31,43,67,79,103,127,157,3967,5023,5503,7933,8191,63463]
private def pick249 (s : State) : Option Offer := wordPick s 16381 [(12560,0x1fcc003e0a7c40100201213005),(11756,0xcc0254a9810014041f005),(8197,0x74094c172002818061f003),(2968,0xa4c0531800014041f000),(10403,0x206018c6000014041f013),(8507,0x141f60180000014041f013),(962,0x70001700000002001c061f001),(6051,0x3c03422800010041f000),(5496,0xb0003300007d0079080008020071f007),(2247,0x2c0034000000005014041f001),(15158,0x4e00b400700003800501c061f001),(10314,0x80000033000a1404001c061f001),(2825,0x880007010b000014041f000),(7075,0x28801001100000002001c061f001),(6462,0xd012000000004014041f005),(15461,0x85800740000c1800001c061f000),(4500,0x15e0000003401b4e70b36a8000802c131f005),(14919,0xc800000110002814041f005),(4149,0x30787ee800010041f013),(6489,0x131200ab3e01a010018061f009),(1230,0x60eed4022020018061f003),(1957,0x4a8686006010041f001),(14111,0x2d82000010041f000),(10888,0xb814903c000a014041f001),(4575,0x88001b4005101400301c061f003),(10063,0x160004a520aa4001018061f013),(12430,0xdc002e30c000818061f013),(13025,0x1202520040014041f001),(6987,0xf1405e030c00000018081f000),(15851,0x2e0382008000001814041f007),(5670,0x558019003c003c0000020071f000),(300,0x140018025050c1c00001c061f000),(5425,0x1800592049ce000014041f000),(13902,0x2d4140018100413005),(11958,0x30300200100613001),(8209,0x2c000000028100413005)]
private def state250 : State := follow initial [31,43,67,79,103,127,157,3967,5023,5503,7933,8191]
private def pick250 (s : State) : Option Offer := wordPick s 16381 [(13911,0x2200010c40000140413011),(10503,0x46006c31a0c00801c061f007),(10116,0xd030ad8800014041f000),(14925,0x280401d13b20040018061f001),(6558,0x4b898480118f049c80050200a1f001),(10887,0x1e0695f3000014041f000),(16060,0x182595a420010041f005),(15418,0x2800160048b1200181c081f007),(6671,0x48120008014041f007),(10748,0x266014c03005014041f001),(5461,0x23001e0078f00801c061f001),(10535,0x12c000080100413005),(12971,0x9b4e03800014041f013),(14374,0xc080031b1ce0001ce00000030201f013),(1030,0x108080480001c00001c061f000),(3939,0x1b5316480001a758f170000000051e80000003c231f000),(138,0x308000a00004014041f005),(3144,0xa7b13800c40000000020071f000),(3670,0xf9207002a02a004018061f007),(6815,0x4cc00340d004014041f007),(3439,0x6000704411010014041f001),(11112,0x310e9c07c100448000020071f000),(10596,0x17400e28400840000201213000),(15595,0x1a920000000818061300b),(14684,0x7d440000080140613005),(3722,0x35de00000014041f013),(6687,0xe987b40000000020071f013),(12787,0x78005f0000008014041f005),(9589,0x9e180002de137125a0000000000000002038221f007),(8366,0x680868000002014041f007),(2866,0x998005cc00010014041f001),(1101,0x2801340000002001c061f001),(6577,0x1001eb4000002018081f005),(15331,0x5448000000014041f013),(14917,0xd010d00000004014041f007),(12859,0x3000b994c6020014041f001),(5963,0x28144a10c004014041f005),(10881,0x1fa00f531c00c90001824121f003),(6163,0x880a8a0000000014041f000),(7284,0x12c00040100413005),(10974,0x278028c000000001c0713000),(8714,0x6040a03002e001018061300b),(12530,0x1ea003bd0100140813005),(7759,0x500300000018100413005),(882,0x2c01c00000100413000)]
private def state251 : State := follow initial [31,43,67,79,103,127,157,3967,5023]
private def pick251 (s : State) : Option Offer := wordPick s 4093 [(2345,0x9b2400014041100d),(200,0x40007040030140411001),(708,0x7000c60008140611009),(1346,0x2690000008140411009),(3539,0xa80006fadbc602001c0711001),(2623,0xe0025ad0008140611009),(1127,0x2660000d0340000014041f000),(350,0x1a0a801b00000140611000),(3200,0x75610d600301c0a11001),(3085,0x1b00003000010041f013),(2928,0x20300000010018041f005),(2771,0x2f88000005e040018081f001),(1947,0x1600480000000818041f009),(1973,0x108048a7800e800000000200a1f000),(634,0xcfc00078000140713000),(3368,0x183b740200100411001),(3573,0x4811300100140411001),(1661,0x901c1200060140411001),(2133,0xb0140000010140411009),(1831,0x2b54009c00000000200711000),(197,0x26c0034dde4bc000000200711000)]
private def state252 : State := follow initial [31,43]
private def pick252 (s : State) : Option Offer := wordPick s 4093 [(2346,0x320503004014040d001),(4045,0x2ee2e0100c040d007),(1955,0x1d1340010014060d001),(3213,0xc791c00014041100d),(3786,0x1833330200100411001),(796,0x4016d88100140411001),(3071,0x380330030100411001),(2972,0xa004c0000018140411001),(1330,0x80298080050140411001),(3630,0x4a02200120000180611000),(1619,0x32001d0940010140411007),(3190,0x2c031e2700000140411000),(1213,0x8000810040d007),(3967,0x1bfe100100411001),(296,0x5a01a74600000180611000),(1373,0x154005c5a65080000201011000),(383,0x880152a00881c100d001),(248,0xe0000024010140411007),(2863,0x2c001e2700000140411000),(1901,0x2d010c02d00481c100d001),(2565,0x348e00014060d000),(3158,0x349001200014040d000),(1748,0xc800641800014040d000),(3454,0x19001e00014040d007),(707,0xc005804014040d001),(488,0x42016017e800018060d000)]
private def state253 : State := follow initial [31,61,67,79,103,127,157,313,487,823,2143,2503,8191,15583,16381,20023,131071,144847,160183,524287,1048573]
private def pick253 (s : State) : Option Offer := wordPick s 4093 [(208,0x701000000014008018041f009),(814,0x16c02810010041f007),(2600,0x5b4001544020018061f007),(3947,0x680004001d000014043d01f),(424,0x4c00030028a004818043d009),(3860,0x2a00000600618004818043d009),(3778,0x54e039c0000014043d000),(4042,0x280015605008014041f007),(3109,0x7dc03a000740008018061f009),(2928,0x4a012001334010018061f007),(106,0x1b380ee001014061f013),(2781,0x22090000f8f005000201c061f00b),(4065,0xe006408020014041f003),(2823,0xd80dc3436a69d400201c071f009),(285,0x4201280f012001818061f00b),(3072,0xa004414000014043d01f),(2068,0x140907809000814043d019),(3613,0x600a00084028000818043d019),(2971,0x1f1420010041f001),(3972,0x2407001014061f00b),(607,0x2407001014061f00b)]
private def pick254 (s : State) : Option Offer := wordPick s 32749 [(1813,0x52e840100407002),(26249,0x4001400814040d003),(970,0x680481010040d005),(10014,0x440028100413003),(30572,0x11b800a1200118000302c2213003),(18654,0x280300c000140413011),(20590,0x2c00020100413005),(5047,0xda80000014041f013),(22787,0xa98e000002014041f007),(2763,0x7d2000002014041f007),(13517,0x740010924804018081f001),(9556,0x1e1340008010041f001),(17556,0x4a854cc945a0b4000002c131f000),(26784,0x680040100613001),(23592,0x4816050080140613005),(23783,0xc8009280028140613003),(17546,0x8a002100000040201213001),(15523,0x2e82010040d005),(29152,0x603000810040d007),(7873,0x76c5d01810040d001),(4298,0x5037801014040d003),(23967,0x2d00332c00018080d000),(13825,0x300280000014040d007),(15768,0x220070000018040d007),(4847,0xf218004010040d001),(7752,0x185b0010014040d001),(2950,0x18011ec04010040d003),(28443,0x580070002014040d003),(15517,0xe000200c040d003),(3075,0x1620000000100180411001),(558,0x2e1400170170000180613011),(7420,0xa180a02da0000014041f000),(12205,0x36c01e4000010041f000),(7050,0x2800800c0413003),(6383,0x220301600000014041f013),(1858,0xe06400020014041f003),(15116,0x14856193800480000200a1f000),(3748,0x34258b0e8cf01d400001c1213000),(6057,0x8400000000000180411000),(3881,0x30c000000c040d000),(4424,0x400b42001014040d005),(20078,0x11804000000018040d000),(8056,0x142b0000014040d007),(7893,0x1cc45cb0ac0000000030200d000),(4210,0x58ad00000014040d000),(18922,0xc0700010100407003),(16775,0x1c0440000140607000),(12461,0x271f020140607002),(23224,0x5b7000100407000)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state127,state73,state209,state214,state96,state74,state211,state51] := by
  have checked51 : impossible state51 := replay [] True.intro pick51 state51 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state65] ⟨checked65,True.intro⟩ pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state64,state66,state67] ⟨checked64,checked66,checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state63,state68] ⟨checked63,checked68,True.intro⟩ pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [state70] ⟨checked70,True.intro⟩ pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state69,state71,state72] ⟨checked69,checked71,checked72,True.intro⟩ pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [] True.intro pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state105,state106] ⟨checked105,checked106,True.intro⟩ pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state107,state108] ⟨checked107,checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state109,state111,state112,state113] ⟨checked109,checked111,checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [state114] ⟨checked114,True.intro⟩ pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state116] ⟨checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state118,state119] ⟨checked118,checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state120] ⟨checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state123] ⟨checked123,True.intro⟩ pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state122,state124] ⟨checked122,checked124,True.intro⟩ pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [state104,state115,state117,state121,state125,state126] ⟨checked104,checked115,checked117,checked121,checked125,checked126,True.intro⟩ pick127 state127 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state205,state206] ⟨checked205,checked206,True.intro⟩ pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [] True.intro pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [state204,state207,state208] ⟨checked204,checked207,checked208,True.intro⟩ pick209 state209 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro pick212 state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state212] ⟨checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [state213] ⟨checked213,True.intro⟩ pick214 state214 (by decide +kernel)
  exact ⟨checked127,checked73,checked209,checked214,checked96,checked74,checked211,checked51,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state23,state247,state157,state203,state180,state0,state94] := by
  have checked0 : impossible state0 := replay [] True.intro pick0 state0 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state3] ⟨checked3,True.intro⟩ pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state4] ⟨checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state6] ⟨checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state7] ⟨checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state8] ⟨checked8,True.intro⟩ pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state14] ⟨checked14,True.intro⟩ pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state13,state15] ⟨checked13,checked15,True.intro⟩ pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [state16] ⟨checked16,True.intro⟩ pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro pick18 state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state11,state17,state18] ⟨checked11,checked17,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state20] ⟨checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state10,state19,state21] ⟨checked10,checked19,checked21,True.intro⟩ pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state2,state5,state22] ⟨checked2,checked5,checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro pick94 state94 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [state153] ⟨checked153,True.intro⟩ pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state152,state154,state155,state156] ⟨checked152,checked154,checked155,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ pick180 state180 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [state201] ⟨checked201,True.intro⟩ pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [] True.intro pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state236,state237,state238] ⟨checked236,checked237,checked238,True.intro⟩ pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [state235,state239,state240,state241] ⟨checked235,checked239,checked240,checked241,True.intro⟩ pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [] True.intro pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [] True.intro pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state245] ⟨checked245,True.intro⟩ pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state242,state243,state244,state246] ⟨checked242,checked243,checked244,checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  exact ⟨checked23,checked247,checked157,checked203,checked180,checked0,checked94,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state151,state178,state102,state159,state161,state103,state1] := by
  have checked1 : impossible state1 := replay [] True.intro pick1 state1 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [state98,state100,state101] ⟨checked98,checked100,checked101,True.intro⟩ pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state131] ⟨checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [state132] ⟨checked132,True.intro⟩ pick133 state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state133,state134,state135,state136] ⟨checked133,checked134,checked135,checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state138] ⟨checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [state137,state139] ⟨checked137,checked139,True.intro⟩ pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state130,state140] ⟨checked130,checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state129,state141,state142,state143] ⟨checked129,checked141,checked142,checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state144] ⟨checked144,True.intro⟩ pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state146] ⟨checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [state147,state148] ⟨checked147,checked148,True.intro⟩ pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state145,state149,state150] ⟨checked145,checked149,checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state158] ⟨checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [] True.intro pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state162,state163,state164] ⟨checked162,checked163,checked164,True.intro⟩ pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state165,state166] ⟨checked165,checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro pick169 state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro pick170 state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [state170] ⟨checked170,True.intro⟩ pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state171] ⟨checked171,True.intro⟩ pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state168,state169,state172,state174] ⟨checked168,checked169,checked172,checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state175] ⟨checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state167,state176,state177] ⟨checked167,checked176,checked177,True.intro⟩ pick178 state178 (by decide +kernel)
  exact ⟨checked151,checked178,checked102,checked159,checked161,checked103,checked1,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group3 : proofsFor [state233,state44,state30,state251,state62,state253,state182] := by
  have checked24 : impossible state24 := replay [] True.intro pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state24,state25] ⟨checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state26] ⟨checked26,True.intro⟩ pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state28] ⟨checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state27,state29] ⟨checked27,checked29,True.intro⟩ pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state31,state32] ⟨checked31,checked32,True.intro⟩ pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [state35,state36] ⟨checked35,checked36,True.intro⟩ pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state39] ⟨checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state41] ⟨checked41,True.intro⟩ pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state40,state42] ⟨checked40,checked42,True.intro⟩ pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state33,state34,state38,state43] ⟨checked33,checked34,checked38,checked43,True.intro⟩ pick44 state44 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state60] ⟨checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state61] ⟨checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked182 : impossible state182 := replay [] True.intro pick182 state182 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state216] ⟨checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro pick218 state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state217,state218] ⟨checked217,checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state221] ⟨checked221,True.intro⟩ pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state222,state223] ⟨checked222,checked223,True.intro⟩ pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state220,state224] ⟨checked220,checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state227] ⟨checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [] True.intro pick230 state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state229,state230,state231] ⟨checked229,checked230,checked231,True.intro⟩ pick232 state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state219,state225,state226,state228,state232] ⟨checked219,checked225,checked226,checked228,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked248 : impossible state248 := replay [] True.intro pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [] True.intro pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [state248,state249] ⟨checked248,checked249,True.intro⟩ pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state250] ⟨checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro pick253 state253 (by decide +kernel)
  exact ⟨checked233,checked44,checked30,checked251,checked62,checked253,checked182,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group4 : proofsFor [state200,state92,state58,state50,state128,state210,state183] := by
  have checked45 : impossible state45 := replay [] True.intro pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state46,state47,state48] ⟨checked46,checked47,checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state49] ⟨checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53,True.intro⟩ pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state52,state54,state56,state57] ⟨checked52,checked54,checked56,checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state78] ⟨checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state79] ⟨checked79,True.intro⟩ pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro pick81 state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state76,state77,state80,state81] ⟨checked76,checked77,checked80,checked81,True.intro⟩ pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state82] ⟨checked82,True.intro⟩ pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state85,state86] ⟨checked85,checked86,True.intro⟩ pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state88] ⟨checked88,True.intro⟩ pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state89,state90] ⟨checked89,checked90,True.intro⟩ pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state75,state83,state84,state87,state91] ⟨checked75,checked83,checked84,checked87,checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked128 : impossible state128 := replay [] True.intro pick128 state128 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [] True.intro pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state185] ⟨checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state190] ⟨checked190,True.intro⟩ pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [] True.intro pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [state187,state189,state191,state192] ⟨checked187,checked189,checked191,checked192,True.intro⟩ pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state194,state195] ⟨checked194,checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [] True.intro pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state193,state196,state197,state198] ⟨checked193,checked196,checked197,checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state184,state186,state199] ⟨checked184,checked186,checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro pick210 state210 (by decide +kernel)
  exact ⟨checked200,checked92,checked58,checked50,checked128,checked210,checked183,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked127 : impossible state127 := @group0.1
  have checked73 : impossible state73 := @group0.2.1
  have checked209 : impossible state209 := @group0.2.2.1
  have checked214 : impossible state214 := @group0.2.2.2.1
  have checked96 : impossible state96 := @group0.2.2.2.2.1
  have checked74 : impossible state74 := @group0.2.2.2.2.2.1
  have checked211 : impossible state211 := @group0.2.2.2.2.2.2.1
  have checked51 : impossible state51 := @group0.2.2.2.2.2.2.2.1
  have checked23 : impossible state23 := @group1.1
  have checked247 : impossible state247 := @group1.2.1
  have checked157 : impossible state157 := @group1.2.2.1
  have checked203 : impossible state203 := @group1.2.2.2.1
  have checked180 : impossible state180 := @group1.2.2.2.2.1
  have checked0 : impossible state0 := @group1.2.2.2.2.2.1
  have checked94 : impossible state94 := @group1.2.2.2.2.2.2.1
  have checked151 : impossible state151 := @group2.1
  have checked178 : impossible state178 := @group2.2.1
  have checked102 : impossible state102 := @group2.2.2.1
  have checked159 : impossible state159 := @group2.2.2.2.1
  have checked161 : impossible state161 := @group2.2.2.2.2.1
  have checked103 : impossible state103 := @group2.2.2.2.2.2.1
  have checked1 : impossible state1 := @group2.2.2.2.2.2.2.1
  have checked233 : impossible state233 := @group3.1
  have checked44 : impossible state44 := @group3.2.1
  have checked30 : impossible state30 := @group3.2.2.1
  have checked251 : impossible state251 := @group3.2.2.2.1
  have checked62 : impossible state62 := @group3.2.2.2.2.1
  have checked253 : impossible state253 := @group3.2.2.2.2.2.1
  have checked182 : impossible state182 := @group3.2.2.2.2.2.2.1
  have checked200 : impossible state200 := @group4.1
  have checked92 : impossible state92 := @group4.2.1
  have checked58 : impossible state58 := @group4.2.2.1
  have checked50 : impossible state50 := @group4.2.2.2.1
  have checked128 : impossible state128 := @group4.2.2.2.2.1
  have checked210 : impossible state210 := @group4.2.2.2.2.2.1
  have checked183 : impossible state183 := @group4.2.2.2.2.2.2.1
  have checked59 : impossible state59 := replay [state30,state44,state50,state51,state58] ⟨checked30,checked44,checked50,checked51,checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked93 : impossible state93 := replay [state62,state73,state74,state92] ⟨checked62,checked73,checked74,checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked97 : impossible state97 := replay [state0,state1,state23,state59,state93,state94,state96] ⟨checked0,checked1,checked23,checked59,checked93,checked94,checked96,True.intro⟩ pick97 state97 (by decide +kernel)
  have checked181 : impossible state181 := replay [state151,state157,state159,state161,state178,state180] ⟨checked151,checked157,checked159,checked161,checked178,checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked215 : impossible state215 := replay [state183,state200,state203,state209,state210,state211,state214] ⟨checked183,checked200,checked203,checked209,checked210,checked211,checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked234 : impossible state234 := replay [state127,state128,state181,state182,state215,state233] ⟨checked127,checked128,checked181,checked182,checked215,checked233,True.intro⟩ pick234 state234 (by decide +kernel)
  have checked252 : impossible state252 := replay [state234,state247,state251] ⟨checked234,checked247,checked251,True.intro⟩ pick252 state252 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state97,state102,state103,state252,state253] ⟨checked97,checked102,checked103,checked252,checked253,True.intro⟩ pick254 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

namespace OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

theorem product_gap {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : ({5,7,11,13,17,23,137,547} : Finset ℕ)⊆P)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    (2^256+1)*2188*(∏p∈P,(p+1))<2^256*4374*∏p∈P,p :=
  finish (@checkedInitial) pr fixed ledger strict

end OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H2 := by
  intro P pr core ledger strict close
  exact (not_lt_of_ge close) (OMA.SuppliersTB6_Y11_Y13_Y17SMWF.Search.product_gap pr core ledger strict)
