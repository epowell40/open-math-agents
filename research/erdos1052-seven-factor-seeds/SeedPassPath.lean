import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! Removing a distinguished prime and its successive users costs at most
(q+1)/(q-1) in the product of the unitary divisor ratios. -/

namespace OMA.SevenSeedPath
open Finset

def ratio (S : Finset ℕ) : ℚ := ∏p∈S, (((p:ℚ)+1)/p)

theorem ratio_nonneg (S : Finset ℕ) : 0≤ratio S :=
  Finset.prod_nonneg fun p _ => by positivity

private theorem step_bound {x y : ℕ} (hx : 3<x) (big : 2*x≤y+1) :
    (((x:ℚ)+1)/x)*(((y:ℚ)+1)/(y-1)) ≤ ((x:ℚ)+1)/(x-1) := by
  have xp : (0:ℚ)<x := by exact_mod_cast (by omega : 0<x)
  have xm : (0:ℚ)<(x:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<x))
  have ym : (0:ℚ)<(y:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<y))
  have le : 2*(x:ℚ)≤y+1 := by exact_mod_cast big
  field_simp
  nlinarith only [mul_nonneg (show 0≤(x:ℚ)+1 by positivity) (sub_nonneg.mpr le)]

theorem remove_path {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (single : ∀q∈P,∀u∈P,∀v∈P,q∣u+1 → q∣v+1 → u=v)
    (S : Finset ℕ) (sub : S⊆P) (x : ℕ) (mem : x∈S) :
    ∃R⊆S, x∉R ∧ (∀p∈S,p<x → p∈R) ∧
      (∀p∈S,p∉R → ¬p∣∏u∈R,(u+1)) ∧
      ratio S≤ratio R*(((x:ℚ)+1)/(x-1)) := by
  have xp := pr x (sub mem)
  have smaller : S.erase x⊆P := (erase_subset x S).trans sub
  have erase_eq := Finset.mul_prod_erase S (fun p : ℕ => ((p:ℚ)+1)/p) mem
  change (((x:ℚ)+1)/x)*ratio (S.erase x)=ratio S at erase_eq
  by_cases hit : x∣∏u∈S.erase x,(u+1)
  · obtain ⟨y,my,dv⟩ := (xp.1.prime.dvd_finsetProd_iff (fun u : ℕ => u+1)).mp hit
    have yp := pr y (smaller my)
    have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le xp.1
      (by omega) yp.1 (by omega) dv
    obtain ⟨R,rs,off,kept,unused,bound⟩ := remove_path pr single (S.erase x) smaller y my
    refine ⟨R,rs.trans (erase_subset x S),fun h => (mem_erase.mp (rs h)).1 rfl,?_,?_,?_⟩
    · intro p mp lt
      exact kept p (mem_erase.mpr ⟨by omega,mp⟩) (by omega)
    · intro p mp absent found
      by_cases eq : p=x
      · subst p
        obtain ⟨v,mv,div⟩ := (xp.1.prime.dvd_finsetProd_iff (fun u : ℕ => u+1)).mp found
        obtain rfl := single x (sub mem) y (smaller my) v (smaller (rs mv)) dv div
        exact off mv
      · exact unused p (mem_erase.mpr ⟨eq,mp⟩) absent found
    · rw [←erase_eq]
      calc
        _ ≤ (((x:ℚ)+1)/x)*(ratio R*(((y:ℚ)+1)/(y-1))) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
        _ = ratio R*((((x:ℚ)+1)/x)*(((y:ℚ)+1)/(y-1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (step_bound xp.2 twice) (ratio_nonneg R)
  · refine ⟨S.erase x,erase_subset x S,notMem_erase x S,?_,?_,?_⟩
    · intro p mp lt
      exact mem_erase.mpr ⟨by omega,mp⟩
    · intro p mp no
      have eq : p=x := by by_contra h; exact no (mem_erase.mpr ⟨h,mp⟩)
      simpa only [eq] using hit
    · rw [←erase_eq,mul_comm _ (ratio _)]
      apply mul_le_mul_of_nonneg_left _ (ratio_nonneg _)
      apply div_le_div_of_nonneg_left (by positivity) _ (by linarith)
      have gt : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
      linarith
termination_by S.card
decreasing_by exact card_erase_lt_of_mem mem

theorem remaining_ledger {P R : Finset ℕ} {q a : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (sub : R⊆P) (mem : q∈P) (off : q∉R)
    (cost : 3∣q+1) (unused : ∀p∈P,p∉R → ¬p∣∏u∈R,(u+1))
    (ledger : (∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) :
    (∏p∈R,(p+1))∣2^a*3^6*∏p∈R.erase 547,p := by
  let D := ∏p∈R,(p+1)
  have reo : R⊆P.erase q := by
    intro p mp
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ mp),sub mp⟩
  have both := Nat.mul_dvd_mul cost (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) reo)
  rw [Finset.mul_prod_erase P (fun p : ℕ => p+1) mem] at both
  have raw := both.trans ledger
  have re : (2:ℕ)^a*3^7*(∏p∈P.erase 547,p)=3*(2^a*3^6*(∏p∈P.erase 547,p)) := by ring
  rw [re] at raw
  have less : D∣2^a*3^6*∏p∈P.erase 547,p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) raw
  have nested := erase_subset_erase 547 sub
  let removed := (P.erase 547)\(R.erase 547)
  have cop : D.Coprime (∏p∈removed,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p mp
    obtain ⟨inP,notR⟩ := mem_sdiff.mp mp
    obtain ⟨ne,pp⟩ := mem_erase.mp inP
    exact ((pr p pp).1.coprime_iff_not_dvd.mpr (unused p pp (fun h => notR (mem_erase.mpr ⟨ne,h⟩)))).symm
  apply cop.dvd_of_dvd_mul_right
  have equal := prod_sdiff (f:=fun p : ℕ => p) nested
  change (∏p∈removed,p)*(∏p∈R.erase 547,p)=_ at equal
  rw [←equal] at less
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using less

private theorem ratio_compare {S : Finset ℕ} (pos : ∀p∈S,0<p) (a b : ℕ) :
    a*(∏p∈S,(p+1))<b*(∏p∈S,p) ↔ (a:ℚ)*ratio S<b := by
  have pv : (0:ℚ)<∏p∈S,(p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast pos p hp
  unfold ratio
  rw [Finset.prod_div_distrib,←mul_div_assoc,div_lt_iff₀ pv]
  have d : ((∏p∈S,(p+1):ℕ):ℚ)=∏p∈S,((p:ℚ)+1) := by push_cast; rfl
  have v : ((∏p∈S,p:ℕ):ℚ)=∏p∈S,(p:ℚ) := Nat.cast_prod _ _
  rw [←d,←v]
  exact_mod_cast Iff.rfl

theorem ratio_mono {R P : Finset ℕ} (sub : R⊆P) (pos : ∀p∈P,0<p) : ratio R≤ratio P := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => by positivity)
  intro p hp _
  have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
  exact (le_div_iff₀ pp).mpr (by linarith)

private theorem single_of_ledger {P : Finset ℕ} {a j : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (ledger : (∏p∈P,(p+1))∣2^a*3^j*∏p∈P.erase 547,p) :
    ∀q∈P,∀u∈P,∀v∈P,q∣u+1 → q∣v+1 → u=v := by
  let V := P.erase 547
  have vp (p : ℕ) (mp : p∈V) := pr p (mem_of_mem_erase mp)
  have sf : Squarefree (∏p∈V,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr ne d pd rd
      have one := (vp p hp).1.coprime_iff_not_dvd.mpr
        (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (vp p hp).1 (vp r hr).1).mp dv))
      have both := Nat.dvd_gcd pd rd
      rw [show Nat.gcd p r=1 from one] at both
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp both)
    · intro p hp
      exact (vp p hp).1.squarefree
  intro q mq u mu v mv du dv
  by_contra ne
  have ins : ({u,v} : Finset ℕ)⊆P := insert_subset mu (singleton_subset_iff.mpr mv)
  have part := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) ins
  rw [prod_pair ne] at part
  obtain ⟨pq,gt⟩ := pr q mq
  have c2 := pq.coprime_iff_not_dvd.mpr (fun h : q∣2 => (not_lt_of_ge
    (Nat.le_of_dvd (by decide) h)) (by omega))
  have c3 := pq.coprime_iff_not_dvd.mpr (fun h : q∣3 => (not_lt_of_ge
    (Nat.le_of_dvd (by decide) h)) gt)
  have cop : q.Coprime (2^a*3^j) := (c2.pow_right _).mul_right (c3.pow_right _)
  have used := ((Nat.mul_dvd_mul du dv).trans part).trans ledger
  have one := Nat.isUnit_iff.mp (sf q ((cop.mul_left cop).dvd_of_dvd_mul_left used))
  omega

/-- Size for an arbitrary distinguished prime that uses a factor of three.
Other successors are allowed to be divisible by that prime. -/
theorem large_seed_gap {T B q a : ℕ} {P : Finset ℕ} (tp : 0<T)
    (wide : 2*T*T+3*T≤B) (big : 2*T+2≤q) (above : 547<q)
    (six : ∀R : Finset ℕ, (∀p∈R,p.Prime ∧ 3<p) →
      ({5,7,23,137,547} : Finset ℕ)⊆R →
      (∃b : ℕ,(∏p∈R,(p+1))∣2^b*3^6*∏p∈R.erase 547,p) →
      2188*(∏p∈R,(p+1))<4374*∏p∈R,p →
      ((T+1)*2188)*(∏p∈R,(p+1))<(T*4374)*∏p∈R,p)
    (pr : ∀p∈P,p.Prime ∧ 3<p) (core : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (mq : q∈P) (cost : 3∣q+1)
    (ledger : (∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (below : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p) :
    ((B+1)*2188)*(∏p∈P,(p+1))<(B*4374)*∏p∈P,p := by
  obtain ⟨R,sub,off,keep,unused,loss⟩ :=
    remove_path pr (single_of_ledger pr ledger) P (Subset.rfl) q mq
  have remain : ({5,7,23,137,547} : Finset ℕ)⊆R := by
    intro p mp
    apply keep p (core mp)
    simp only [mem_insert,mem_singleton] at mp
    omega
  have posP (p : ℕ) (hp : p∈P) : 0<p := (pr p hp).1.pos
  have posR (p : ℕ) (hp : p∈R) := posP p (sub hp)
  have mono := ratio_mono sub posP
  have initial := (ratio_compare posP _ _).mp below
  have belowR := (ratio_compare posR 2188 4374).mpr (by norm_num at initial ⊢; linarith)
  have div := remaining_ledger pr sub mq off cost unused ledger
  have raw := six R (fun p hp => pr p (sub hp)) remain ⟨a,div⟩ belowR
  have small := (ratio_compare posR _ _).mp raw
  apply (ratio_compare posP _ _).mpr
  push_cast at small ⊢
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have twide : 2*(T:ℚ)*T+3*T≤B := by exact_mod_cast wide
  have bpos : (0:ℚ)<B := by nlinarith [sq_nonneg (T:ℚ)]
  have tb : (T:ℚ)≤B := by nlinarith [sq_nonneg (T:ℚ)]
  have qbig : 2*(T:ℚ)+2≤q := by exact_mod_cast big
  have qm : (0:ℚ)<(q:ℚ)-1 := by linarith
  have error : (T:ℚ)*((B:ℚ)+1)*(((q:ℚ)+1)/(q-1))≤(T+1)*B := by
    rw [←mul_div_assoc,div_le_iff₀ qm]
    nlinarith only [twide,mul_nonneg (sub_nonneg.mpr tb) (sub_nonneg.mpr qbig)]
  have rescale : (((B:ℚ)+1)*2188)*ratio P ≤ ((B+1)*2188)*(ratio R*(((q:ℚ)+1)/(q-1))) :=
    mul_le_mul_of_nonneg_left loss (by positivity)
  have scaled := mul_le_mul_of_nonneg_right error (mul_nonneg (by norm_num : (0:ℚ)≤2188) (ratio_nonneg R))
  have strict := mul_lt_mul_of_pos_right small bpos
  by_contra! opposite
  nlinarith only [scaled,strict,mul_le_mul_of_nonneg_left rescale tpos.le,
    mul_le_mul_of_nonneg_left opposite tpos.le]

def six69 : Prop := ∀ R : Finset ℕ, (∀p∈R,p.Prime ∧ 3<p) →
  ({5,7,23,137,547} : Finset ℕ)⊆R →
  (∃b : ℕ,(∏p∈R,(p+1))∣2^b*3^6*∏p∈R.erase 547,p) →
  2188*(∏p∈R,(p+1))<4374*∏p∈R,p →
  (2^69+1)*2188*(∏p∈R,(p+1))<2^69*4374*∏p∈R,p

/-- In a failure of the original seven-factor inequality, every large prime
whose successor spends a three is less than 2^70, provided the six-factor
inequality holds at 69. No Fermat property is used in this bound. -/
theorem cutoff (six : six69) {P : Finset ℕ} {q : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (core : ({5,7,23,137,547} : Finset ℕ)⊆P) (mq : q∈P) (three : q%3=2)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (below : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (near : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) : q<2^70 := by
  obtain ⟨a,div⟩ := ledger
  by_contra! hi
  have p := (pr q mq).1
  have ne0 : q≠2^70 := by
    intro eq
    have factor : 2∣q := eq ▸ (by decide : 2∣2^70)
    rcases (Nat.dvd_prime p).mp factor with bad|bad <;> omega
  have ne1 : q≠2^70+1 := by
    intro eq
    have factor : 5∣q := eq ▸ (by decide : 5∣2^70+1)
    rcases (Nat.dvd_prime p).mp factor with bad|bad <;> omega
  have plenty : 2*2^69+2≤q := by norm_num at hi ne0 ne1 ⊢; omega
  have outside : 547<q := by norm_num at hi; omega
  have consume : 3∣q+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact (not_lt_of_ge near) (large_seed_gap (T:=2^69) (B:=2^256) (by decide)
    (by decide) plenty outside six pr core mq consume div below)

theorem surviving_level (six : six69) {P : Finset ℕ} {q t k : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (core : ({5,7,23,137,547} : Finset ℕ)⊆P)
    (mq : q∈P) (three : q%3=2)
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (below : 2188*(∏p∈P,(p+1))<4374*∏p∈P,p)
    (near : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1))
    (form : q=k*2^(t+2)+1) (large : 2048<k) : t≤56 := by
  have cap := cutoff six pr core mq three ledger below near
  by_contra! high
  have two : (2:ℕ)^59≤2^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have mult := Nat.mul_le_mul (show 2049≤k by omega) two
  norm_num at mult cap
  omega

end OMA.SevenSeedPath
#print axioms OMA.SevenSeedPath.remove_path
#print axioms OMA.SevenSeedPath.large_seed_gap
#print axioms OMA.SevenSeedPath.cutoff
#print axioms OMA.SevenSeedPath.surviving_level
