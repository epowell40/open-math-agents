import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1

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

/- Small multipliers of the distinguished Fermat divisor in the seven-factor
gap of @nocluetoday (upstream #50413) can be exhaustively eliminated. The
finite modular screen uses exact squaring. For the surviving divisors, prime
factors of their successors either repeat or require eight factors of three.
All numerical facts below are checked by the Lean kernel. -/

namespace OMA.SeedCap49To56

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512
set_option Elab.async false
/- A prime divisor of the Fermat number at level t is one more than a
multiple of 2^(t+2). The finite screen checks small multipliers by modular
squaring. The remaining Fermat divisors contradict the successor ledger. -/

private def tower (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let u := tower q t; (u*u)%q

private theorem tower_eq (q t : ℕ) : tower q t=2^(2^t)%q := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    simp only [tower,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

private def cell (exceptions : List ℕ) (t k : ℕ) : Bool :=
  let q := k*2^(t+2)+1
  let factor := Nat.gcd q 384261327324253070792183691221959345
  decide (q%3≠2) || decide (2^258≤q) || decide (1<factor ∧ factor<q) ||
    decide ((tower q t+1)%q≠0) || exceptions.contains q

private theorem cell_sound {q t k : ℕ} (exceptions : List ℕ) (prime : q.Prime)
    (window : q<2^258) (residue : q%3=2) (form : q=k*2^(t+2)+1)
    (div : q∣2^(2^t)+1) (pass : cell exceptions t k = true) : q∈exceptions := by
  let factor := Nat.gcd q 384261327324253070792183691221959345
  have divides : factor∣q := Nat.gcd_dvd_left _ _
  have terminal := (Nat.dvd_prime prime).mp divides
  have good : ¬(1<factor ∧ factor<q) := by omega
  have modval : (tower q t+1)%q=0 := by
    rw [tower_eq,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd div
  unfold cell at pass
  rw [← form] at pass
  have alternatives : 2^258≤q ∨ q∈exceptions := by
    simpa [residue,good,modval,factor] using pass
  exact alternatives.resolve_left (not_le.mpr window)


private def portion (t residue start count : ℕ) : Bool :=
  (List.range count).all (fun j => cell [] t (3*(start+j)+residue))

private theorem use_portion {t residue start count j : ℕ}
    (checked : portion t residue start count=true) (le : start≤j) (lt : j<start+count) :
    cell [] t (3*j+residue)=true := by
  have pass := List.all_eq_true.mp checked (j-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(j-start)=j by omega] using pass

private theorem cap_multiplier {q k u top A : ℕ} (form : q=k*u+1) (small : q<A)
    (endPoint : A≤(top+1)*u+1) : k≤top := by
  by_contra! above
  have mul := Nat.mul_le_mul_right u (show top+1≤k by omega)
  omega

private theorem seed_mod {q k u : ℕ} (form : q=k*u+1) (res : q%3=2) :
    ((k%3)*(u%3)+1)%3=2 := by
  calc
    _ = (k*u+1)%3 := by simp [Nat.add_mod,Nat.mul_mod]
    _ = 2 := form ▸ res

private theorem division_data {k r first last top : ℕ} (km : k%3=r)
    (minK : 2048<k) (maxK : k≤top) (a : 3*(first-1)+r≤2048)
    (b : top<3*(last+1)+r) :
    ∃j, k=3*j+r ∧ first≤j ∧ j≤last := by
  refine ⟨k/3,?_,?_,?_⟩ <;> omega

private theorem residue1 {k : ℕ} (h : ((k%3)*1+1)%3=2) : k%3=1 := by omega
private theorem residue2 {k : ℕ} (h : ((k%3)*2+1)%3=2) : k%3=2 := by omega

private theorem area56x683 : portion 56 1 683 682=true := by decide +kernel

private theorem cover56 {j : ℕ} (start : 683≤j) (stop : j≤1364) : cell [] 56 (3*j+1)=true := by
  exact use_portion area56x683 (by omega) (by omega)

private theorem exclude56 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(56+2)+1) (div : q∣2^(2^56)+1) : False := by
  have linear : q=k*288230376151711744+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=4095) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*1+1)%3=2 at mm
  have m : k%3=1 := residue1 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=1364) m above top (by decide) (by decide)
  have ok := cover56 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area55x683 : portion 55 2 683 2047=true := by decide +kernel

private theorem cover55 {j : ℕ} (start : 683≤j) (stop : j≤2729) : cell [] 55 (3*j+2)=true := by
  exact use_portion area55x683 (by omega) (by omega)

private theorem exclude55 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(55+2)+1) (div : q∣2^(2^55)+1) : False := by
  have linear : q=k*144115188075855872+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=8191) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*2+1)%3=2 at mm
  have m : k%3=2 := residue2 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=2729) m above top (by decide) (by decide)
  have ok := cover55 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area54x683 : portion 54 1 683 2048=true := by decide +kernel

private theorem area54x2731 : portion 54 1 2731 2048=true := by decide +kernel

private theorem area54x4779 : portion 54 1 4779 682=true := by decide +kernel

private theorem cover54 {j : ℕ} (start : 683≤j) (stop : j≤5460) : cell [] 54 (3*j+1)=true := by
  by_cases h2731 : j<2731
  · exact use_portion area54x683 (by omega) (by omega)
  · by_cases h4779 : j<4779
    · exact use_portion area54x2731 (by omega) (by omega)
    · exact use_portion area54x4779 (by omega) (by omega)

private theorem exclude54 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(54+2)+1) (div : q∣2^(2^54)+1) : False := by
  have linear : q=k*72057594037927936+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=16383) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*1+1)%3=2 at mm
  have m : k%3=1 := residue1 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=5460) m above top (by decide) (by decide)
  have ok := cover54 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area53x683 : portion 53 2 683 2048=true := by decide +kernel

private theorem area53x2731 : portion 53 2 2731 2048=true := by decide +kernel

private theorem area53x4779 : portion 53 2 4779 2048=true := by decide +kernel

private theorem area53x6827 : portion 53 2 6827 2048=true := by decide +kernel

private theorem area53x8875 : portion 53 2 8875 2047=true := by decide +kernel

private theorem cover53 {j : ℕ} (start : 683≤j) (stop : j≤10921) : cell [] 53 (3*j+2)=true := by
  by_cases h4779 : j<4779
  · by_cases h2731 : j<2731
    · exact use_portion area53x683 (by omega) (by omega)
    · exact use_portion area53x2731 (by omega) (by omega)
  · by_cases h6827 : j<6827
    · exact use_portion area53x4779 (by omega) (by omega)
    · by_cases h8875 : j<8875
      · exact use_portion area53x6827 (by omega) (by omega)
      · exact use_portion area53x8875 (by omega) (by omega)

private theorem exclude53 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(53+2)+1) (div : q∣2^(2^53)+1) : False := by
  have linear : q=k*36028797018963968+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=32767) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*2+1)%3=2 at mm
  have m : k%3=2 := residue2 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=10921) m above top (by decide) (by decide)
  have ok := cover53 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area52x683 : portion 52 1 683 2048=true := by decide +kernel

private theorem area52x2731 : portion 52 1 2731 2048=true := by decide +kernel

private theorem area52x4779 : portion 52 1 4779 2048=true := by decide +kernel

private theorem area52x6827 : portion 52 1 6827 2048=true := by decide +kernel

private theorem area52x8875 : portion 52 1 8875 2048=true := by decide +kernel

private theorem area52x10923 : portion 52 1 10923 2048=true := by decide +kernel

private theorem area52x12971 : portion 52 1 12971 2048=true := by decide +kernel

private theorem area52x15019 : portion 52 1 15019 2048=true := by decide +kernel

private theorem area52x17067 : portion 52 1 17067 2048=true := by decide +kernel

private theorem area52x19115 : portion 52 1 19115 2048=true := by decide +kernel

private theorem area52x21163 : portion 52 1 21163 682=true := by decide +kernel

private theorem cover52 {j : ℕ} (start : 683≤j) (stop : j≤21844) : cell [] 52 (3*j+1)=true := by
  by_cases h10923 : j<10923
  · by_cases h4779 : j<4779
    · by_cases h2731 : j<2731
      · exact use_portion area52x683 (by omega) (by omega)
      · exact use_portion area52x2731 (by omega) (by omega)
    · by_cases h6827 : j<6827
      · exact use_portion area52x4779 (by omega) (by omega)
      · by_cases h8875 : j<8875
        · exact use_portion area52x6827 (by omega) (by omega)
        · exact use_portion area52x8875 (by omega) (by omega)
  · by_cases h17067 : j<17067
    · by_cases h12971 : j<12971
      · exact use_portion area52x10923 (by omega) (by omega)
      · by_cases h15019 : j<15019
        · exact use_portion area52x12971 (by omega) (by omega)
        · exact use_portion area52x15019 (by omega) (by omega)
    · by_cases h19115 : j<19115
      · exact use_portion area52x17067 (by omega) (by omega)
      · by_cases h21163 : j<21163
        · exact use_portion area52x19115 (by omega) (by omega)
        · exact use_portion area52x21163 (by omega) (by omega)

private theorem exclude52 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(52+2)+1) (div : q∣2^(2^52)+1) : False := by
  have linear : q=k*18014398509481984+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=65535) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*1+1)%3=2 at mm
  have m : k%3=1 := residue1 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=21844) m above top (by decide) (by decide)
  have ok := cover52 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area51x683 : portion 51 2 683 2048=true := by decide +kernel

private theorem area51x2731 : portion 51 2 2731 2048=true := by decide +kernel

private theorem area51x4779 : portion 51 2 4779 2048=true := by decide +kernel

private theorem area51x6827 : portion 51 2 6827 2048=true := by decide +kernel

private theorem area51x8875 : portion 51 2 8875 2048=true := by decide +kernel

private theorem area51x10923 : portion 51 2 10923 2048=true := by decide +kernel

private theorem area51x12971 : portion 51 2 12971 2048=true := by decide +kernel

private theorem area51x15019 : portion 51 2 15019 2048=true := by decide +kernel

private theorem area51x17067 : portion 51 2 17067 2048=true := by decide +kernel

private theorem area51x19115 : portion 51 2 19115 2048=true := by decide +kernel

private theorem area51x21163 : portion 51 2 21163 2048=true := by decide +kernel

private theorem area51x23211 : portion 51 2 23211 2048=true := by decide +kernel

private theorem area51x25259 : portion 51 2 25259 2048=true := by decide +kernel

private theorem area51x27307 : portion 51 2 27307 2048=true := by decide +kernel

private theorem area51x29355 : portion 51 2 29355 2048=true := by decide +kernel

private theorem area51x31403 : portion 51 2 31403 2048=true := by decide +kernel

private theorem area51x33451 : portion 51 2 33451 2048=true := by decide +kernel

private theorem area51x35499 : portion 51 2 35499 2048=true := by decide +kernel

private theorem area51x37547 : portion 51 2 37547 2048=true := by decide +kernel

private theorem area51x39595 : portion 51 2 39595 2048=true := by decide +kernel

private theorem area51x41643 : portion 51 2 41643 2047=true := by decide +kernel

private theorem cover51 {j : ℕ} (start : 683≤j) (stop : j≤43689) : cell [] 51 (3*j+2)=true := by
  by_cases h21163 : j<21163
  · by_cases h10923 : j<10923
    · by_cases h4779 : j<4779
      · by_cases h2731 : j<2731
        · exact use_portion area51x683 (by omega) (by omega)
        · exact use_portion area51x2731 (by omega) (by omega)
      · by_cases h6827 : j<6827
        · exact use_portion area51x4779 (by omega) (by omega)
        · by_cases h8875 : j<8875
          · exact use_portion area51x6827 (by omega) (by omega)
          · exact use_portion area51x8875 (by omega) (by omega)
    · by_cases h15019 : j<15019
      · by_cases h12971 : j<12971
        · exact use_portion area51x10923 (by omega) (by omega)
        · exact use_portion area51x12971 (by omega) (by omega)
      · by_cases h17067 : j<17067
        · exact use_portion area51x15019 (by omega) (by omega)
        · by_cases h19115 : j<19115
          · exact use_portion area51x17067 (by omega) (by omega)
          · exact use_portion area51x19115 (by omega) (by omega)
  · by_cases h31403 : j<31403
    · by_cases h25259 : j<25259
      · by_cases h23211 : j<23211
        · exact use_portion area51x21163 (by omega) (by omega)
        · exact use_portion area51x23211 (by omega) (by omega)
      · by_cases h27307 : j<27307
        · exact use_portion area51x25259 (by omega) (by omega)
        · by_cases h29355 : j<29355
          · exact use_portion area51x27307 (by omega) (by omega)
          · exact use_portion area51x29355 (by omega) (by omega)
    · by_cases h37547 : j<37547
      · by_cases h33451 : j<33451
        · exact use_portion area51x31403 (by omega) (by omega)
        · by_cases h35499 : j<35499
          · exact use_portion area51x33451 (by omega) (by omega)
          · exact use_portion area51x35499 (by omega) (by omega)
      · by_cases h39595 : j<39595
        · exact use_portion area51x37547 (by omega) (by omega)
        · by_cases h41643 : j<41643
          · exact use_portion area51x39595 (by omega) (by omega)
          · exact use_portion area51x41643 (by omega) (by omega)

private theorem exclude51 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(51+2)+1) (div : q∣2^(2^51)+1) : False := by
  have linear : q=k*9007199254740992+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=131071) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*2+1)%3=2 at mm
  have m : k%3=2 := residue2 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=43689) m above top (by decide) (by decide)
  have ok := cover51 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area50x683 : portion 50 1 683 2048=true := by decide +kernel

private theorem area50x2731 : portion 50 1 2731 2048=true := by decide +kernel

private theorem area50x4779 : portion 50 1 4779 2048=true := by decide +kernel

private theorem area50x6827 : portion 50 1 6827 2048=true := by decide +kernel

private theorem area50x8875 : portion 50 1 8875 2048=true := by decide +kernel

private theorem area50x10923 : portion 50 1 10923 2048=true := by decide +kernel

private theorem area50x12971 : portion 50 1 12971 2048=true := by decide +kernel

private theorem area50x15019 : portion 50 1 15019 2048=true := by decide +kernel

private theorem area50x17067 : portion 50 1 17067 2048=true := by decide +kernel

private theorem area50x19115 : portion 50 1 19115 2048=true := by decide +kernel

private theorem area50x21163 : portion 50 1 21163 2048=true := by decide +kernel

private theorem area50x23211 : portion 50 1 23211 2048=true := by decide +kernel

private theorem area50x25259 : portion 50 1 25259 2048=true := by decide +kernel

private theorem area50x27307 : portion 50 1 27307 2048=true := by decide +kernel

private theorem area50x29355 : portion 50 1 29355 2048=true := by decide +kernel

private theorem area50x31403 : portion 50 1 31403 2048=true := by decide +kernel

private theorem area50x33451 : portion 50 1 33451 2048=true := by decide +kernel

private theorem area50x35499 : portion 50 1 35499 2048=true := by decide +kernel

private theorem area50x37547 : portion 50 1 37547 2048=true := by decide +kernel

private theorem area50x39595 : portion 50 1 39595 2048=true := by decide +kernel

private theorem area50x41643 : portion 50 1 41643 2048=true := by decide +kernel

private theorem area50x43691 : portion 50 1 43691 2048=true := by decide +kernel

private theorem area50x45739 : portion 50 1 45739 2048=true := by decide +kernel

private theorem area50x47787 : portion 50 1 47787 2048=true := by decide +kernel

private theorem area50x49835 : portion 50 1 49835 2048=true := by decide +kernel

private theorem area50x51883 : portion 50 1 51883 2048=true := by decide +kernel

private theorem area50x53931 : portion 50 1 53931 2048=true := by decide +kernel

private theorem area50x55979 : portion 50 1 55979 2048=true := by decide +kernel

private theorem area50x58027 : portion 50 1 58027 2048=true := by decide +kernel

private theorem area50x60075 : portion 50 1 60075 2048=true := by decide +kernel

private theorem area50x62123 : portion 50 1 62123 2048=true := by decide +kernel

private theorem area50x64171 : portion 50 1 64171 2048=true := by decide +kernel

private theorem area50x66219 : portion 50 1 66219 2048=true := by decide +kernel

private theorem area50x68267 : portion 50 1 68267 2048=true := by decide +kernel

private theorem area50x70315 : portion 50 1 70315 2048=true := by decide +kernel

private theorem area50x72363 : portion 50 1 72363 2048=true := by decide +kernel

private theorem area50x74411 : portion 50 1 74411 2048=true := by decide +kernel

private theorem area50x76459 : portion 50 1 76459 2048=true := by decide +kernel

private theorem area50x78507 : portion 50 1 78507 2048=true := by decide +kernel

private theorem area50x80555 : portion 50 1 80555 2048=true := by decide +kernel

private theorem area50x82603 : portion 50 1 82603 2048=true := by decide +kernel

private theorem area50x84651 : portion 50 1 84651 2048=true := by decide +kernel

private theorem area50x86699 : portion 50 1 86699 682=true := by decide +kernel

private theorem cover50 {j : ℕ} (start : 683≤j) (stop : j≤87380) : cell [] 50 (3*j+1)=true := by
  by_cases h43691 : j<43691
  · by_cases h21163 : j<21163
    · by_cases h10923 : j<10923
      · by_cases h4779 : j<4779
        · by_cases h2731 : j<2731
          · exact use_portion area50x683 (by omega) (by omega)
          · exact use_portion area50x2731 (by omega) (by omega)
        · by_cases h6827 : j<6827
          · exact use_portion area50x4779 (by omega) (by omega)
          · by_cases h8875 : j<8875
            · exact use_portion area50x6827 (by omega) (by omega)
            · exact use_portion area50x8875 (by omega) (by omega)
      · by_cases h15019 : j<15019
        · by_cases h12971 : j<12971
          · exact use_portion area50x10923 (by omega) (by omega)
          · exact use_portion area50x12971 (by omega) (by omega)
        · by_cases h17067 : j<17067
          · exact use_portion area50x15019 (by omega) (by omega)
          · by_cases h19115 : j<19115
            · exact use_portion area50x17067 (by omega) (by omega)
            · exact use_portion area50x19115 (by omega) (by omega)
    · by_cases h31403 : j<31403
      · by_cases h25259 : j<25259
        · by_cases h23211 : j<23211
          · exact use_portion area50x21163 (by omega) (by omega)
          · exact use_portion area50x23211 (by omega) (by omega)
        · by_cases h27307 : j<27307
          · exact use_portion area50x25259 (by omega) (by omega)
          · by_cases h29355 : j<29355
            · exact use_portion area50x27307 (by omega) (by omega)
            · exact use_portion area50x29355 (by omega) (by omega)
      · by_cases h37547 : j<37547
        · by_cases h33451 : j<33451
          · exact use_portion area50x31403 (by omega) (by omega)
          · by_cases h35499 : j<35499
            · exact use_portion area50x33451 (by omega) (by omega)
            · exact use_portion area50x35499 (by omega) (by omega)
        · by_cases h39595 : j<39595
          · exact use_portion area50x37547 (by omega) (by omega)
          · by_cases h41643 : j<41643
            · exact use_portion area50x39595 (by omega) (by omega)
            · exact use_portion area50x41643 (by omega) (by omega)
  · by_cases h66219 : j<66219
    · by_cases h53931 : j<53931
      · by_cases h47787 : j<47787
        · by_cases h45739 : j<45739
          · exact use_portion area50x43691 (by omega) (by omega)
          · exact use_portion area50x45739 (by omega) (by omega)
        · by_cases h49835 : j<49835
          · exact use_portion area50x47787 (by omega) (by omega)
          · by_cases h51883 : j<51883
            · exact use_portion area50x49835 (by omega) (by omega)
            · exact use_portion area50x51883 (by omega) (by omega)
      · by_cases h60075 : j<60075
        · by_cases h55979 : j<55979
          · exact use_portion area50x53931 (by omega) (by omega)
          · by_cases h58027 : j<58027
            · exact use_portion area50x55979 (by omega) (by omega)
            · exact use_portion area50x58027 (by omega) (by omega)
        · by_cases h62123 : j<62123
          · exact use_portion area50x60075 (by omega) (by omega)
          · by_cases h64171 : j<64171
            · exact use_portion area50x62123 (by omega) (by omega)
            · exact use_portion area50x64171 (by omega) (by omega)
    · by_cases h76459 : j<76459
      · by_cases h70315 : j<70315
        · by_cases h68267 : j<68267
          · exact use_portion area50x66219 (by omega) (by omega)
          · exact use_portion area50x68267 (by omega) (by omega)
        · by_cases h72363 : j<72363
          · exact use_portion area50x70315 (by omega) (by omega)
          · by_cases h74411 : j<74411
            · exact use_portion area50x72363 (by omega) (by omega)
            · exact use_portion area50x74411 (by omega) (by omega)
      · by_cases h82603 : j<82603
        · by_cases h78507 : j<78507
          · exact use_portion area50x76459 (by omega) (by omega)
          · by_cases h80555 : j<80555
            · exact use_portion area50x78507 (by omega) (by omega)
            · exact use_portion area50x80555 (by omega) (by omega)
        · by_cases h84651 : j<84651
          · exact use_portion area50x82603 (by omega) (by omega)
          · by_cases h86699 : j<86699
            · exact use_portion area50x84651 (by omega) (by omega)
            · exact use_portion area50x86699 (by omega) (by omega)

private theorem exclude50 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(50+2)+1) (div : q∣2^(2^50)+1) : False := by
  have linear : q=k*4503599627370496+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=262143) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*1+1)%3=2 at mm
  have m : k%3=1 := residue1 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=87380) m above top (by decide) (by decide)
  have ok := cover50 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

private theorem area49x683 : portion 49 2 683 2048=true := by decide +kernel

private theorem area49x2731 : portion 49 2 2731 2048=true := by decide +kernel

private theorem area49x4779 : portion 49 2 4779 2048=true := by decide +kernel

private theorem area49x6827 : portion 49 2 6827 2048=true := by decide +kernel

private theorem area49x8875 : portion 49 2 8875 2048=true := by decide +kernel

private theorem area49x10923 : portion 49 2 10923 2048=true := by decide +kernel

private theorem area49x12971 : portion 49 2 12971 2048=true := by decide +kernel

private theorem area49x15019 : portion 49 2 15019 2048=true := by decide +kernel

private theorem area49x17067 : portion 49 2 17067 2048=true := by decide +kernel

private theorem area49x19115 : portion 49 2 19115 2048=true := by decide +kernel

private theorem area49x21163 : portion 49 2 21163 2048=true := by decide +kernel

private theorem area49x23211 : portion 49 2 23211 2048=true := by decide +kernel

private theorem area49x25259 : portion 49 2 25259 2048=true := by decide +kernel

private theorem area49x27307 : portion 49 2 27307 2048=true := by decide +kernel

private theorem area49x29355 : portion 49 2 29355 2048=true := by decide +kernel

private theorem area49x31403 : portion 49 2 31403 2048=true := by decide +kernel

private theorem area49x33451 : portion 49 2 33451 2048=true := by decide +kernel

private theorem area49x35499 : portion 49 2 35499 2048=true := by decide +kernel

private theorem area49x37547 : portion 49 2 37547 2048=true := by decide +kernel

private theorem area49x39595 : portion 49 2 39595 2048=true := by decide +kernel

private theorem area49x41643 : portion 49 2 41643 2048=true := by decide +kernel

private theorem area49x43691 : portion 49 2 43691 2048=true := by decide +kernel

private theorem area49x45739 : portion 49 2 45739 2048=true := by decide +kernel

private theorem area49x47787 : portion 49 2 47787 2048=true := by decide +kernel

private theorem area49x49835 : portion 49 2 49835 2048=true := by decide +kernel

private theorem area49x51883 : portion 49 2 51883 2048=true := by decide +kernel

private theorem area49x53931 : portion 49 2 53931 2048=true := by decide +kernel

private theorem area49x55979 : portion 49 2 55979 2048=true := by decide +kernel

private theorem area49x58027 : portion 49 2 58027 2048=true := by decide +kernel

private theorem area49x60075 : portion 49 2 60075 2048=true := by decide +kernel

private theorem area49x62123 : portion 49 2 62123 2048=true := by decide +kernel

private theorem area49x64171 : portion 49 2 64171 2048=true := by decide +kernel

private theorem area49x66219 : portion 49 2 66219 2048=true := by decide +kernel

private theorem area49x68267 : portion 49 2 68267 2048=true := by decide +kernel

private theorem area49x70315 : portion 49 2 70315 2048=true := by decide +kernel

private theorem area49x72363 : portion 49 2 72363 2048=true := by decide +kernel

private theorem area49x74411 : portion 49 2 74411 2048=true := by decide +kernel

private theorem area49x76459 : portion 49 2 76459 2048=true := by decide +kernel

private theorem area49x78507 : portion 49 2 78507 2048=true := by decide +kernel

private theorem area49x80555 : portion 49 2 80555 2048=true := by decide +kernel

private theorem area49x82603 : portion 49 2 82603 2048=true := by decide +kernel

private theorem area49x84651 : portion 49 2 84651 2048=true := by decide +kernel

private theorem area49x86699 : portion 49 2 86699 2048=true := by decide +kernel

private theorem area49x88747 : portion 49 2 88747 2048=true := by decide +kernel

private theorem area49x90795 : portion 49 2 90795 2048=true := by decide +kernel

private theorem area49x92843 : portion 49 2 92843 2048=true := by decide +kernel

private theorem area49x94891 : portion 49 2 94891 2048=true := by decide +kernel

private theorem area49x96939 : portion 49 2 96939 2048=true := by decide +kernel

private theorem area49x98987 : portion 49 2 98987 2048=true := by decide +kernel

private theorem area49x101035 : portion 49 2 101035 2048=true := by decide +kernel

private theorem area49x103083 : portion 49 2 103083 2048=true := by decide +kernel

private theorem area49x105131 : portion 49 2 105131 2048=true := by decide +kernel

private theorem area49x107179 : portion 49 2 107179 2048=true := by decide +kernel

private theorem area49x109227 : portion 49 2 109227 2048=true := by decide +kernel

private theorem area49x111275 : portion 49 2 111275 2048=true := by decide +kernel

private theorem area49x113323 : portion 49 2 113323 2048=true := by decide +kernel

private theorem area49x115371 : portion 49 2 115371 2048=true := by decide +kernel

private theorem area49x117419 : portion 49 2 117419 2048=true := by decide +kernel

private theorem area49x119467 : portion 49 2 119467 2048=true := by decide +kernel

private theorem area49x121515 : portion 49 2 121515 2048=true := by decide +kernel

private theorem area49x123563 : portion 49 2 123563 2048=true := by decide +kernel

private theorem area49x125611 : portion 49 2 125611 2048=true := by decide +kernel

private theorem area49x127659 : portion 49 2 127659 2048=true := by decide +kernel

private theorem area49x129707 : portion 49 2 129707 2048=true := by decide +kernel

private theorem area49x131755 : portion 49 2 131755 2048=true := by decide +kernel

private theorem area49x133803 : portion 49 2 133803 2048=true := by decide +kernel

private theorem area49x135851 : portion 49 2 135851 2048=true := by decide +kernel

private theorem area49x137899 : portion 49 2 137899 2048=true := by decide +kernel

private theorem area49x139947 : portion 49 2 139947 2048=true := by decide +kernel

private theorem area49x141995 : portion 49 2 141995 2048=true := by decide +kernel

private theorem area49x144043 : portion 49 2 144043 2048=true := by decide +kernel

private theorem area49x146091 : portion 49 2 146091 2048=true := by decide +kernel

private theorem area49x148139 : portion 49 2 148139 2048=true := by decide +kernel

private theorem area49x150187 : portion 49 2 150187 2048=true := by decide +kernel

private theorem area49x152235 : portion 49 2 152235 2048=true := by decide +kernel

private theorem area49x154283 : portion 49 2 154283 2048=true := by decide +kernel

private theorem area49x156331 : portion 49 2 156331 2048=true := by decide +kernel

private theorem area49x158379 : portion 49 2 158379 2048=true := by decide +kernel

private theorem area49x160427 : portion 49 2 160427 2048=true := by decide +kernel

private theorem area49x162475 : portion 49 2 162475 2048=true := by decide +kernel

private theorem area49x164523 : portion 49 2 164523 2048=true := by decide +kernel

private theorem area49x166571 : portion 49 2 166571 2048=true := by decide +kernel

private theorem area49x168619 : portion 49 2 168619 2048=true := by decide +kernel

private theorem area49x170667 : portion 49 2 170667 2048=true := by decide +kernel

private theorem area49x172715 : portion 49 2 172715 2047=true := by decide +kernel

private theorem cover49 {j : ℕ} (start : 683≤j) (stop : j≤174761) : cell [] 49 (3*j+2)=true := by
  by_cases h86699 : j<86699
  · by_cases h43691 : j<43691
    · by_cases h21163 : j<21163
      · by_cases h10923 : j<10923
        · by_cases h4779 : j<4779
          · by_cases h2731 : j<2731
            · exact use_portion area49x683 (by omega) (by omega)
            · exact use_portion area49x2731 (by omega) (by omega)
          · by_cases h6827 : j<6827
            · exact use_portion area49x4779 (by omega) (by omega)
            · by_cases h8875 : j<8875
              · exact use_portion area49x6827 (by omega) (by omega)
              · exact use_portion area49x8875 (by omega) (by omega)
        · by_cases h15019 : j<15019
          · by_cases h12971 : j<12971
            · exact use_portion area49x10923 (by omega) (by omega)
            · exact use_portion area49x12971 (by omega) (by omega)
          · by_cases h17067 : j<17067
            · exact use_portion area49x15019 (by omega) (by omega)
            · by_cases h19115 : j<19115
              · exact use_portion area49x17067 (by omega) (by omega)
              · exact use_portion area49x19115 (by omega) (by omega)
      · by_cases h31403 : j<31403
        · by_cases h25259 : j<25259
          · by_cases h23211 : j<23211
            · exact use_portion area49x21163 (by omega) (by omega)
            · exact use_portion area49x23211 (by omega) (by omega)
          · by_cases h27307 : j<27307
            · exact use_portion area49x25259 (by omega) (by omega)
            · by_cases h29355 : j<29355
              · exact use_portion area49x27307 (by omega) (by omega)
              · exact use_portion area49x29355 (by omega) (by omega)
        · by_cases h37547 : j<37547
          · by_cases h33451 : j<33451
            · exact use_portion area49x31403 (by omega) (by omega)
            · by_cases h35499 : j<35499
              · exact use_portion area49x33451 (by omega) (by omega)
              · exact use_portion area49x35499 (by omega) (by omega)
          · by_cases h39595 : j<39595
            · exact use_portion area49x37547 (by omega) (by omega)
            · by_cases h41643 : j<41643
              · exact use_portion area49x39595 (by omega) (by omega)
              · exact use_portion area49x41643 (by omega) (by omega)
    · by_cases h64171 : j<64171
      · by_cases h53931 : j<53931
        · by_cases h47787 : j<47787
          · by_cases h45739 : j<45739
            · exact use_portion area49x43691 (by omega) (by omega)
            · exact use_portion area49x45739 (by omega) (by omega)
          · by_cases h49835 : j<49835
            · exact use_portion area49x47787 (by omega) (by omega)
            · by_cases h51883 : j<51883
              · exact use_portion area49x49835 (by omega) (by omega)
              · exact use_portion area49x51883 (by omega) (by omega)
        · by_cases h58027 : j<58027
          · by_cases h55979 : j<55979
            · exact use_portion area49x53931 (by omega) (by omega)
            · exact use_portion area49x55979 (by omega) (by omega)
          · by_cases h60075 : j<60075
            · exact use_portion area49x58027 (by omega) (by omega)
            · by_cases h62123 : j<62123
              · exact use_portion area49x60075 (by omega) (by omega)
              · exact use_portion area49x62123 (by omega) (by omega)
      · by_cases h74411 : j<74411
        · by_cases h68267 : j<68267
          · by_cases h66219 : j<66219
            · exact use_portion area49x64171 (by omega) (by omega)
            · exact use_portion area49x66219 (by omega) (by omega)
          · by_cases h70315 : j<70315
            · exact use_portion area49x68267 (by omega) (by omega)
            · by_cases h72363 : j<72363
              · exact use_portion area49x70315 (by omega) (by omega)
              · exact use_portion area49x72363 (by omega) (by omega)
        · by_cases h80555 : j<80555
          · by_cases h76459 : j<76459
            · exact use_portion area49x74411 (by omega) (by omega)
            · by_cases h78507 : j<78507
              · exact use_portion area49x76459 (by omega) (by omega)
              · exact use_portion area49x78507 (by omega) (by omega)
          · by_cases h82603 : j<82603
            · exact use_portion area49x80555 (by omega) (by omega)
            · by_cases h84651 : j<84651
              · exact use_portion area49x82603 (by omega) (by omega)
              · exact use_portion area49x84651 (by omega) (by omega)
  · by_cases h129707 : j<129707
    · by_cases h107179 : j<107179
      · by_cases h96939 : j<96939
        · by_cases h90795 : j<90795
          · by_cases h88747 : j<88747
            · exact use_portion area49x86699 (by omega) (by omega)
            · exact use_portion area49x88747 (by omega) (by omega)
          · by_cases h92843 : j<92843
            · exact use_portion area49x90795 (by omega) (by omega)
            · by_cases h94891 : j<94891
              · exact use_portion area49x92843 (by omega) (by omega)
              · exact use_portion area49x94891 (by omega) (by omega)
        · by_cases h101035 : j<101035
          · by_cases h98987 : j<98987
            · exact use_portion area49x96939 (by omega) (by omega)
            · exact use_portion area49x98987 (by omega) (by omega)
          · by_cases h103083 : j<103083
            · exact use_portion area49x101035 (by omega) (by omega)
            · by_cases h105131 : j<105131
              · exact use_portion area49x103083 (by omega) (by omega)
              · exact use_portion area49x105131 (by omega) (by omega)
      · by_cases h117419 : j<117419
        · by_cases h111275 : j<111275
          · by_cases h109227 : j<109227
            · exact use_portion area49x107179 (by omega) (by omega)
            · exact use_portion area49x109227 (by omega) (by omega)
          · by_cases h113323 : j<113323
            · exact use_portion area49x111275 (by omega) (by omega)
            · by_cases h115371 : j<115371
              · exact use_portion area49x113323 (by omega) (by omega)
              · exact use_portion area49x115371 (by omega) (by omega)
        · by_cases h123563 : j<123563
          · by_cases h119467 : j<119467
            · exact use_portion area49x117419 (by omega) (by omega)
            · by_cases h121515 : j<121515
              · exact use_portion area49x119467 (by omega) (by omega)
              · exact use_portion area49x121515 (by omega) (by omega)
          · by_cases h125611 : j<125611
            · exact use_portion area49x123563 (by omega) (by omega)
            · by_cases h127659 : j<127659
              · exact use_portion area49x125611 (by omega) (by omega)
              · exact use_portion area49x127659 (by omega) (by omega)
    · by_cases h152235 : j<152235
      · by_cases h139947 : j<139947
        · by_cases h133803 : j<133803
          · by_cases h131755 : j<131755
            · exact use_portion area49x129707 (by omega) (by omega)
            · exact use_portion area49x131755 (by omega) (by omega)
          · by_cases h135851 : j<135851
            · exact use_portion area49x133803 (by omega) (by omega)
            · by_cases h137899 : j<137899
              · exact use_portion area49x135851 (by omega) (by omega)
              · exact use_portion area49x137899 (by omega) (by omega)
        · by_cases h146091 : j<146091
          · by_cases h141995 : j<141995
            · exact use_portion area49x139947 (by omega) (by omega)
            · by_cases h144043 : j<144043
              · exact use_portion area49x141995 (by omega) (by omega)
              · exact use_portion area49x144043 (by omega) (by omega)
          · by_cases h148139 : j<148139
            · exact use_portion area49x146091 (by omega) (by omega)
            · by_cases h150187 : j<150187
              · exact use_portion area49x148139 (by omega) (by omega)
              · exact use_portion area49x150187 (by omega) (by omega)
      · by_cases h162475 : j<162475
        · by_cases h156331 : j<156331
          · by_cases h154283 : j<154283
            · exact use_portion area49x152235 (by omega) (by omega)
            · exact use_portion area49x154283 (by omega) (by omega)
          · by_cases h158379 : j<158379
            · exact use_portion area49x156331 (by omega) (by omega)
            · by_cases h160427 : j<160427
              · exact use_portion area49x158379 (by omega) (by omega)
              · exact use_portion area49x160427 (by omega) (by omega)
        · by_cases h168619 : j<168619
          · by_cases h164523 : j<164523
            · exact use_portion area49x162475 (by omega) (by omega)
            · by_cases h166571 : j<166571
              · exact use_portion area49x164523 (by omega) (by omega)
              · exact use_portion area49x166571 (by omega) (by omega)
          · by_cases h170667 : j<170667
            · exact use_portion area49x168619 (by omega) (by omega)
            · by_cases h172715 : j<172715
              · exact use_portion area49x170667 (by omega) (by omega)
              · exact use_portion area49x172715 (by omega) (by omega)

private theorem exclude49 {q k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(49+2)+1) (div : q∣2^(2^49)+1) : False := by
  have linear : q=k*2251799813685248+1 := form
  have cap' : q<1180591620717411303424 := cap
  have top := cap_multiplier (top:=524287) linear cap' (by decide)
  have mm := seed_mod linear mod3
  change ((k%3)*2+1)%3=2 at mm
  have m : k%3=2 := residue2 mm
  obtain ⟨j,repr,start,stop⟩ := division_data (first:=683) (last:=174761) m above top (by decide) (by decide)
  have ok := cover49 start stop
  rw [←repr] at ok
  exact List.not_mem_nil (cell_sound [] pr (cap.trans (by decide)) mod3 form div ok)

theorem excluded {q t k : ℕ} (pr : q.Prime) (above : 2048<k) (cap : q<2^70)
    (mod3 : q%3=2) (form : q=k*2^(t+2)+1) (div : q∣2^(2^t)+1)
    (low : 49≤t) (high : t≤56) : False := by
  interval_cases t
  · exact exclude49 pr above cap mod3 form div
  · exact exclude50 pr above cap mod3 form div
  · exact exclude51 pr above cap mod3 form div
  · exact exclude52 pr above cap mod3 form div
  · exact exclude53 pr above cap mod3 form div
  · exact exclude54 pr above cap mod3 form div
  · exact exclude55 pr above cap mod3 form div
  · exact exclude56 pr above cap mod3 form div

end OMA.SeedCap49To56

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

/-- The six-factor product inequality at exponent 69. -/
def H1 : Prop := OMA.SevenSeedPath.six69

/-- Only a prime under 2^70 at one of 29 Fermat levels remains. -/
def H2 : Prop := ∀ P : Finset ℕ,
  (∀p∈P,p.Prime ∧ 3<p) → ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) →
  (∃q∈P, q<2^70 ∧ q%3=2 ∧ q%2097152=1 ∧
    ∃t k : ℕ, 20≤t ∧ t≤48 ∧ 2048<k ∧ q=k*2^(t+2)+1 ∧ q∣2^(2^t)+1) →
  2188*(∏p∈P,(p+1))<4374*∏p∈P,p →
  (2^256+1)*2188*(∏p∈P,(p+1))<2^256*4374*∏p∈P,p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro six bounded P pr core ledger seeds below
  by_contra! close
  obtain ⟨q,mq,_,three,residue,t,k,low,_,mult,form,div⟩ := seeds
  have cap := OMA.SevenSeedPath.cutoff six pr core mq three ledger below close
  have high := OMA.SevenSeedPath.surviving_level six pr core mq three ledger below close form mult
  have next : t≤48 := by
    by_contra! bad
    exact OMA.SeedCap49To56.excluded (pr q mq).1 mult cap three form div bad high
  exact (not_lt_of_ge close) (bounded P pr core ledger ⟨q,mq,cap,three,residue,t,k,low,next,mult,form,div⟩ below)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1.main
