import DayH3Exec
import DayRealizeBalance
import DayEvenMillion
import DayOddBridge
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! Connect the abstract product equation to the reserved-prime search.
The fixed-core reconstruction follows @futurum-dev's sibling case. -/
namespace OMA.H3Seven.Profile
open Finset OMA.H3Seven.Search OMA.SeedBudgets

theorem seed_high {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (high : 1048576∣m) (E : Balance m P) : ∃q∈P,isSeed q=true := by
  have big := OMA.SmallSevenExponents.balance_exponent pr E
  obtain ⟨t,b,hb,meq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m) (by omega) 2 (by decide)
  have pos : 0<(2:ℕ)^t := by positivity
  have tlow : 20≤t := by
    by_contra! smaller
    have d : 2^(t+1)∣m := (pow_dvd_pow 2 (by omega : t+1≤20)).trans high
    rw [meq,pow_succ] at d
    exact hb (Nat.dvd_of_mul_dvd_mul_left pos d)
  have even : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have mod3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,prime,dv,residue⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  have layer : m%(2*2^t)=2^t := by
    rw [meq,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have seed := dv.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul layer)
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime dv
  have kp : 0<k := by
    by_contra! neg
    have z : k=0 := by omega
    rw [z,Nat.zero_mul,Nat.zero_add] at form
    exact prime.ne_one form
  have qlarge : 547<q := by
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 10≤t+2)
    have grow := Nat.le_mul_of_pos_left (2^(t+2)) kp
    omega
  have mem : q∈P := by
    have whole : q∣(2^m+1)*(1+3^7)*(∏p∈P,(p+1)) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
    rw [show (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*(∏p∈P,p) from E] at whole
    have inside := (prime.dvd_mul.mp whole).resolve_left (by
      intro pre
      rcases prime.dvd_mul.mp pre with two|three
      · have le := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow two)
        omega
      · have le := Nat.le_of_dvd (by decide : 0<3) (prime.dvd_of_dvd_pow three)
        omega)
    obtain ⟨r,hr,qr⟩ := (prime.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp inside
    exact (Nat.prime_dvd_prime_iff_eq prime (pr r hr).1).mp qr ▸ hr
  have divides : 2097152∣(2:ℕ)^(t+2) := pow_dvd_pow 2 (by omega : 21≤t+2)
  have zero : (k*2^(t+2))%2097152=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right divides k)
  exact ⟨q,mem,decide_eq_true ⟨by rw [form,Nat.add_mod,zero],residue⟩⟩

theorem ledger {m : ℕ} {P : Finset ℕ} (h547 : 547∈P) (E : Balance m P) :
    (∏p∈P,(p+1))∣2^(m+1)*3^7*∏p∈P.erase 547,p := by
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  unfold Balance at E
  rw [←prod] at E
  refine ⟨4*(2^m+1),?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=547) (by decide)
  calc
    _ = 2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = _ := by ring

theorem odd_cost {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (h547 : 547∈P) (E : Balance m P) (odd : Odd m) : (∑p∈P,cost p)<7 := by
  have ledger := OMA.OddViaSix.odd_ledger odd h547 E
  let V := P.erase 547
  have vpr (p : ℕ) (h : p∈V) := pr p (Finset.mem_erase.mp h).2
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
  have swapped : 2^(m+1)*3^6*(∏p∈P.erase 547,p)=3^6*(2^(m+1)*∏p∈V,p) := by dsimp only [V]; ring
  rw [swapped] at hd
  have wrapped : 3^6*3∣3^6*(2^(m+1)*∏p∈V,p) := hd
  have one := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^6) wrapped
  rcases Nat.prime_three.dvd_mul.mp one with two|some
  · have := Nat.prime_three.dvd_of_dvd_pow two
    norm_num at this
  · obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp some
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (vpr p hp).1).mp dv
    have := (vpr p hp).2
    omega

def Target := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3

def Gap := ∀ {P : Finset ℕ}, (∀p∈P,p.Prime ∧ 3<p) → core⊆P → 19∉P →
    (∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) →
    ((∃q∈P,isSeed q=true) ∨ (∑p∈P,cost p)<7) →
    2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p)

theorem target_of_gap (gap : Gap) : Target := by
  refine ⟨261,?_⟩
  intro m hm _ _ _ _ Q prop eqQ
  let G : Finset ℕ := {5,7,11,13,23,137,547}
  let P := G ∪ Q
  have dis : Disjoint G Q := disjoint_left.mpr (by
    intro p hg hq
    apply (prop p hq).2.1
    simp only [G,mem_insert,mem_singleton] at hg ⊢
    clear * - hg
    tauto)
  have gp : ∀p∈G,p.Prime ∧ 3<p := by
    intro p h
    simp only [G,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have pr (p : ℕ) (h : p∈P) : p.Prime ∧ 3<p := by
    rcases mem_union.mp h with hg|hq
    · exact gp p hg
    obtain ⟨prime,exc,_⟩ := prop p hq
    have gt := prime.two_le
    have no2 : p≠2 := by rintro rfl; exact exc (by decide)
    have no3 : p≠3 := by rintro rfl; exact exc (by decide)
    exact ⟨prime,by omega⟩
  have fixed : core⊆P := Finset.subset_union_left
  have h547 : 547∈P := fixed (by decide)
  have no19 : 19∉P := by
    intro h
    rcases mem_union.mp h with hg|hq
    · exact (by decide : 19∉G) hg
    · exact (prop 19 hq).2.1 (by decide)
  have E : Balance m P := by
    unfold Balance
    rw [show P=G∪Q from rfl,prod_union (f:=fun p:ℕ => p+1) dis,prod_union (f:=fun p:ℕ => p) dis]
    have gx : (∏p∈G,(p+1))=14635966464 := by decide
    have gy : (∏p∈G,p)=8626602985 := by decide
    rw [gx,gy]
    nlinarith only [eqQ]
  have safety : (∃q∈P,isSeed q=true) ∨ (∑p∈P,cost p)<7 := by
    rcases Nat.even_or_odd m with even|odd
    · obtain ⟨n,perfect,onlyThree,seven,hmn⟩ := realize (by omega : 0 < m) pr E
      have high := OMA.EvenMillion.even_divisibility perfect onlyThree seven (hmn.symm ▸ even)
      exact Or.inl (seed_high pr (hmn ▸ high) E)
    · exact Or.inr (odd_cost pr h547 E odd)
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ 2 m]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := gap pr fixed no19 ⟨m+1,ledger h547 E⟩ safety below
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full (B:=2^69) (Nat.pow_le_pow_right (by decide) (by omega : 69 ≤ m)) (by positivity) full
  exfalso
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.H3Seven.Profile
#print axioms OMA.H3Seven.Profile.target_of_gap
