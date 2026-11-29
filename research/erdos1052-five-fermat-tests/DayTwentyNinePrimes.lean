import DayFinalFiveFermat
import DayDenominatorBound

/-! The seven-copy family requires at least twenty-nine distinct primes. -/
namespace OMA.Gap69.Many
open Finset OMA.FermatPaths OMA.FermatPaths.DenominatorBound OMA.SupportForcing
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 600000

private def fixed (q : ℕ) := insert q (insert 3 nine)
private def weight (p : ℕ) : ℕ := if p=3 then 2187 else p

private theorem peel {S : Finset ℕ} {v : ℕ → ℕ} {A P R z : ℕ}
    (mz : z∈S) (big : R*S.card<v z) (pos : ∀j∈S,0<v j) (ap : 0<A)
    (ratio : 2*P≤R*(2*P-A)) (bal : A*(∏j∈S,(v j+1))=2*P*(∏j∈S,v j)) :
    ∃a∈S,v a≤R*S.card ∧ z∈S.erase a ∧
      (A*(v a+1))*(∏j∈S.erase a,(v j+1))=2*(P*v a)*(∏j∈S.erase a,v j) := by
  obtain ⟨a,ma,least⟩ := exists_min_image S v ⟨z,mz⟩
  obtain ⟨lt,gap⟩ := integer_gap ⟨z,mz⟩ pos ap least bal
  have step := Nat.mul_le_mul_right S.card ratio
  have d : 0<2*P-A := by omega
  have le : (v a+1)*(2*P-A)≤(R*S.card)*(2*P-A) := by nlinarith only [gap,step]
  have bound := (mul_le_mul_iff_left₀ d).mp le
  have ne : z≠a := by rintro rfl; omega
  refine ⟨a,ma,by omega,mem_erase.mpr ⟨ne,mz⟩,?_⟩
  rw [←mul_prod_erase S (fun i=>v i+1) ma,←mul_prod_erase S v ma] at bal
  nlinarith only [bal]

private theorem ratios {A P a b : ℕ} (ha : a≤340)
    (values : (A,P)=(778811389237002240,411155035209553635) ∨
      (A,P)=(901781608590213120,477828824702994765))
    (apos : A*(a+1)<2*(P*a)) :
    2*(P*a)≤4096*(2*(P*a)-A*(a+1)) ∧
      (A*(a+1)*(b+1)<2*(P*a*b) → 2*(P*a*b)≤2^28*(2*(P*a*b)-A*(a+1)*(b+1))) := by
  let D:=2*(P*a)-A*(a+1)
  let B:=A*(a+1)/D+1
  have table : 2*(P*a)≤4096*D ∧ 2*(P*a)*B≤2^28*(D*B-A*(a+1)) := by
    rcases values with h|h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    · exact (show ∀i : Fin 341,778811389237002240*(i.val+1)<2*(411155035209553635*i.val) → 2*(411155035209553635*i.val)≤4096*(2*(411155035209553635*i.val)-778811389237002240*(i.val+1)) ∧ 2*(411155035209553635*i.val)*((778811389237002240*(i.val+1))/(2*(411155035209553635*i.val)-778811389237002240*(i.val+1))+1)≤2^28*((2*(411155035209553635*i.val)-778811389237002240*(i.val+1))*((778811389237002240*(i.val+1))/(2*(411155035209553635*i.val)-778811389237002240*(i.val+1))+1)-778811389237002240*(i.val+1)) by decide +kernel) ⟨a,by omega⟩ apos
    · exact (show ∀i : Fin 341,901781608590213120*(i.val+1)<2*(477828824702994765*i.val) → 2*(477828824702994765*i.val)≤4096*(2*(477828824702994765*i.val)-901781608590213120*(i.val+1)) ∧ 2*(477828824702994765*i.val)*((901781608590213120*(i.val+1))/(2*(477828824702994765*i.val)-901781608590213120*(i.val+1))+1)≤2^28*((2*(477828824702994765*i.val)-901781608590213120*(i.val+1))*((901781608590213120*(i.val+1))/(2*(477828824702994765*i.val)-901781608590213120*(i.val+1))+1)-901781608590213120*(i.val+1)) by decide +kernel) ⟨a,by omega⟩ apos
  refine ⟨table.1,?_⟩
  intro bpos
  have dp : 0<D := by dsimp [D]; omega
  have ed : D+A*(a+1)=2*(P*a) := by dsimp [D]; omega
  have bmul : A*(a+1)<D*b := by nlinarith only [bpos,congrArg (fun w : ℕ => w*b) ed]
  have bl : B≤b := (Nat.div_lt_iff_lt_mul dp).mpr (by nlinarith only [bmul])
  have bd : A*(a+1)<D*B := by
    have le := Nat.lt_mul_div_succ (A*(a+1)) dp
    simpa only [B,Nat.mul_comm] using le
  have slope : 2*(P*a)≤2^28*D := table.1.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le bl
  have h0 := table.2
  have he : D*B-A*(a+1)+A*(a+1)=D*B := Nat.sub_add_cancel bd.le
  have he2 := Nat.sub_add_cancel bpos.le
  have lin := Nat.mul_le_mul_right u slope
  rw [eu] at he2 ⊢
  nlinarith only [h0,lin,he,he2,congrArg (fun x : ℕ => x*B) ed,congrArg (fun x : ℕ => x*u) ed]

private theorem support_count {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (choice : q=37 ∨ q=43) (qm : q∈n.primeFactors) (allNine : nine⊆n.primeFactors) :
    29≤n.primeFactors.card := by
  let B := fixed q
  let S := n.primeFactors \ B
  let v := fun p : ℕ => p^(n.factorization p)
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans ((onlyThree 3).mpr rfl).2.2,h.2.ne'⟩
  have sub : B⊆n.primeFactors := Finset.insert_subset qm (Finset.insert_subset m3 allNine)
  have info : B.card=11 ∧ 2∉B ∧ 30*(∏p∈B,weight p)<2^64 := by
    rcases choice with rfl|rfl <;> decide +kernel
  have only : Only n 3 := fun p pr pg sq => (onlyThree p).mp ⟨pr,by omega,sq⟩
  have simple (p : ℕ) (pm : p∈B) : v p=weight p := by
    by_cases eq : p=3
    · subst p; simp [v,weight,seven]
    have ne2 : p≠2 := fun e => info.2.1 (e ▸ pm)
    have low := (Nat.prime_of_mem_primeFactors (sub pm)).two_le
    have cs := simple_at h only (sub pm) (by omega) eq
    change 1+v p=p+1 at cs
    simp only [weight,if_neg eq]
    omega
  let P := ∏p∈B,v p
  let A := ∏p∈B,(v p+1)
  have Pval : P=∏p∈B,weight p := Finset.prod_congr rfl simple
  have pos (p : ℕ) (pm : p∈n.primeFactors) : 0<v p := pow_pos (Nat.prime_of_mem_primeFactors pm).pos _
  have pp : 0<P := Finset.prod_pos (fun p pm => pos p (sub pm))
  have ap : 0<A := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have ptotal : (∏p∈S,v p)*P=n := (Finset.prod_sdiff sub).trans (Nat.prod_factorization_pow_eq_self h.2.ne')
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  simp_rw [Nat.add_comm 1] at eq
  have atotal : (∏p∈S,(v p+1))*A=2*n := (Finset.prod_sdiff sub).trans eq
  have bal : A*(∏p∈S,(v p+1))=2*P*(∏p∈S,v p) := by
    rw [←ptotal] at atotal; nlinarith only [atotal]
  have mem : 2∈S := Finset.mem_sdiff.mpr ⟨two_member h,info.2.1⟩
  by_contra! small
  have card : S.card≤17 := by
    change (n.primeFactors \ B).card≤17
    rw [Finset.card_sdiff_of_subset sub,info.1]; omega
  have Aval : A=∏p∈B,(weight p+1) := Finset.prod_congr rfl (fun p pm => congrArg (fun w : ℕ => w+1) (simple p pm))
  have values : (A,P)=(778811389237002240, 411155035209553635) ∨ (A,P)=(901781608590213120, 477828824702994765) := by
    rw [Aval,Pval]; rcases choice with rfl|rfl <;> decide +kernel
  have r0 : 2*P≤20*(2*P-A) := by
    rcases values with v|v <;> obtain ⟨e,f⟩ := Prod.mk.inj v <;> rw [e,f] <;> decide
  have p0 (i : ℕ) (mi : i∈S) := pos i (mem_sdiff.mp mi).1
  have huge0 := exponent_at_least_million h onlyThree seven
  have big : 2^32<v 2 := by
    change 2^32<2^(n.factorization 2); rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a,ma,ca,m1,b1⟩ := peel mem (lt_of_le_of_lt (by clear * - card; omega : 20*S.card≤2^32) big) p0 ap r0 bal
  have va : v a≤340 := by omega
  have c1 := card_erase_of_mem ma
  have p1 (i : ℕ) (mi : i∈S.erase a) := p0 i (mem_of_mem_erase mi)
  have a1 := Nat.mul_pos ap (Nat.succ_pos (v a))
  have gap1 := (integer_gap ⟨2,m1⟩ p1 a1 (b:=0) (fun _ _=>Nat.zero_le _) b1).1
  have R1 := (ratios (b:=0) va values gap1).1
  obtain ⟨b,mb,cb,m2,b2⟩ := peel m1 (lt_of_le_of_lt (by clear * - card c1; omega : 4096*(S.erase a).card≤2^32) big) p1 a1 R1 b1
  have vb : v b≤65536 := by clear * - cb c1 card; omega
  have c2 := card_erase_of_mem mb
  have p2 (i : ℕ) (mi : i∈(S.erase a).erase b) := p1 i (mem_of_mem_erase mi)
  have a2 := Nat.mul_pos a1 (Nat.succ_pos (v b))
  have gap2 := (integer_gap ⟨2,m2⟩ p2 a2 (b:=0) (fun _ _=>Nat.zero_le _) b2).1
  have R2 := (ratios va values gap1).2 gap2
  obtain ⟨c,mc,cc,m3',b3⟩ := peel m2 (lt_of_le_of_lt (by clear * - card c1 c2; omega : 2^28*((S.erase a).erase b).card≤2^32) big) p2 a2 R2 b2
  have vc : v c≤2^32 := by clear * - cc c2 c1 card; omega
  have c3 := card_erase_of_mem mc
  have smallP : P≤477828824702994765 := by rcases values with e|e <;> obtain ⟨_,f⟩ := Prod.mk.inj e <;> rw [f] <;> decide
  have bound := factor_bound (C:=28) 13 (by clear * - c3 c2 c1 card; omega) (by clear * - c3 c2 c1 card; omega)
    (fun j mj => p2 j (mem_of_mem_erase mj)) (Nat.mul_pos a2 (Nat.succ_pos _))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pp (p0 a ma)) (p1 b mb)) (p2 c mc)) b3 2 m3'
  have base : 28*(P*v a*v b*v c)<2^128 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 28 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul smallP va) vb) vc)) (by decide)
  have top := Nat.pow_lt_pow_left base (by decide : 2^13≠0)
  change (28*(P*v a*v b*v c))^(2^13)<(2^128:ℕ)^(2^13) at top
  rw [←pow_mul,show 128*2^13=1048576 by decide] at top
  have huge := Nat.pow_le_pow_right (n:=2) (by decide) (exponent_at_least_million h onlyThree seven)
  change 2^(n.factorization 2)≤_ at bound
  rw [Nat.factorization_def n Nat.prime_two] at bound
  exact (not_lt_of_ge huge) (bound.trans_lt top)

theorem at_least_twenty_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    29≤n.primeFactors.card := by
  obtain ⟨nine,_,left|right⟩ := actual_support h onlyThree seven
  · exact support_count h onlyThree seven (Or.inl rfl) (Nat.mem_primeFactors.mpr ⟨by norm_num,left,h.2.ne'⟩) nine
  · exact support_count h onlyThree seven (Or.inr rfl) (Nat.mem_primeFactors.mpr ⟨by norm_num,right,h.2.ne'⟩) nine
end OMA.Gap69.Many
#print axioms OMA.Gap69.Many.at_least_twenty_nine
