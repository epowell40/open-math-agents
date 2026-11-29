import DayH3Reduction

/-! Remove all fixed primes from the closed-prime cases. After cancellation,
the only remaining odd allowances are 2145 and 585. This refines @futurum-dev's
13-present, 19-absent family and uses the product-gap framework developed
from @nocluetoday's PR 50413. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1
open Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

def H1 : Prop := ∀R : Finset ℕ, (∀p∈R,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,17,19,23,137,547} : Finset ℕ)) →
    (∃b : ℕ,(∏p∈R,(p+1))∣2^b*2145*∏p∈R,p) →
    32768*(∏p∈R,(p+1))<36465*(∏p∈R,p) →
    (2^69+1)*32768*(∏p∈R,(p+1))<2^69*36465*(∏p∈R,p)

def H2 : Prop := ∀R : Finset ℕ, (∀p∈R,p.Prime ∧ 3<p ∧ p∉({5,7,11,13,19,23,43,137,257,547} : Finset ℕ)) →
    (∃b : ℕ,(∏p∈R,(p+1))∣2^b*585*∏p∈R,p) →
    131072*(∏p∈R,(p+1))<150345*(∏p∈R,p) →
    (2^69+1)*131072*(∏p∈R,(p+1))<2^69*150345*(∏p∈R,p)


private theorem extra43 {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p) (h257 : 257∈P)
    {b : ℕ} (ledger : (∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) : 43∈P := by
  have hd := ((by decide : 43∣257+1).trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h257)).trans ledger
  have cop : Nat.Coprime 43 (2^b*3^7) :=
    ((by decide : Nat.Coprime 43 2).pow_right _).mul_right ((by decide : Nat.Coprime 43 3).pow_right _)
  have part := cop.dvd_of_dvd_mul_left hd
  have prime : Nat.Prime 43 := by decide
  obtain ⟨p,mem,dv⟩ := (prime.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp part
  have hp := (Finset.mem_erase.mp mem).2
  exact (Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp dv ▸ hp

theorem erased_product {G R : Finset ℕ} (dis : Disjoint G R) (fixed : 547∈G) :
    (∏p∈(G∪R).erase 547,p)=(∏p∈G.erase 547,p)*(∏p∈R,p) := by
  have outside : 547∉R := Finset.disjoint_left.mp dis fixed
  have eq : (G∪R).erase 547=(G.erase 547)∪R := by
    ext p
    simp only [Finset.mem_erase,Finset.mem_union]
    by_cases he : p=547
    · subst p; simp [outside]
    · simp [he]
  rw [eq,Finset.prod_union (Finset.disjoint_left.mpr (fun p hp => Finset.disjoint_left.mp dis (Finset.mem_erase.mp hp).2))]

private theorem cancel_allowance {a v odd s K D X Y : ℕ} (positive : 0<odd)
    (known : 3^7*D=odd*(s*K)) (clearFactor : X.Coprime s)
    (dv : (2^v*odd)*X∣2^a*3^7*(D*Y)) : X∣2^a*K*Y := by
  have scaled : odd*X∣2^a*3^7*(D*Y) := (show odd*X∣(2^v*odd)*X from ⟨2^v,by ring⟩).trans dv
  have eq : 2^a*3^7*(D*Y)=odd*(s*(2^a*K*Y)) := by
    calc
      _ = (3^7*D)*(2^a*Y) := by ring
      _ = _ := by rw [known]; ring
  rw [eq] at scaled
  exact clearFactor.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left positive scaled)

private theorem transfer {P G : Finset ℕ} {s K u w v odd D scale : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (sub : G⊆P) (no19 : 19∉P) (h547 : 547∈G)
    (sp : s.Prime) (closed : ∀p∈P,¬s∣p+1)
    (sh : (∏p∈G,(p+1))=2^v*odd) (prodErase : (∏p∈G.erase 547,p)=D)
    (positive : 0<odd) (mult : 3^7*D=odd*(s*K)) (posScale : 0<scale)
    (ratioA : 2188*(∏p∈G,(p+1))=scale*u) (ratioB : 4374*(∏p∈G,p)=scale*w)
    (bound : ∀R : Finset ℕ, (∀p∈R,p.Prime ∧ 3<p ∧ p∉insert 19 G) →
      (∃a : ℕ,(∏p∈R,(p+1))∣2^a*K*∏p∈R,p) →
      u*(∏p∈R,(p+1))<w*(∏p∈R,p) →
      (2^69+1)*u*(∏p∈R,(p+1))<2^69*w*(∏p∈R,p))
    (ledger : ∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p)
    (strict : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p)) :
    (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p) := by
  let R := P\G
  have memR {p : ℕ} (hp : p∈R) := Finset.mem_sdiff.mp hp
  have dis : Disjoint G R := Finset.disjoint_left.mpr (fun p hg hr => (memR hr).2 hg)
  have eq : P=G∪R := by
    ext p
    simp only [Finset.mem_union,R,Finset.mem_sdiff]
    exact ⟨fun hp => (Classical.em (p∈G)).imp_right (fun ng => ⟨hp,ng⟩),
           fun hp => hp.elim (fun hg => sub hg) And.left⟩
  have getA : 2188*(∏p∈P,(p+1))=scale*(u*(∏p∈R,(p+1))) := by
    conv_lhs => rw [eq,Finset.prod_union dis,←Nat.mul_assoc,ratioA,Nat.mul_assoc]
  have getB : 4374*(∏p∈P,p)=scale*(w*(∏p∈R,p)) := by
    conv_lhs => rw [eq,Finset.prod_union dis,←Nat.mul_assoc,ratioB,Nat.mul_assoc]
  have small := (Nat.mul_lt_mul_left posScale).mp (getA ▸ getB ▸ strict)
  obtain ⟨a,L⟩ := ledger
  have productEq := erased_product dis h547
  rw [eq] at L
  rw [Finset.prod_union dis,sh,productEq,prodErase] at L
  have cp : (∏p∈R,(p+1)).Coprime s := by
    apply Nat.Coprime.symm
    apply sp.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨p,hp,dv⟩ := (sp.prime.dvd_finsetProd_iff (fun p : ℕ => p+1)).mp dv
    exact closed p (memR hp).1 dv
  have residual := cancel_allowance positive mult cp L
  have far := bound R (fun p hp => ⟨(pr p (memR hp).1).1,(pr p (memR hp).1).2,by
    intro hx
    rcases Finset.mem_insert.mp hx with rfl|hg
    · exact no19 (memR hp).1
    · exact (memR hp).2 hg⟩) ⟨a,residual⟩ small
  rw [Nat.mul_assoc,Nat.mul_assoc,getA,getB]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left far posScale

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro bound17 bound257 P admissible closed strict
  obtain ⟨pr,base,no19,ledger⟩ := admissible
  obtain ⟨s,mem,hp,closed⟩ := closed
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · let G : Finset ℕ := {5,7,11,13,17,23,137,547}
    have sub : G⊆P := by
      intro p h
      simp only [G,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    apply transfer (G:=G) (s:=17) (K:=2145) (u:=32768) (w:=36465) (v:=14) (odd:=16079553) (D:=268102835) (scale:=17591030982) pr sub no19 (by decide) (by decide) closed (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ledger strict
    intro R props allow near
    apply bound17 R _ allow near
    intro p mem
    have pp := props p mem
    have same : insert 19 G=({5,7,11,13,17,19,23,137,547} : Finset ℕ) := by decide
    exact ⟨pp.1,pp.2.1,same ▸ pp.2.2⟩
  · obtain ⟨exponent,L⟩ := ledger
    have extra := extra43 pr hp L
    let G : Finset ℕ := {5,7,11,13,23,43,137,257,547}
    have sub : G⊆P := by
      intro p h
      simp only [G,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    apply transfer (G:=G) (s:=257) (K:=585) (u:=131072) (w:=150345) (v:=16) (odd:=2535209523) (D:=174282613505) (scale:=2773519218162) pr sub no19 (by decide) (by decide) closed (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨exponent,L⟩ strict
    intro R props allow near
    apply bound257 R _ allow near
    intro p mem
    have pp := props p mem
    have same : insert 19 G=({5,7,11,13,19,23,43,137,257,547} : Finset ℕ) := by decide
    exact ⟨pp.1,pp.2.1,same ▸ pp.2.2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1
#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1.main
