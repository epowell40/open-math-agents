import DayClosedResidual

/-! Reconstruct the full prime set from either reduced odd allowance. -/
namespace OMA.ClosedResidualRecovery
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1

theorem recover {G R : Finset ℕ} {s K u w v odd D scale : ℕ}
    (props : ∀p∈R,p.Prime ∧ 3<p ∧ p∉insert 19 G) (fixedPr : ∀p∈G,p.Prime ∧ 3<p)
    (sp : s.Prime) (large : 2<s) (sk : ¬s∣K) (inside : s∈G) (h547 : 547∈G)
    (no19g : 19∉G) (clearG : ∀p∈G,¬s∣p+1)
    (sh : (∏p∈G,(p+1))=2^v*odd) (prodErase : (∏p∈G.erase 547,p)=D)
    (mult : 3^7*D=odd*(s*K)) (posScale : 0<scale)
    (ratioA : 2188*(∏p∈G,(p+1))=scale*u) (ratioB : 4374*(∏p∈G,p)=scale*w)
    (full : ∀{P : Finset ℕ}, (∀p∈P,p.Prime ∧ 3<p) → G⊆P → 19∉P →
        (∀p∈P,¬s∣p+1) → (∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) →
        2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
        (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p))
    (allow : ∃b : ℕ,(∏p∈R,(p+1))∣2^b*K*∏p∈R,p)
    (strict : u*(∏p∈R,(p+1))<w*(∏p∈R,p)) :
    (2^69+1)*u*(∏p∈R,(p+1))<2^69*w*(∏p∈R,p) := by
  have dis : Disjoint G R := Finset.disjoint_left.mpr fun p hg hr =>
    (props p hr).2.2 (Finset.mem_insert_of_mem hg)
  have pr (p : ℕ) (hp : p∈G∪R) : p.Prime ∧ 3<p := by
    rcases Finset.mem_union.mp hp with hg|hr
    · exact fixedPr p hg
    · exact ⟨(props p hr).1,(props p hr).2.1⟩
  have no19 : 19∉G∪R := by
    intro mem
    rcases Finset.mem_union.mp mem with hg|hr
    · exact no19g hg
    · exact (props 19 hr).2.2 (Finset.mem_insert_self _ _)
  obtain ⟨b,L⟩ := allow
  have clearR : ∀p∈R,¬s∣p+1 := by
    intro p mem dv
    have impossible := (dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) mem)).trans L
    rcases sp.dvd_mul.mp impossible with left|right
    · rcases sp.dvd_mul.mp left with two|div
      · have small := Nat.le_of_dvd (by decide : 0<2) (sp.dvd_of_dvd_pow two)
        omega
      · exact sk div
    · obtain ⟨q,hq,dq⟩ := (sp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp right
      have eq := (Nat.prime_dvd_prime_iff_eq sp (props q hq).1).mp dq
      subst q
      exact (props s hq).2.2 (Finset.mem_insert_of_mem inside)
  have closed (p : ℕ) (mem : p∈G∪R) : ¬s∣p+1 :=
    (Finset.mem_union.mp mem).elim (clearG p) (clearR p)
  have ledger : ∃a : ℕ,(∏p∈G∪R,(p+1))∣2^a*3^7*∏p∈(G∪R).erase 547,p := by
    use b+v
    rw [Finset.prod_union dis,sh,erased_product dis h547,prodErase]
    obtain ⟨h,hh⟩ := L
    refine ⟨s*h,?_⟩
    calc
      2^(b+v)*3^7*(D*∏p∈R,p)=2^v*(3^7*D)*(2^b*∏p∈R,p) := by rw [pow_add]; ring
      _ = (2^v*odd)*(s*(2^b*K*∏p∈R,p)) := by rw [mult]; ring
      _ = _ := by rw [hh]; ring
  have getA : 2188*(∏p∈G∪R,(p+1))=scale*(u*(∏p∈R,(p+1))) := by
    rw [Finset.prod_union dis,←Nat.mul_assoc,ratioA,Nat.mul_assoc]
  have getB : 4374*(∏p∈G∪R,p)=scale*(w*(∏p∈R,p)) := by
    rw [Finset.prod_union dis,←Nat.mul_assoc,ratioB,Nat.mul_assoc]
  have sP : 2188*(∏p∈G∪R,(p+1))<4374*(∏p∈G∪R,p) := by
    rw [getA,getB]
    exact Nat.mul_lt_mul_of_pos_left strict posScale
  have far := full pr Finset.subset_union_left no19 closed ledger sP
  rw [Nat.mul_assoc,Nat.mul_assoc,getA,getB] at far
  apply (Nat.mul_lt_mul_left posScale).mp
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using far

end OMA.ClosedResidualRecovery
#print axioms OMA.ClosedResidualRecovery.recover
