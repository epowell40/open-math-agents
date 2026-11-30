import NightRankTree
import NightRankTransfer

/-! Coverage of the bounded factor-choice tree for all unitary perfect numbers. -/
namespace OMA.PerfectRecovery.Rank
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem covered {k H d A B : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (size : s.card≤d) (small : s.card≤k) (apos : 0<A)
    (pr : ∀p∈s, Nat.Prime p) (ep : ∀p∈s, 0<e p) (ec : ∀p∈s,e p≤H)
    (bal : A*(∏p∈s,(p^(e p)+1))=2*B*(∏p∈s,p^(e p)))
    (cap : A*(∏p∈s,(p^(e p)+1)) ≤ 2^H) :
    B*(∏p∈s,p^(e p))∈tree k H d A B := by
  classical
  induction d generalizing s A B with
  | zero =>
    have empty := card_eq_zero.mp (by omega : s.card=0)
    simp [empty,tree]
  | succ d ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨p,hp,next⟩ := next_prime ne small apos pr ep bal
      let t := s.erase p
      have splitU := Finset.mul_prod_erase s (fun q => q^(e q)+1) hp
      have splitV := Finset.mul_prod_erase s (fun q => q^(e q)) hp
      have keepU : (A*(p^e p+1))*(∏q∈t,(q^e q+1))= A*(∏q∈s,(q^e q+1)) := by dsimp [t]; rw [Nat.mul_assoc,splitU]
      have keepV : (B*p^e p)*(∏q∈t,q^e q)=B*(∏q∈s,q^e q) := by dsimp [t]; rw [Nat.mul_assoc,splitV]
      have bnext : (A*(p^e p+1))*(∏q∈t,(q^e q+1))=2*(B*p^e p)*(∏q∈t,q^e q) := by
        rw [keepU,bal,Nat.mul_assoc 2 B _,←keepV]; ring
      have ct : t.card+1=s.card := card_erase_add_one hp
      have mem := ih (s:=t) (A:=A*(p^e p+1)) (B:=B*p^e p) (by omega) (by omega) (by positivity)
        (fun q hq => pr q (mem_of_mem_erase hq)) (fun q hq => ep q (mem_of_mem_erase hq))
        (fun q hq => ec q (mem_of_mem_erase hq)) bnext (keepU ▸ cap)
      have u : 0<∏q∈s,(q^e q+1) := prod_pos (fun _ _ => Nat.succ_pos _)
      have ac : A≤2^H := (Nat.le_mul_of_pos_right A u).trans cap
      have rank := small_rank apos ac
      have pc : p∈range (2*k+1) ∪ A.primeFactors := by
        rcases next with h|h
        · exact mem_union_left _ (mem_range.mpr (by omega))
        · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pr p hp,h,apos.ne'⟩)
      have pe : (p,e p)∈choices k H A := mem_product.mpr ⟨pc,mem_range.mpr (by have := ec p hp; omega)⟩
      unfold tree
      rw [if_pos rank,←keepV]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨(p,e p),pe,mem⟩)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty,tree]

theorem rank_tree_bound (k H : ℕ) (kp : 0<k) (hH : 2*(2*k)^(2^k)≤2^H) :
    Sparse.RankBound k ((1+(2*k+1+H)*(H+1))^k) := by
  intro K
  apply (card_le_card (t:=tree k H k 1 1) ?_).trans (tree_card ..)
  intro n hn
  obtain ⟨sol,rank⟩ := mem_filter.mp hn
  have h := (mem_solutionsThrough.mp sol).1
  let e := n.factorization
  have product := prod_primeFactors_pow_self h.2.ne'
  have bal : 1*(∏p∈n.primeFactors,(p^e p+1))=2*1*(∏p∈n.primeFactors,p^e p) := by
    simpa only [one_mul,mul_one,product,e,Nat.add_comm 1] using (prod_eq_two_mul h)
  have cap : 2*n≤2^H := (Nat.mul_le_mul_left 2 (Sparse.size_from_factor_count h kp rank)).trans hH
  have ec (p : ℕ) (hp : p∈n.primeFactors) : e p≤H := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.ordProj_dvd n p
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.pow_le_pow_left pp.two_le _).trans ((Nat.le_of_dvd h.2 dv).trans (by omega))
  have coveredN := covered (d:=k) rank rank (by decide : 0<1)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)) ec bal
    (by simpa only [bal,mul_one,product,e] using cap)
  simpa [e,product] using coveredN

end OMA.PerfectRecovery.Rank
#print axioms OMA.PerfectRecovery.Rank.covered
#print axioms OMA.PerfectRecovery.Rank.rank_tree_bound
