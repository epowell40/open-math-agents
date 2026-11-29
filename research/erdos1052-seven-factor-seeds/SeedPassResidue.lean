import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-! A prime divisor forced by the odd factor of the unitary balance. The
square-root argument extends Mathlib's Fermat-prime divisor lemma to any
multiple of the relevant power of two. -/

namespace OMA.SevenSeedResidue
open ZMod

theorem stronger_residue {m s q : ℕ} (hm : 0 < m) (hs : 2 ≤ s) (multiple : 2^s ∣ m)
    (prime : q.Prime) (div : q ∣ 2^m+1) : q%2^(s+2)=1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp div)
  obtain ⟨v,hv⟩ := multiple
  have split : q ∣ (2^v)^(2^s)+1 := by
    rw [← pow_mul,Nat.mul_comm v,← hv]
    exact div
  obtain ⟨c,form⟩ := Nat.pow_pow_add_primeFactors_one_lt prime hq2 split
  obtain ⟨w,hw⟩ := (pow_dvd_pow 2 (by omega : 3 ≤ s+1) : (2:ℕ)^3 ∣ 2^(s+1))
  have mod8 : q%8=1 := by
    have mul : q=8*(c*w)+1 := by rw [form,hw]; ring
    omega
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨a,ha⟩ := (exists_sq_eq_two_iff hq2).mpr (Or.inl mod8)
  have root : (a^v)^2=(2:ZMod q)^v := by
    rw [← pow_mul,Nat.mul_comm v,pow_mul,pow_two,← ha]
  have next : q ∣ (a^v).val^(2^(s+1))+1 := by
    rw [← natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at split ⊢
    push_cast at split
    rw [natCast_val,ZMod.cast_id,pow_succ',pow_mul,root]
    exact split
  obtain ⟨k,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt prime hq2 next
  have one : 1 < 2^(s+2) := Nat.one_lt_pow (by omega) (by decide)
  rw [eq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt one]

/-- The unitary seed has at least one prime in both required residue classes. -/
theorem exists_seed {m s : ℕ} (hm : 0 < m) (hs : 2 ≤ s) (multiple : 2^s ∣ m) :
    ∃q : ℕ, q.Prime ∧ q ∣ 2^m+1 ∧ q%3=2 ∧ q%2^(s+2)=1 := by
  obtain ⟨d,hd⟩ := (pow_dvd_pow 2 (by omega : 1 ≤ s)).trans multiple
  have mod3 : (2^m+1)%3=2 := by
    have h := ((by decide : (4:ℕ)≡1 [MOD 3]).pow d).add (Nat.ModEq.refl 1)
    rw [hd,pow_mul]
    change (4^d+1)%3=(1^d+1)%3 at h
    change (4^d+1)%3=2
    exact h.trans (by norm_num)
  obtain ⟨q,pr,dv,three⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  exact ⟨q,pr,dv,three,stronger_residue hm hs multiple pr dv⟩

/-- The modulus-32 calculation asks only for one prime of this residue
class, regardless of its size and its Fermat level. -/
def seven32 : Prop := ∀ P : Finset ℕ,
  (∀p∈P,p.Prime ∧ 3<p) → ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) →
  (∃q∈P,q%32=1 ∧ q%3=2) → 2188*(∏p∈P,(p+1))<4374*∏p∈P,p →
  (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*∏p∈P,p

theorem eight_exponent (gap : seven32) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=7)
    (eight : 8∣padicValNat 2 n) : padicValNat 2 n<69 := by
  obtain ⟨P,pr,h3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance perfect onlyThree exp
  generalize hm : padicValNat 2 n = m at eight E ⊢
  by_contra! large
  obtain ⟨core,primes,allSeeds⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.support_points pr h3 (by omega) E
  obtain ⟨q,pq,dq,q3,q32⟩ := exists_seed (s:=3) (by omega : 0 < m) (by decide) eight
  change q%32=1 at q32
  have member := allSeeds q pq (by omega) (by omega) dq
  have ledger := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.full_divisibility (core (by decide)) E
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    rw [pow_succ] at E
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := gap P primes core ⟨m+1,ledger⟩ ⟨q,member,q32,q3⟩ below
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full (B:=2^69) (Nat.pow_le_pow_right (by decide) large) (by positivity) full
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.SevenSeedResidue
#print axioms OMA.SevenSeedResidue.stronger_residue
#print axioms OMA.SevenSeedResidue.exists_seed
#print axioms OMA.SevenSeedResidue.eight_exponent
