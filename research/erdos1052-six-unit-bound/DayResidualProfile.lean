import DayLocalProfile
import ExtendedSevenBases

/-! Reconstruct the full prime set from the peeled odd branch of @Raimo33
and @PastaPastaPasta. The original product and support lemmas are due to
@nocluetoday. The smaller-exponent sieve is in ExtendedSevenBases. -/
namespace OMA.OddResidualProfile
open scoped BigOperators
set_option maxRecDepth 64000

def fixed : Finset ℕ := {5,7,11,23,137,547}
def banned : Finset ℕ := {2,3,5,7,11,17,23,137,547}

/-- For odd m the factor 2^m+1 supplies a 3. Cancel it along with 547. -/
theorem odd_ledger {P : Finset ℕ} {m : ℕ} (odd : Odd m) (h547 : 547∈P)
    (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    (∏p∈P,(p+1))∣2^(m+1)*3^6*∏p∈P.erase 547,p := by
  have div : 3∣2^m+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2:ℕ) 1
  obtain ⟨v,hv⟩ := div
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [←prod] at E
  refine ⟨4*v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=1641) (by decide)
  calc
    1641*(2^(m+1)*3^6*∏p∈P.erase 547,p) =
      2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = 1641*((∏p∈P,(p+1))*(4*v)) := by rw [hv]; ring


/-- Reassemble the six fixed primes in the residual identity. -/
theorem restore {R : Finset ℕ} {v : ℕ} (good : ∀x∈R,x.Prime ∧ x∉banned)
    (res : (2^(v+13)+1)*(∏x∈R,(x+1))=2^v*10395*(∏x∈R,x)) :
    (2^(v+13)+1)*(1+3^7)*(∏p∈fixed∪R,(p+1)) =
    2^((v+13)+1)*3^7*(∏p∈fixed∪R,p) := by
  have sub : fixed ⊆ banned := by decide
  have dj : Disjoint fixed R := Finset.disjoint_left.mpr (fun _ inside mem => (good _ mem).2 (sub inside))
  rw [Finset.prod_union dj,Finset.prod_union dj]
  have up : (∏p∈fixed,(p+1)) = 6*8*12*24*138*548 := by decide
  have down : (∏p∈fixed,p) = 5*7*11*23*137*547 := by decide
  rw [up,down,show (v+13)+1=v+14 by omega,pow_add 2 v 14]
  calc
    _ = ((2^(v+13)+1)*(∏x∈R,(x+1)))*((1+3^7)*(6*8*12*24*138*548)) := by ring
    _ = _ := by rw [res]; ring

/-- All five displayed primes must occur in every residual set in the branch
with 17, 47, and 61 absent. The exponent has no assumed lower bound. -/
theorem five_forced {R : Finset ℕ} {v : ℕ} (good : ∀x∈R,x.Prime ∧ x∉banned)
    (odd : Odd (v+13))
    (res : (2^(v+13)+1)*(∏x∈R,(x+1))=2^v*10395*(∏x∈R,x))
    (no47 : 47∉R) (no61 : 61∉R) : ({13,19,31,37,43} : Finset ℕ) ⊆ R := by
  let P := fixed ∪ R
  let m := v+13
  have E := restore good res
  change (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*∏p∈P,p at E
  have fixedIn : fixed ⊆ P := Finset.subset_union_left
  have core : ({5,7,23,137,547} : Finset ℕ) ⊆ P := (by decide : _ ⊆ fixed).trans fixedIn
  have pr : ∀p∈P,p.Prime ∧ 3<p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (by decide +kernel : ∀p∈fixed,p.Prime ∧ 3<p) p h
    · obtain ⟨pprime, without⟩ := good p h
      refine ⟨pprime,?_⟩
      have low := pprime.two_le
      by_contra! small
      have pp : p=2 ∨ p=3 := by omega
      rcases pp with rfl|rfl <;> exact without (by decide)
  have large := OMA.SmallSevenExponents.balance_exponent pr E
  have ledger := odd_ledger odd (core (by decide)) E
  have full : (2^m+1)*(2188*(∏p∈P,(p+1)))=2^m*(4374*(∏p∈P,p)) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have strict : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full
    (B:=2^256) (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ m)) (by positivity) full
  have close : 2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*(∏p∈P,(p+1)) := by simpa only [Nat.mul_assoc] using near
  have n17 : 17∉P := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (by decide : 17∉fixed) h
    · exact (good _ h).2 (by decide)
  have n47 : 47∉P := fun h => no47 ((Finset.mem_union.mp h).resolve_left (by decide : 47∉fixed))
  have n61 : 61∉P := fun h => no61 ((Finset.mem_union.mp h).resolve_left (by decide : 61∉fixed))
  obtain ⟨_,p13,rest⟩ := OMA.SixUnitProfile.small_prime_alternatives pr core ⟨m+1,ledger⟩ strict close
  obtain ⟨p19,p31,_⟩ := rest.resolve_left n17
  obtain ⟨p37,either⟩ := OMA.SixUnitLocal.neither17nor61 pr core ⟨m+1,ledger⟩ strict close n17 n61
  have p43 := either.resolve_right n47
  have toR (p : ℕ) (yes : p∈P) (newPrime : p∉fixed) : p∈R := (Finset.mem_union.mp yes).resolve_left newPrime
  intro p h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> apply toR <;> first | assumption | decide

end OMA.OddResidualProfile

#print axioms OMA.OddResidualProfile.restore
#print axioms OMA.OddResidualProfile.five_forced
