import SeedDeletion
import ExtendedSevenBases

/-! A product bound for a smaller allowance gives a size cap on any
distinguished seed whose successor consumes the missing factors of three.
The algebra generalizes @nocluetoday's deleted_divisibility. -/
namespace OMA.SeedBudgets
open scoped BigOperators

def Balance (m : ℕ) (P : Finset ℕ) :=
  (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*(∏p∈P,p)
def base : Finset ℕ := {5,7,23,137,547}
def Bound (allowance d : ℕ) := ∀P : Finset ℕ, (∀p∈P,p.Prime ∧ 3<p) → base⊆P →
  (∃b : ℕ,(∏p∈P,(p+1))∣2^b*allowance*(∏p∈P.erase 547,p)) →
  2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
  (d+1)*2188*(∏p∈P,(p+1))<d*4374*(∏p∈P,p)

theorem deleted {P : Finset ℕ} {m q c a : ℕ} (hq : q∈P) (pos : 0<q)
    (retain : 547∈P.erase q) (seed : q∣2^m+1) (shift : c∣q+1)
    (split : c*a=3^7) (E : Balance m P) :
    (∏p∈P.erase q,(p+1)) ∣ 2^(m+1)*a*(∏p∈(P.erase q).erase 547,p) := by
  have hshift := Finset.mul_prod_erase P (fun p : ℕ => p+1) hq
  have hqprod := Finset.mul_prod_erase P (fun p : ℕ => p) hq
  have h547 := Finset.mul_prod_erase (P.erase q) (fun p : ℕ => p) retain
  change (q+1)*(∏p∈P.erase q,(p+1)) = _ at hshift
  change q*(∏p∈P.erase q,p)=_ at hqprod
  change 547*(∏p∈(P.erase q).erase 547,p)=_ at h547
  unfold Balance at E
  rw [←hshift,←hqprod,←h547] at E
  obtain ⟨k,hk⟩ := seed
  obtain ⟨v,hv⟩ := shift
  rw [hk,hv] at E
  have cp : 0<c := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at split
    norm_num at split
  refine ⟨4*k*v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=q*547*c) (by positivity)
  calc
    _ = 2^(m+1)*(c*a)*(q*(547*∏p∈(P.erase q).erase 547,p)) := by ring
    _ = (q*k)*(1+3^7)*(c*v*(∏p∈P.erase q,(p+1))) := by rw [split]; exact E.symm
    _ = _ := by ring

theorem seed_cap {P : Finset ℕ} {m q c a d : ℕ} (gap : Bound a d)
    (pr : ∀p∈P,p.Prime ∧ 3<p) (fixed : base⊆P) (hq : q∈P) (outside : 547<q)
    (seed : q∣2^m+1) (shift : c∣q+1) (split : c*a=3^7) (E : Balance m P)
    (small : d*(d+2) ≤ 2^256) : q≤d := by
  have remain : base ⊆ P.erase q := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_,fixed hp⟩
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have pos := (pr q hq).1.pos
  have ledger := deleted hq pos (remain (by decide)) seed shift split E
  have big := OMA.SmallSevenExponents.balance_exponent pr E
  have enough := small.trans (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ m))
  have hs := Finset.mul_prod_erase P (fun p : ℕ => p+1) hq
  have hz := Finset.mul_prod_erase P (fun p : ℕ => p) hq
  change (q+1)*(∏p∈P.erase q,(p+1))=_ at hs
  change q*(∏p∈P.erase q,p)=_ at hz
  unfold Balance at E
  rw [←hs,←hz,pow_succ] at E
  let A := 2188*(∏p∈P.erase q,(p+1))
  let B := 4374*(∏p∈P.erase q,p)
  have eq : (2^m+1)*(q+1)*A=2^m*q*B := by
    dsimp only [A,B]
    calc
      _ = (2^m+1)*(1+3^7)*((q+1)*(∏p∈P.erase q,(p+1))) := by ring
      _ = _ := E.trans (by ring)
  have positive : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have strict := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.below_ratio positive eq
  have far := gap (P.erase q) (fun p hp => pr p (Finset.mem_of_mem_erase hp)) remain ⟨m+1,ledger⟩ strict
  exact OMA.SevenSeedSize.exact_size (by positivity) pos enough eq (by simpa only [A,B,Nat.mul_assoc] using far)

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.deleted
#print axioms OMA.SeedBudgets.seed_cap
