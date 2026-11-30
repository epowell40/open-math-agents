import NightQuadShape
import NightSeedForcing

/-! Further restrict the repeated part using the mandatory odd repeated
factors at exponents sixteen and eighteen. -/
namespace OMA.PerfectRecovery
open Finset

def scaledBy (k scale : ℕ) : Prop := ∃ a b : ℕ, 0<a ∧ 0<b ∧ k=scale*(a^2*b^3)

private theorem parts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∃ A B : ℕ, 0<A ∧ 0<B ∧ powerfulPart n=A^2*B^3 ∧
    ∀ p, p.Prime → 2≤n.factorization p →
      p^((n.factorization p-3*(n.factorization p%2))/2)∣A ∧ p^(n.factorization p%2)∣B := by
  let P := repeatedPrimes n
  let x (p : ℕ) := (n.factorization p-3*(n.factorization p%2))/2
  let y (p : ℕ) := n.factorization p%2
  let A := ∏p∈P,p^(x p)
  let B := ∏p∈P,p^(y p)
  have facts {p : ℕ} (hp : p∈P) : p.Prime ∧ 2≤n.factorization p := by
    obtain ⟨mem,ne⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨prime,by omega⟩
  refine ⟨A,B,prod_pos (fun p hp=>Nat.pow_pos (facts hp).1.pos),prod_pos (fun p hp=>Nat.pow_pos (facts hp).1.pos),?_,?_⟩
  · dsimp only [A,B]
    rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p mem
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    have := (facts mem).2
    dsimp [x,y]
    omega
  · intro p prime high
    have dv : p∣n := Nat.dvd_of_factorization_pos (by omega)
    have mem : p∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv,h.2.ne'⟩,by omega⟩
    exact ⟨Finset.dvd_prod_of_mem (fun q=>q^(x q)) mem, Finset.dvd_prod_of_mem (fun q=>q^(y q)) mem⟩

private theorem extract {k A B c d : ℕ} (ap : 0<A) (bp : 0<B) (eq : k=A^2*B^3)
    (div1 : c∣A) (div2 : d∣B) : scaledBy k (c^2*d^3) := by
  obtain ⟨a,ha⟩ := div1
  obtain ⟨b,hb⟩ := div2
  refine ⟨a,b,Nat.pos_of_ne_zero (by rintro rfl; simp_all),Nat.pos_of_ne_zero (by rintro rfl; simp_all),?_⟩
  rw [eq,ha,hb]
  ring

private theorem odd_scales {n p j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2=2*j) (jpos : 0<j) (prime : p.Prime) (odd : p≠2)
    (repeated : 2≤n.factorization p) :
    scaledBy (powerfulPart n) ((2^j*p)^2) ∨ scaledBy (powerfulPart n) ((2^j)^2*p^3) := by
  obtain ⟨A,B,ap,bp,eq,access⟩ := parts h
  have two := (access 2 Nat.prime_two (by omega)).1
  have bi : 2^j∣A := by simpa [binary,Nat.mul_comm] using two
  obtain ⟨da,db⟩ := access p prime repeated
  by_cases three : n.factorization p=3
  · have pb : p∣B := by simpa [three] using db
    exact Or.inr (extract ap bp eq bi pb)
  · have exponent : 1≤(n.factorization p-3*(n.factorization p%2))/2 := by omega
    have pa : p∣A := (dvd_pow_self p (by omega : (n.factorization p-3*(n.factorization p%2))/2 ≠0)).trans da
    have cop := ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm odd)).pow_left j
    exact Or.inl (by simpa using extract ap bp eq (cop.mul_dvd_of_dvd_of_dvd bi pa) (one_dvd B))

theorem high_family {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (high : 20≤n.factorization 2)
    (no21 : n.factorization 2≠21) : scaledBy (powerfulPart n) 1048576 := by
  obtain ⟨A,B,ap,bp,eq,access⟩ := parts h
  have two := (access 2 Nat.prime_two (by omega)).1
  have floor : 10≤(n.factorization 2-3*(n.factorization 2%2))/2 := by omega
  have dv : 1024∣A := (pow_dvd_pow 2 floor).trans two
  exact extract ap bp eq dv (one_dvd B)

theorem sixteen_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ex : n.factorization 2=16) :
    scaledBy (powerfulPart n) (65536*65537^2) ∨ scaledBy (powerfulPart n) (65536*65537^3) := by
  exact odd_scales (j:=8) h ex (by decide) (by norm_num1) (by decide) (OMA.SeedForcing.sixteen h ex)

theorem eighteen_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ex : n.factorization 2=18) :
    (scaledBy (powerfulPart n) (262144*5^2) ∨ scaledBy (powerfulPart n) (262144*5^3)) ∨
    (scaledBy (powerfulPart n) (262144*109^2) ∨ scaledBy (powerfulPart n) (262144*109^3)) := by
  rcases OMA.SeedForcing.eighteen h ex with five|hundred
  · exact Or.inl (odd_scales (j:=9) h ex (by decide) (by decide) (by decide) five)
  · exact Or.inr (odd_scales (j:=9) h ex (by decide) (by decide) (by decide) hundred)

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.high_family
#print axioms OMA.PerfectRecovery.sixteen_families
#print axioms OMA.PerfectRecovery.eighteen_families
