import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-! A sole repeated odd prime at high binary levels of a unitary perfect number.

This standalone proof adapts S. W. Graham's product bounds and @adammcarter's
project proof of the path-weight inequality. The project's residue argument due
to @sepivip and the parent reductions supply the Fermat divisor. The refinements
below give a compulsory small prime for every exceptional prime greater than
five. The final results concern every binary level from three onwards. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

namespace OMA.FermatBudgetScreen
open Finset
open scoped BigOperators

def tower (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let x := tower q t; (x*x)%q

theorem tower_eq (q t : ℕ) : tower q t = 2^(2^t)%q := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    simp only [tower,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

end OMA.FermatBudgetScreen

namespace OMA.FermatPaths
open Finset
open scoped BigOperators

def component (n p : ℕ) := 1+p^(n.factorization p)

theorem cop_two {p : ℕ} (hp : p.Prime) (gt : 2<p) : p.Coprime 2 :=
  hp.coprime_iff_not_dvd.mpr (fun d => (not_lt_of_ge (Nat.le_of_dvd (by decide) d)) gt)

theorem component_dvd {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mem : p∈n.primeFactors) : component n p∣2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
  exact Finset.dvd_prod_of_mem (component n) mem

theorem two_components {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mp : p∈n.primeFactors) (mq : q∈n.primeFactors) (ne : p≠q) :
    component n p * component n q∣2*n := by
  have sub : ({p,q} : Finset ℕ)⊆n.primeFactors :=
    Finset.insert_subset mp (Finset.singleton_subset_iff.mpr mq)
  have d := Finset.prod_dvd_prod_of_subset _ _ (component n) sub
  rw [Finset.prod_pair ne] at d
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
  exact d

theorem simple_component {n p : ℕ} (hn : n≠0) (mem : p∈n.primeFactors)
    (simple : ¬p^2∣n) : component n p=p+1 := by
  have prime := Nat.prime_of_mem_primeFactors mem
  have lo := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
  have hi : ¬2≤n.factorization p := fun h => simple ((prime.pow_dvd_iff_le_factorization hn).mpr h)
  simp only [component,show n.factorization p=1 by omega,pow_one,Nat.add_comm 1 p]

theorem member {n p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (mem : p∈n.primeFactors)
    (prime : r.Prime) (gt : 2<r) (d : r∣component n p) : r∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨prime,(cop_two prime gt).dvd_of_dvd_mul_left
    (d.trans (component_dvd perfect mem)),perfect.2.ne'⟩

theorem collision {n p q r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (mp : p∈n.primeFactors) (mq : q∈n.primeFactors) (ne : p≠q)
    (prime : r.Prime) (gt : 2<r) (d1 : r∣component n p) (d2 : r∣component n q) :
    r^2∣n := by
  apply ((cop_two prime gt).pow_left _).dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul d1 d2).trans (two_components perfect mp mq ne)

theorem two_member {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect perfect,perfect.2.ne'⟩

def Only (n z : ℕ) := ∀p : ℕ, p.Prime → 2<p → p^2∣n → p=z

theorem preserved_shift {n p : ℕ} (odd : Odd (n.factorization p)) :
    p+1∣component n p := by
  simpa only [component,one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow p 1

end OMA.FermatPaths

namespace OMA.FermatPaths
open Finset
open scoped BigOperators

theorem simple_at {n z p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (mem : p∈n.primeFactors) (odd_prime : 2<p) (ne : p≠z) : component n p=p+1 :=
  simple_component h.2.ne' mem (fun square => ne (only p (Nat.prime_of_mem_primeFactors mem) odd_prime square))

end OMA.FermatPaths

namespace OMA.FermatPaths
open Finset
open scoped BigOperators

theorem fermat_member {n q t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^t)=2^t) (qp : q.Prime) (gt : 2<q)
    (factor : q∣Nat.fermatNumber t) : q∈n.primeFactors := by
  have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) level
  have small : q∣1+2^(2^t) := by simpa only [Nat.fermatNumber,Nat.add_comm] using factor
  exact member h (two_member h) qp gt (by simpa only [component,Nat.factorization_def n Nat.prime_two] using small.trans upper)

end OMA.FermatPaths

namespace OMA.FermatPaths.UnknownPrime
open Finset
open scoped BigOperators

theorem fermat_witness {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (tl : 2≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    ∃q∈n.primeFactors,q.Prime ∧ q%3=2 ∧ 2^(t+2)<q ∧ q∣Nat.fermatNumber t := by
  have even : 2∣(2:ℕ)^t := dvd_pow_self 2 (by omega)
  have mod3 : (2^(2^t)+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,prime,div,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime div
  have kp : 0<k := by
    by_contra! no
    have eq : k=0 := by omega
    rw [eq,zero_mul,zero_add] at form
    exact prime.ne_one form
  have large := Nat.le_mul_of_pos_left (2^(t+2)) kp
  have floor := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2≤t+2)
  exact ⟨q,fermat_member h level prime (by omega) div,prime,res,by omega,div⟩

theorem misses {t r : ℕ} (computed : (OMA.FermatBudgetScreen.tower r t+1)%r≠0) :
    ¬r∣Nat.fermatNumber t := by
  intro divisor
  apply computed
  rw [OMA.FermatBudgetScreen.tower_eq,Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd divisor

end OMA.FermatPaths.UnknownPrime

namespace OMA.FermatPaths.UnknownPrime
open Finset
open scoped BigOperators

structure SmallCase (n z t : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  only : Only n z
  zm : z∈n.primeFactors
  large : 3<z
  cap : z≤2^(t+2)
  tl : 2≤t
  level : padicValNat 2 n%(2*2^t)=2^t

def SmallMissing (z t p : ℕ) := ∀{n : ℕ},SmallCase n z t → ¬p∣component n z

theorem small_three_missing (z t : ℕ) : SmallMissing z t 3 := by
  intro n C hit
  obtain ⟨q,qm,prime,qr,big,_⟩ := fermat_witness C.perfect C.tl C.level
  have zg := C.large
  have cap := C.cap
  have qs := simple_at C.perfect C.only qm (by omega) (by omega)
  have sq := collision C.perfect C.zm qm (by omega) Nat.prime_three (by decide) hit
    (show 3∣component n q by rw [qs]; omega)
  have eq := C.only 3 Nat.prime_three (by decide) sq
  omega

end OMA.FermatPaths.UnknownPrime

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem master_eight {m K K' : ℕ} {N P : Finset ℕ} {L : ℚ} (positiveK : 0<K) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 0 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    {B : ℚ} (nonneg : 0≤B)
    (leafCert : ∀Q : Finset ℕ,Q⊆P →
      (∀q∈Q,2∣q+1 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
        ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈N) →
      (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)))≤B)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * B ≤ L)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 8 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 257 / 256 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (L) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := positiveK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      B := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine leafCert _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0:ℚ)≤B := nonneg
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (B) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 257 / 256 := by
    have h2 : (2 : ℚ) ^ 8 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 8 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 257 / 256 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (B) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      L * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      257 / 256 * (L * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 257 / 256 * ((K' : ℚ) / K) *
          ((B) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 257 / 256 * ((K' : ℚ) / K * (B) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 257 / 256 * (L * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

theorem singleton_leaves {z : ℕ} (zp : z.Prime) (zg : 3<z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z}:Finset ℕ))
    {A : ℚ} (ha : 0≤A)
    (fiber : ∀Q : Finset ℕ,Q⊆L → (∀q∈Q,∃ k,1≤k ∧ q+1=2^k*z) →
      (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)))≤A) :
    (∏ q ∈ L, (((q:ℚ)+1)/((q:ℚ)-1)))≤A*((z:ℚ)^2/((z:ℚ)^2-3)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({z}:Finset ℕ)) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)

  let U := L.image (fun q => (q+1)/2^(q+1).factorization 2)
  let f (u : ℕ) : ℚ := ∏ q ∈ L.filter (fun q => (q+1)/2^(q+1).factorization 2=u), (((q:ℚ)+1)/((q:ℚ)-1))
  have fnn (u : ℕ) : 0≤f u := by
    apply Finset.prod_nonneg
    intro q mem
    have d := (hL q (Finset.mem_filter.mp mem).1).1
    have qpos : (1:ℚ)≤q := by exact_mod_cast (by omega : 1≤q)
    exact div_nonneg (by positivity) (by linarith)
  have fb (u : ℕ) (um : u∈U) : f u≤(u:ℚ)/((u:ℚ)-2) := by
    apply fiber_bound (h3 u um).1
    intro q mem
    obtain ⟨qm,eq⟩ := Finset.mem_filter.mp mem
    obtain ⟨_,_,k,form⟩ := hu q qm
    exact ⟨_,k,eq ▸ form⟩
  have fbz : f z≤A := by
    apply fiber _ (fun q mem => (Finset.mem_filter.mp mem).1)
    intro q mem
    obtain ⟨qm,eq⟩ := Finset.mem_filter.mp mem
    obtain ⟨_,_,k,form⟩ := hu q qm
    exact ⟨_,k,eq ▸ form⟩
  have exp_eq (u : ℕ) (um : u∈U) : u=z^(u.factorization z) := by
    obtain ⟨_,nonzero,nonone,only⟩ := h3 u um
    have factor := Nat.minFac_prime nonone
    have base : u.minFac=z := Finset.mem_singleton.mp (only _ factor (Nat.minFac_dvd _))
    have factors : u.primeFactors={z} := by
      ext q
      constructor
      · intro mem; exact only _ (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)
      · intro mem; have eq := Finset.mem_singleton.mp mem
        exact Nat.mem_primeFactors.mpr ⟨eq ▸ zp,eq ▸ base ▸ Nat.minFac_dvd u,nonzero⟩
    simpa only [factors,Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization nonzero
  let T := (U.erase z).image (fun u => u.factorization z)
  have big (j : ℕ) (jm : j∈T) : 2≤j := by
    obtain ⟨u,um,rfl⟩ := Finset.mem_image.mp jm
    have em := Finset.mem_of_mem_erase um
    have eq := exp_eq u em
    have nonone := (h3 u em).2.2.1
    have ne := Finset.ne_of_mem_erase um
    by_contra! small
    rcases (show u.factorization z=0 ∨ u.factorization z=1 by omega) with e|e <;> simp [e] at eq <;> contradiction
  have geom := geom_bound (z:=z) (c:=2) (v:=1) (by omega) T.card T 2 rfl
    (by have k := Nat.pow_le_pow_right (n:=z) (by omega) (show 1≤2 by decide); simp at k; omega) big
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat] at geom
  have transfer : (∏ u ∈ U.erase z, (u:ℚ)/((u:ℚ)-2)) =
      ∏ j ∈ T, ((z:ℚ)^j)/((z:ℚ)^j-2) := by
    rw [show (∏ j ∈ T, ((z:ℚ)^j)/((z:ℚ)^j-2)) =
      ∏ u ∈ U.erase z, ((z:ℚ)^(u.factorization z))/((z:ℚ)^(u.factorization z)-2) by
        apply Finset.prod_image
        intro a am b bm eq
        exact (exp_eq a (Finset.mem_of_mem_erase am)).trans ((congrArg (fun j : ℕ => z^j) eq).trans (exp_eq b (Finset.mem_of_mem_erase bm)).symm)]
    apply Finset.prod_congr rfl
    intro u um
    have eq : (u:ℚ)=(z:ℚ)^(u.factorization z) := by exact_mod_cast exp_eq u (Finset.mem_of_mem_erase um)
    rw [←eq]
  have others : (∏ u ∈ U.erase z, f u)≤(z:ℚ)^2/((z:ℚ)^2-3) := by
    refine (Finset.prod_le_prod (fun u _ => fnn u) (fun u um => fb u (Finset.mem_of_mem_erase um))).trans ?_
    rw [transfer]
    norm_num at geom ⊢
    exact geom
  change (∏u∈U,f u)≤_
  by_cases mem : z∈U
  · rw [← Finset.mul_prod_erase U f mem]
    exact mul_le_mul fbz others (Finset.prod_nonneg fun u _ => fnn u) ha
  · have empty : f z=1 := by
      have none : L.filter (fun q => (q+1)/2^(q+1).factorization 2=z)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q qm
        obtain ⟨m,eq⟩ := Finset.mem_filter.mp qm
        exact mem (Finset.mem_image.mpr ⟨q,m,eq⟩)
      simp [f,none]
    rw [Finset.erase_eq_of_notMem mem] at others
    rw [empty] at fbz
    exact (by simpa using mul_le_mul fbz others (Finset.prod_nonneg (s:=U) fun u _ => fnn u) ha)

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

def weight256 (z p : ℕ) : ℚ :=
  if p=3 then 4/3*(258/256) else
  if p=7 then 8/7*(14/13)*(104/102) else
  if p=13 then 14/13*(104/102) else
  if p=31 ∧ z=31 then 1 else
  ((p:ℚ)+1)/((p:ℚ)-1)

def root256 (z p : ℕ) : ℚ := if p=z then 1 else weight256 z p

theorem small_256_contradiction {m K K' z : ℕ} {P : Finset ℕ} {L B : ℚ}
    (zprime : z.Prime) (zg : 3<z) (pos : 0<K)
    (primes : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠z)
    (no : ∀p∈P,p≤256 → p%3≠2)
    (kernel : ∀p : ℕ,p.Prime → p∣K → p=z)
    (nonneg : 0≤B)
    (leafCert : ∀Q : Finset ℕ,Q⊆P →
      (∀q∈Q,2∣q+1 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈({z}:Finset ℕ)) →
      (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)))≤B)
    (mass : K≤K' ∧ (K':ℚ)/K*B≤L)
    (eqn : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (mh : 8 ≤ m)
    (close : 257/256*(root256 z 3*root256 z 7*root256 z 31*root256 z 127)*(2048/2047)*L<2) : False := by
  have bound (p : ℕ) (pm : p∈P) :
      1+1/(p:ℚ)≤weight256 z p ∧ weight256 z p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h3 : p=3
    · subst p; norm_num [weight256]
    by_cases h7 : p=7
    · subst p; norm_num [weight256]
    by_cases h13 : p=13
    · subst p; norm_num [weight256]
    have out : ¬(p=31 ∧ z=31) := by rintro ⟨rfl,rfl⟩; exact (primes _ pm).2.2 rfl
    simp only [weight256,if_neg h3,if_neg h7,if_neg h13,if_neg out]
    exact ⟨one_add_le_B (primes p pm).1.two_le,le_rfl⟩
  have hN : ∀w∈({z} : Finset ℕ),w.Prime ∧ 0≤w ∧ ({z}:Finset ℕ).card+3≤w := by
    intro w hw; obtain rfl := Finset.mem_singleton.mp hw; exact ⟨zprime,by omega,by simp; omega⟩
  have nr (p : ℕ) (pm : p∈P) : root256 z p=weight256 z p := if_neg (primes p pm).2.2
  have boundRoot (p : ℕ) (pm : p∈P) := bound p pm
  apply OMA.GrahamVariable.master_eight pos (fun p pm => ⟨(primes p pm).1,(primes p pm).2.1⟩)
    hN (fun p pp pd => Finset.mem_singleton.mpr (kernel p pp pd)) nonneg leafCert mass eqn mh (root256 z) (fun p pm => (nr p pm).symm ▸ bound p pm) _ _ close
  · intro p pm c cm div _ special
    rw [nr c cm] at special ⊢
    rw [nr p pm]
    by_cases h3 : c=3
    · subst c
      have low : 257≤p := by
        by_contra! small
        exact no p pm (by omega) (by omega)
      apply step_ge (t:=257) (by decide) low (bound p pm).2
      norm_num [weight256]
    by_cases h13 : c=13
    · subst c
      have low : 103≤p := by
        by_contra! small
        have nums : ∀i : Fin 103,i.val.Prime → 13∣i.val+1 → i.val%3≠2 → False := by decide +kernel
        exact nums ⟨p,small⟩ (primes p pm).1 div (no _ pm (by omega))
      apply step_ge (t:=103) (by decide) low (bound p pm).2
      norm_num [weight256]
    by_cases h7 : c=7
    · subst c
      by_cases n13 : p=13
      · subst p; norm_num [weight256]
      have low : 31≤p := by
        by_contra! small
        have nums : ∀i : Fin 31,i.val.Prime → 7∣i.val+1 → i.val=13 := by decide +kernel
        exact n13 (nums ⟨p,small⟩ (primes p pm).1 div)
      apply step_ge (t:=31) (by decide) low (bound p pm).2
      norm_num [weight256]
    have out : ¬(c=31 ∧ z=31) := by rintro ⟨rfl,rfl⟩; exact (primes _ cm).2.2 rfl
    exact False.elim (special (by simp [weight256,h3,h7,h13,out]))
  · have root_ge (p : ℕ) (base : 1≤weight256 z p) : 1≤root256 z p := by
      unfold root256
      split
      · exact le_rfl
      · exact base
    refine ⟨root_ge 3 (by norm_num [weight256]),root_ge 7 (by norm_num [weight256]),root_ge 31 ?_,root_ge 127 (by norm_num [weight256])⟩
    by_cases e : z=31
    · simp [weight256,e]
    · norm_num [weight256,e]

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

private theorem separated {u p q k j : ℕ} (small : p<q)
    (left : p+1=2^k*u) (right : q+1=2^j*u) : 2*p+1≤q := by
  have less : k<j := by
    by_contra! wrong
    have d := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) wrong)
    omega
  have d := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega))
  rw [pow_succ] at d
  nlinarith

def Bweight (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

def firstCap (z : ℕ) (S : Finset ℕ) : ℚ := (∏q∈S,Bweight q)*((512*(z:ℚ))/(512*z-4))

theorem fiber_screen (z : ℕ) (zg : 3<z) (S : Finset ℕ) (admit : ∀q∈S,2≤q)
    (screen : ∀ i : Fin 9, 1 ≤ i.val → (2^i.val*z-1).Prime → 2^i.val*z-1∈S)
    (Q : Finset ℕ) (prime : ∀q∈Q,q.Prime) (form : ∀q∈Q,∃k,1≤k ∧ q+1=2^k*z) :
    (∏ q ∈ Q, Bweight q)≤firstCap z S := by
  let small := Q.filter (fun q => q∈S)
  let large := Q.filter (fun q => q∉S)
  have inSmall : small⊆S := fun _ mem => (Finset.mem_filter.mp mem).2
  have nn (p : ℕ) (pg : 2≤p) : 1≤Bweight p := by
    have lower : (2:ℚ)≤p := by exact_mod_cast pg
    unfold Bweight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have finite : (∏q∈small,Bweight q)≤∏q∈S,Bweight q :=
    Finset.prod_le_prod_of_subset_of_one_le inSmall (fun p pm => (by decide : (0:ℚ)≤1).trans (nn p (admit p (inSmall pm)))) (fun p pm _ => nn p (admit p pm))
  have ge (q : ℕ) (qm : q∈large) : 512*z-1≤q := by
    obtain ⟨mem,off⟩ := Finset.mem_filter.mp qm
    obtain ⟨k,kp,eq⟩ := form q mem
    by_cases high : 9≤k
    · have d := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (n:=2) (by decide) high)
      omega
    · have e : 2^k*z-1=q := by omega
      exact False.elim (off (e ▸ screen ⟨k,by omega⟩ kp (e ▸ prime q mem)))
  have tail := tail_bound large.card large (512*z-1) rfl (by omega) ge
    (fun p pm q qm lt => by
      obtain ⟨k,_,ep⟩ := form p (Finset.mem_filter.mp pm).1
      obtain ⟨j,_,eq⟩ := form q (Finset.mem_filter.mp qm).1
      exact separated lt ep eq)
  have val : ((512*z-1:ℕ):ℚ)=512*(z:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [val] at tail
  have tl : (∏q∈large,Bweight q)≤(512*(z:ℚ))/(512*z-4) := by
    change (∏ q ∈ large, (((q:ℚ)+1)/((q:ℚ)-1)))≤_
    simpa only [sub_add_cancel,show ∀x : ℚ,x-1-3=x-4 by intro x; ring] using tail
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q∈S) Bweight]
  exact mul_le_mul finite tl (Finset.prod_nonneg fun p pm =>
    (by decide : (0:ℚ)≤1).trans (nn p (prime p (Finset.mem_filter.mp pm).1).two_le))
    (Finset.prod_nonneg fun p pm => (by decide : (0:ℚ)≤1).trans (nn p (admit p pm)))

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

def smallPrimes : Finset ℕ := {7,11,13,17,19,23,29,31,37,41}

def firstPrimes : ℕ → Finset ℕ
  | 7 => {13,223}
  | 11 => {43}
  | 13 => {103,1663}
  | 17 => {67,271,1087}
  | 19 => {37,151,607}
  | 23 => {367,1471}
  | 29 => {463}
  | 31 => {61,991,3967}
  | 37 => {73}
  | 41 => {163}
  | _ => ∅

def leafCap (z : ℕ) := firstCap z (firstPrimes z)*((z:ℚ)^2/((z:ℚ)^2-3))

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

theorem data256 :
    ∀ z ∈ smallPrimes, (∀ q ∈ firstPrimes z, 2 ≤ q) ∧
      (∀ i : Fin 9, 1 ≤ i.val → (2^i.val*z-1).Prime → 2^i.val*z-1∈firstPrimes z) ∧
      0 ≤ firstCap z (firstPrimes z) ∧ 0 ≤ leafCap z ∧
      257/256*(root256 z 3*root256 z 7*root256 z 31*root256 z 127)*(2048/2047)*
        ((1+1/(z:ℚ)^2)*leafCap z)<2 := by decide +kernel

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

theorem small_residue_prime {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (size : 5<z) (repeats : z^2∣n) (high : 8≤n.factorization 2) :
    ∃p∈n.primeFactors,2<p ∧ p≠z ∧ p≤256 ∧ p%3=2 := by
  by_contra! missing
  have zm : z∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans repeats,h.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter fun p => ¬p∈({z}:Finset ℕ)
  let K := z^(n.factorization z)
  have zp := Nat.prime_of_mem_primeFactors zm
  have zg : 3<z := by omega
  have good (p : ℕ) (mem : p∈P) : p.Prime ∧ p≠2 ∧ p≠z := by
    obtain ⟨raw,off⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase raw),Finset.ne_of_mem_erase raw,
      fun eq => off (Finset.mem_singleton.mpr eq)⟩
  have singles (p : ℕ) (mem : p∈n.primeFactors) (ne2 : p≠2) (off : p∉({z}:Finset ℕ)) :
      n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pg := pp.two_le
    have lo := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤n.factorization p := fun high => off (Finset.mem_singleton.mpr
      (only p pp (by omega) ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr high)))
    omega
  have fixed : (n.primeFactors.erase 2).filter (fun x => x∈({z}:Finset ℕ))={z} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    constructor
    · exact fun data => data.2
    · rintro rfl; exact ⟨⟨by omega,zm⟩,rfl⟩
  have E := kernel_balance (N:={z}) h (Nat.dvd_of_mem_primeFactors (two_member h)) singles
  rw [fixed] at E
  simp only [Finset.prod_singleton] at E
  have no (p : ℕ) (pm : p∈P) (cap : p≤256) : p%3≠2 := by
    have props := good p pm
    have pg := props.1.two_le
    exact missing p (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1) (by omega) props.2.2 cap
  have kernel (p : ℕ) (pp : p.Prime) (d : p∣K) : p=z := (Nat.prime_dvd_prime_iff_eq pp zp).mp (pp.dvd_of_dvd_pow d)
  have epos := zp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors zm)
  have exp := (zp.pow_dvd_iff_le_factorization h.2.ne').mp repeats
  have lowerK : z^2≤K := Nat.pow_le_pow_right (by omega) exp
  have zsq : 0<z^2 := by positivity
  have larger : (z:ℚ)^2≤K := by exact_mod_cast lowerK
  have ratio : ((1+K:ℕ):ℚ)/K≤1+1/(z:ℚ)^2 := by
    push_cast
    have pp : (0:ℚ)<z := by exact_mod_cast zp.pos
    have kk : (0:ℚ)<K := by exact_mod_cast (by omega : 0<K)
    rw [add_div,div_self kk.ne']
    linarith [one_div_le_one_div_of_le (sq_pos_of_pos pp) larger]

  by_cases small : z<43
  · have table : ∀ i : Fin 43, i.val.Prime → 5 < i.val → i.val∈smallPrimes := by decide +kernel
    have idx := table ⟨z,small⟩ zp size
    obtain ⟨admit,screen,nonneg,cap_nonneg,closes⟩ := data256 z idx
    have leafCert (Q : Finset ℕ) (sub : Q⊆P)
        (props : ∀q∈Q,2∣q+1 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈({z}:Finset ℕ)) :
        (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)))≤leafCap z := by
      apply singleton_leaves zp zg Q props nonneg
      intro V incl forms
      exact fiber_screen z zg (firstPrimes z) admit screen V (fun p mem => (good p (sub (incl mem))).1) forms
    exact small_256_contradiction (P:=P) (K:=K) (K':=1+K) zp zg (by omega) good no kernel
      cap_nonneg leafCert ⟨by omega,mul_le_mul_of_nonneg_right ratio cap_nonneg⟩ E high closes
  · have zq : (43:ℚ)≤z := by exact_mod_cast (by omega : 43≤z)
    have leafCert (Q : Finset ℕ) (_ : Q⊆P)
        (props : ∀q∈Q,2∣q+1 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈({z}:Finset ℕ)) :
        (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)))≤(z:ℚ)/((z:ℚ)-3) := by
      have bound := nleaf_bound (N:={z}) (fun x mem => by
        obtain rfl := Finset.mem_singleton.mp mem
        exact ⟨zp,by simp; omega⟩) Q props
      simpa [sub_sub,show (2:ℚ)+1=3 by norm_num] using bound
    have cap : (z:ℚ)/((z:ℚ)-3)≤43/40 := by
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    have ratioBound : ((1+K:ℕ):ℚ)/K≤1+1/43^2 := by
      have sq : (43:ℚ)^2≤(z:ℚ)^2 := pow_le_pow_left₀ (by norm_num) zq 2
      have d := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<43^2) sq
      linarith
    have positive : 0≤(z:ℚ)/((z:ℚ)-3) := div_nonneg (by linarith) (by linarith)
    apply small_256_contradiction (P:=P) (K:=K) (K':=1+K) zp zg (by omega) good no kernel
      (B:=(z:ℚ)/((z:ℚ)-3)) (L:=(1+1/43^2)*(43/40)) positive leafCert
      ⟨by omega,mul_le_mul ratioBound cap positive (by norm_num)⟩ E high
    have h3 : 3≠z := by omega
    have h7 : 7≠z := by omega
    have h31 : 31≠z := by omega
    by_cases eq : 127=z
    · subst z; norm_num [root256,weight256]
    · norm_num [root256,weight256,h3,h7,h31,Ne.symm h31,eq]

end OMA.GrahamVariable

namespace OMA.GrahamVariable
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.FermatPaths OMA.FermatPaths.UnknownPrime OMA.FermatBudgetScreen

private theorem factor_large {t q : ℕ} (tl : 3≤t) (qp : q.Prime) (res : q%3=2)
    (factor : q∣Nat.fermatNumber t) : 256<q := by
  by_cases high : 6≤t
  · obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp factor
    have pos : 0<k := by
      by_contra! no
      have eq : k=0 := by omega
      rw [eq,zero_mul,zero_add] at form
      exact qp.ne_one form
    have lower := Nat.le_mul_of_pos_left (2^(t+2)) pos
    have power := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 8≤t+2)
    omega
  · by_contra! small
    have check : ∀ s ∈ ({3,4,5}:Finset ℕ),∀ i : Fin 257, i.val.Prime → i.val%3=2 →
        (tower i.val s+1)%i.val≠0 := by decide +kernel
    have idx : t∈({3,4,5}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    exact misses (check t idx ⟨q,by omega⟩ qp res) factor

theorem all_fermat_singletons {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (large : 5<z) (repeats : z^2∣n) (tl : 3≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) :
    z∣Nat.fermatNumber t ∧ z%3=2 ∧ 256<z ∧ 2^(t+2)<z ∧ Even (n.factorization z) ∧
    (∀q : ℕ,q.Prime → q%3=2 → q∣Nat.fermatNumber t → q=z) ∧
    ∃p∈n.primeFactors,2<p ∧ p≤256 ∧ p%3=2 ∧ p≠z ∧ n.factorization p=1 := by
  have hv := Nat.mod_le (padicValNat 2 n) (2*2^t)
  rw [level] at hv
  have pow := Nat.pow_le_pow_right (n:=2) (by decide) tl
  have high : 8≤n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  obtain ⟨p,pm,pg,pz,cap,pr⟩ := small_residue_prime h only zp large repeats high
  have simple := simple_at h only pm pg pz
  have pc : 3∣component n p := by rw [simple]; omega
  have unique (q : ℕ) (qp : q.Prime) (qr : q%3=2) (f : q∣Nat.fermatNumber t) : q=z := by
    have big := factor_large tl qp qr f
    have qm := fermat_member h level qp (by omega) f
    by_contra ne
    have qs := simple_at h only qm (by omega) ne
    have sq := collision h pm qm (by omega) Nat.prime_three (by decide) pc (show 3∣component n q by rw [qs]; omega)
    have eq := only 3 Nat.prime_three (by decide) sq
    omega
  obtain ⟨q,qm,qp,qr,qbig,f⟩ := fermat_witness h (by omega) level
  obtain rfl := (unique q qp qr f).symm
  have even : Even (n.factorization z) := by
    rcases Nat.even_or_odd (n.factorization z) with yes|odd
    · exact yes
    have d := (by omega : 3∣z+1).trans (preserved_shift odd)
    have sq := collision h pm qm pz Nat.prime_three (by decide) pc d
    have eq := only 3 Nat.prime_three (by decide) sq
    omega
  have ep : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors pm
    have lower := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have upper : ¬2≤n.factorization p := fun e => pz (only p pp pg ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr e))
    omega
  exact ⟨f,qr,factor_large tl qp qr f,qbig,even,unique,p,pm,pg,cap,pr,pz,ep⟩

theorem all_odd_multiplicities {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (repeats : z^2∣n) (tl : 3≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) : Even (n.factorization z) := by
  by_cases large : 5<z
  · exact (all_fermat_singletons h only zp large repeats tl level).2.2.2.2.1
  have five : z=5 := by
    by_contra ne
    have eq : z=4 := by omega
    subst z; norm_num at zp
  subst z
  have zm : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self 5 (by decide : 2≠0)).trans repeats,h.2.ne'⟩
  have power := Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤t+2 by omega)
  have C : SmallCase n 5 t := ⟨h,only,zm,by decide,by omega,by omega,level⟩
  rcases Nat.even_or_odd (n.factorization 5) with yes|odd
  · exact yes
  · exact (small_three_missing 5 t C ((by decide : 3∣5+1).trans (preserved_shift odd))).elim

end OMA.GrahamVariable

#print axioms OMA.GrahamVariable.small_residue_prime
#print axioms OMA.GrahamVariable.all_fermat_singletons
#print axioms OMA.GrahamVariable.all_odd_multiplicities
