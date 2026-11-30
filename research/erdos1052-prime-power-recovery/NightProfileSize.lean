import NightPowerfulPart

/-! An explicit bound on the whole number and all its single odd prime factors
in terms of the repeated-prime input. -/
namespace OMA.PerfectRecovery
open Finset OMA.SquarefreeRecovery
open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le factorization_ppart)

def primeLimit (k : ℕ) : ℕ :=
  let c := withTwo k
  largest (unitarySum c / (2*c).gcd (unitarySum c))

private theorem profile_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    fixedProduct n = withTwo (powerfulPart n) ∧ fixedSigma n = unitarySum (withTwo (powerfulPart n)) := by
  have found := fromPowerfulPart_iff.mpr ⟨h,rfl⟩
  have both := completeTrial_iff.mp (Option.filter_eq_some_iff.mp found).1
  exact ⟨both.1,both.2.1⟩

private theorem exact_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    fixedProduct n * denominator (singles n) = n := by
  have trial := completeTrial_iff.mpr ⟨rfl,rfl,h⟩
  unfold completeTrial at trial
  rw [recover_singles h] at trial
  change (if validProfile (fixedProduct n) (fixedSigma n) (fixedProduct n * denominator (singles n))
    then some (fixedProduct n * denominator (singles n)) else none) = some n at trial
  split at trial <;> simpa using trial

theorem greatest_single {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ne : (singles n).Nonempty) :
    (singles n).max' ne = primeLimit (powerfulPart n) := by
  have cp : 0<fixedProduct n := Finset.prod_pos (fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
  have sp : 0<fixedSigma n := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨odd,shape⟩ := (recover_iff _ _ _ (Nat.mul_pos (by decide) cp) sp).mp (recover_singles h)
  have eq := (forced (Nat.mul_pos (by decide) cp) sp odd shape ne).symm
  dsimp only [primeLimit]
  rw [←(profile_data h).2,←(profile_data h).1]
  exact eq

private theorem singles_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (singles n).card ≤ (fixedProduct n).factorization 2 + 1 := by
  have sub : singles n ⊆ n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    obtain ⟨mem,no⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,fun e => no (Or.inl e)⟩
  have two : 2∈fixed n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩,Or.inl rfl⟩
  have value : (fixedProduct n).factorization 2 = n.factorization 2 :=
    (factorization_ppart (filter_subset (keep n) n.primeFactors) 2).trans (if_pos two)
  rw [value,Nat.factorization_def n Nat.prime_two]
  exact (card_le_card sub).trans (card_odd_primeFactors_le h)

theorem whole_size {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let c := withTwo (powerfulPart n)
    n ≤ c * (max 1 (primeLimit (powerfulPart n)))^(c.factorization 2+1) := by
  let b := max 1 (primeLimit (powerfulPart n))
  have bound : ∀p∈singles n, p ≤ b := by
    intro p hp
    have ne : (singles n).Nonempty := ⟨p,hp⟩
    exact (le_max' _ _ hp).trans ((greatest_single h ne).le.trans (le_max_right ..))
  have product : denominator (singles n) ≤ b^(singles n).card := by
    simpa [denominator] using (Finset.prod_le_prod' (f:=id) (g:=fun _ => b) bound)
  let c := fixedProduct n
  have pos : 0 < b := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  have total := Nat.mul_le_mul_left c (product.trans (Nat.pow_le_pow_right pos (singles_count h)))
  rw [show c * denominator (singles n) = n from exact_product h] at total
  simpa only [c,b,(profile_data h).1] using total

theorem single_le_base {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ singles n) :
    p ≤ fixedProduct n+1 := by
  let S := singles n
  have ne : S.Nonempty := ⟨p,hp⟩
  let q := S.max' ne
  have cp : 0<fixedProduct n := Finset.prod_pos (fun t ht =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).pos)
  have sp : 0<fixedSigma n := Finset.prod_pos (fun _ _ => by positivity)
  have ap := Nat.mul_pos (by decide : 0<2) cp
  obtain ⟨odd,shape⟩ := (recover_iff _ _ _ ap sp).mp (recover_singles h)
  obtain ⟨d,_⟩ := largest_factor ne odd (Nat.gcd_div_gcd_div_gcd_of_pos_left ap) ((normalize ap S).mpr shape)
  have raw : q∣fixedSigma n := dvd_trans d
    ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_right (2*fixedProduct n) (fixedSigma n))).symm⟩
  have prime := (odd q (max'_mem _ _)).1
  obtain ⟨r,hr,div⟩ := (prime.prime.dvd_finsetProd_iff (fun t => 1+t^n.factorization t)).mp raw
  have sub : r^n.factorization r ∣ fixedProduct n := Finset.dvd_prod_of_mem _ hr
  have qr := Nat.le_of_dvd (by positivity : 0<1+r^n.factorization r) div
  have pq : p ≤ q := le_max' S p hp
  have rc := Nat.le_of_dvd cp sub
  omega

theorem size_in_base {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let c := withTwo (powerfulPart n)
    n ≤ c*(c+1)^(c.factorization 2+1) := by
  let c := fixedProduct n
  have bound : denominator (singles n) ≤ (c+1)^(singles n).card := by
    simpa [denominator] using (Finset.prod_le_prod' (f:=id) (g:=fun _ => c+1) (fun _ hp => single_le_base h hp))
  have total := Nat.mul_le_mul_left c (bound.trans (Nat.pow_le_pow_right (Nat.succ_pos c) (singles_count h)))
  rw [show c * denominator (singles n) = n from exact_product h] at total
  simpa only [c,(profile_data h).1] using total

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.greatest_single
#print axioms OMA.PerfectRecovery.whole_size
#print axioms OMA.PerfectRecovery.single_le_base
#print axioms OMA.PerfectRecovery.size_in_base
