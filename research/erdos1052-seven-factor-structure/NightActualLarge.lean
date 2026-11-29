import NightLargeFactor
import DayFinalFiveFermat
import NightCountTo2668
import NightCountTo11806
import NightCountTo315423
import NightCountTo452856
import NightCountTo650182

/-! The large companion prime is forced by the finite capacity of the shifted
prime factors below each bound. No external Fermat trial range is assumed. -/
namespace OMA.NightSeven
open Finset OMA.FermatPaths OMA.SeedBudgets

def companionBits : ℕ → ℕ
  | 20 => 2668
  | 24 => 11806
  | 33 => 315423
  | 34 => 452856
  | 35 => 650182
  | _ => 0

private theorem count_room (b t c : ℕ) (small : OMA.PrimeReceipts.countFrom 0 (b+1)≤c)
    (num : b*(c+7)≤2^t) : b*((exponentPool b).card+7)≤2^t := by
  have eq : (exponentPool b).card=OMA.PrimeReceipts.countFrom 0 (b+1) := by
    simp only [exponentPool,OMA.PrimeReceipts.countFrom,Nat.zero_add,Nat.count_eq_card_filter_range]
  rw [eq]
  exact (Nat.mul_le_mul_left b (Nat.add_le_add_right small 7)).trans num

attribute [local irreducible] OMA.PrimeReceipts.countFrom exponentPool

theorem capacity_room {t : ℕ} (idx : t∈OMA.FiveTrials.five) :
    companionBits t*((exponentPool (companionBits t)).card+7)≤2^t := by
  simp only [OMA.FiveTrials.five,mem_insert,mem_singleton] at idx
  rcases idx with rfl|rfl|rfl|rfl|rfl
  · rw [show companionBits 20=2668 by rfl]
    exact count_room 2668 20 386 OMA.PrimeReceipts.NightCountTo2668.result (by decide)
  · rw [show companionBits 24=11806 by rfl]
    exact count_room 11806 24 1414 OMA.PrimeReceipts.NightCountTo11806.result (by decide)
  · rw [show companionBits 33=315423 by rfl]
    exact count_room 315423 33 27226 OMA.PrimeReceipts.NightCountTo315423.result (by decide)
  · rw [show companionBits 34=452856 by rfl]
    exact count_room 452856 34 37929 OMA.PrimeReceipts.NightCountTo452856.result (by decide)
  · rw [show companionBits 35=650182 by rfl]
    exact count_room 650182 35 52839 OMA.PrimeReceipts.NightCountTo650182.result (by decide)

theorem actual_large_companion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ∃t∈OMA.FiveTrials.five,padicValNat 2 n%(2*2^t)=2^t ∧
      ∃z∈n.primeFactors,∃q∈n.primeFactors, z≠q ∧ z%3=2 ∧ q%3=1 ∧
      2^(t+21)<z ∧ z≤2^69 ∧ 2^(companionBits t)<q ∧
      z∣Nat.fermatNumber t ∧ q∣Nat.fermatNumber t := by
  obtain ⟨t,idx,level,z,zm,_,_,_,zr,_,low,cap,_,zf,_⟩ := OMA.Gap69.actual_two_factors h onlyThree seven
  have tl : 20≤t := by simp only [OMA.FiveTrials.five,mem_insert,mem_singleton] at idx; omega
  obtain ⟨q,qm,qf,big⟩ := large_factor h onlyThree seven tl level (capacity_room idx)
  have bits : 69≤companionBits t := by
    simp only [OMA.FiveTrials.five,mem_insert,mem_singleton] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl <;> decide
  have gt := (Nat.pow_le_pow_right (n:=2) (by decide) bits).trans_lt big
  have diff : z≠q := by omega
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  have card := (actual_seed_ledger h onlyThree seven high).1
  obtain ⟨one,single⟩ := card_eq_one.mp card
  have fd : Nat.fermatNumber t∣2^(padicValNat 2 n)+1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul level
  have unique (p : ℕ) (pm : p∈n.primeFactors) (pf : p∣Nat.fermatNumber t) (res : p%3=2) : p=one := by
    have mem : p∈Exceptional (padicValNat 2 n) := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pm,pf.trans fd,by positivity⟩,res⟩
    rwa [single,mem_singleton] at mem
  have n2 : q%3≠2 := fun res => diff ((unique z zm zf zr).trans (unique q qm qf res).symm)
  have n0 : q%3≠0 := by
    intro eq
    have ident := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors qm)).mp (Nat.dvd_of_mod_eq_zero eq)
    omega
  exact ⟨t,idx,level,z,zm,q,qm,diff,zr,by omega,low,cap,big,zf,qf⟩

end OMA.NightSeven
#print axioms OMA.NightSeven.capacity_room
#print axioms OMA.NightSeven.actual_large_companion
