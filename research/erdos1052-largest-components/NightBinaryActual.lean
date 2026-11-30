import NightBinaryMeaning
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Apply the bounded search to the actual odd prime powers of a unitary perfect number. -/
namespace OMA.BinarySearch
open Finset OMA.SquarefreeRecovery

theorem charge_dvd {q : ℕ} (odd : Odd q) : 2^(charge q)∣q+1 := by
  have rem := Nat.odd_iff.mp odd
  unfold charge
  split_ifs with h16 h8 h4
  · exact Nat.dvd_of_mod_eq_zero h16
  · exact Nat.dvd_of_mod_eq_zero h8
  · exact Nat.dvd_of_mod_eq_zero h4
  · simp only [pow_one]; omega

theorem actual {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pass : check (n.factorization 2)=true) :
    recognised n=true := by
  let m := n.factorization 2
  let P := n.primeFactors.erase 2
  let v (p : ℕ) := p^(n.factorization p)
  let S := P.image v
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have facts (p) (mem : p∈P) : p.Prime ∧ p≠2 ∧ 0<n.factorization p := by
    obtain ⟨ne,pf⟩ := mem_erase.mp mem
    have prime := Nat.prime_of_mem_primeFactors pf
    exact ⟨prime,ne,prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)⟩
  have inj : Set.InjOn v ↑P := by
    intro p hp q hq eq
    obtain ⟨pr,_,e⟩ := facts p hp
    have dvd : p∣v p := dvd_pow_self p e.ne'
    rw [eq] at dvd
    exact (Nat.prime_dvd_prime_iff_eq pr (facts q hq).1).mp (pr.dvd_of_dvd_pow dvd)
  have prodV : denominator S=∏p∈P,v p := Finset.prod_image inj
  have prodN : numerator S=∏p∈P,(v p+1) := Finset.prod_image inj
  have product : 2^m * denominator S=n := by
    rw [prodV]
    exact (Finset.mul_prod_erase n.primeFactors v two).trans (Nat.prod_factorization_pow_eq_self h.2.ne')
  have sum : (2^m+1)*numerator S=2*n := by
    rw [prodN]
    have all := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
    simp only [Nat.add_comm 1] at all
    exact (Finset.mul_prod_erase n.primeFactors (fun p=>v p+1) two).trans all
  have odd (q) (mem : q∈S) : Odd q := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact ((facts p hp).1.odd_of_ne_two (facts p hp).2.1).pow
  have pow_dvd : 2^(∑q∈S,charge q)∣numerator S := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q mem=>charge_dvd (odd q mem))
  have budget : ∑q∈S,charge q ≤ m+1 := by
    have divides : 2^(∑q∈S,charge q) ∣ 2*n := sum ▸ dvd_mul_of_dvd_right pow_dvd _
    have limit := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp divides
    simpa [Nat.factorization_mul (by decide : (2:ℕ)≠0) h.2.ne',Nat.prime_two.factorization_self,m,Nat.add_comm] using limit
  have valid : Admissible S 1 1 (m+1) := by
    constructor
    · intro q mem
      obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
      obtain ⟨prime,_,e⟩ := facts p hp
      have low := Nat.pow_le_pow_right prime.pos (show 1≤n.factorization p from e)
      simpa [v] using prime.one_lt.trans_le (by simpa using low : p≤p^n.factorization p)
    · exact odd
    · simp
    · intro p hp q hq ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      have unequal : x≠y := fun eq=>ne (congrArg v eq)
      exact (((Nat.coprime_primes (facts x hx).1 (facts y hy).1).mpr unequal).pow_left _).pow_right _
    · exact budget
  have ratio : fits (2^(m+1)) (2^m+1) S := by
    unfold fits
    rw [sum,pow_succ,←product]
    ring
  have done := walk_sound valid (small_card valid) (Nat.pow_pos (by decide : 0<2)) (Nat.succ_pos (2^m)) ratio pass
  change recognised (2^m*1*denominator S)=true at done
  rw [Nat.mul_one,product] at done
  exact done

end OMA.BinarySearch
#print axioms OMA.BinarySearch.actual
