import DayTwelveRepeated
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-! Apply the project's 5-chain theorem to a large singleton and trace the
single factor of three through the simple prime 5. -/
namespace OMA.FermatPaths
open Finset

theorem singleton_five_chain {n z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (prime : z.Prime) (large : 2100≤z) (high : 9<padicValNat 2 n) :
    5∣n ∧ 7∣n ∧ ∃p : ℕ,p.Prime ∧ p∣n ∧ p≠z ∧ 5∣p+1 := by
  have admit : ∀w∈({z} : Finset ℕ),w.Prime ∧ 128≤w ∧ ({z}:Finset ℕ).card+3≤w := by
    intro w h
    rw [Finset.mem_singleton] at h
    subst w
    exact ⟨prime,by omega,by simp; omega⟩
  have mass : ∏w∈({z} : Finset ℕ), (((w : ℚ)+1)/((w:ℚ)-2-(({z}:Finset ℕ).card:ℚ))) ≤ 2101/2097 := by
    simp only [Finset.card_singleton,Nat.cast_one,Finset.prod_singleton]
    have hz : (2100:ℚ)≤z := by exact_mod_cast large
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith
  have simple (p : ℕ) (mem : p∈n.primeFactors) (ne2 : p≠2) (out : p∉({z}:Finset ℕ)) :
      n.factorization p=1 := by
    have pr := Nat.prime_of_mem_primeFactors mem
    have gt := pr.two_le
    have lo := pr.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤n.factorization p := fun hd => out (Finset.mem_singleton.mpr
      (only p pr (by omega) ((pr.pow_dvd_iff_le_factorization perfect.2.ne').mpr hd)))
    omega
  by_contra missing
  have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.two_adic_le_nine_of_no_five_chain
    perfect admit mass simple (by
      intro five seven p prime mem outside shift
      exact missing ⟨five,seven,p,prime,mem,fun e => outside (Finset.mem_singleton.mpr e),shift⟩)
  omega

theorem simple_at {n z p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (mem : p∈n.primeFactors) (odd_prime : 2<p) (ne : p≠z) : component n p=p+1 :=
  simple_component h.2.ne' mem (fun square => ne (only p (Nat.prime_of_mem_primeFactors mem) odd_prime square))

theorem unique_small_residue {n z q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (large : 2100≤z) (five : 5∣n) (mem : q∈n.primeFactors) (gt : 2<q)
    (res : q%3=2) : q=5 ∨ q=z := by
  by_contra! outside
  obtain ⟨ne5,nez⟩ := outside
  have mf : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,h.2.ne'⟩
  have f5 := simple_at h only mf (by decide) (by omega)
  have fq := simple_at h only mem gt nez
  have sq := collision h mem mf ne5 Nat.prime_three (by decide)
    (show 3∣component n q by rw [fq]; omega) (show 3∣component n 5 by rw [f5]; decide)
  have eq := only 3 Nat.prime_three (by decide) sq
  omega

theorem no_five_in_repeated_component {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (memz : z∈n.primeFactors) (large : 2100≤z) (high : 9<padicValNat 2 n) :
    ¬5∣component n z := by
  obtain ⟨_,_,p,prime,dv,ne,shift⟩ := singleton_five_chain h only (Nat.prime_of_mem_primeFactors memz) large high
  have mp : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,dv,h.2.ne'⟩
  have gt : 2<p := by
    have lo := prime.two_le
    by_contra! low
    have eq : p=2 := by omega
    subst p
    exact (by decide : ¬5∣2+1) shift
  have simple := simple_at h only mp gt ne
  intro dz
  have sq := collision h mp memz ne (by norm_num : Nat.Prime 5) (by decide)
    (show 5∣component n p by rwa [simple]) dz
  have eq := only 5 (by norm_num) (by decide) sq
  omega

theorem forbidden_shift_factor {n z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (memz : z∈n.primeFactors) (large : 2100≤z) (high : 9<padicValNat 2 n)
    (pr : r.Prime) (gt : 2<r) (different : r≠z) (res : r%3=2) : ¬r∣component n z := by
  intro dv
  have mem := member h memz pr gt dv
  have five := (singleton_five_chain h only (Nat.prime_of_mem_primeFactors memz) large high).1
  rcases unique_small_residue h only large five mem gt res with rfl|eq
  · exact no_five_in_repeated_component h only memz large high dv
  · exact different eq

theorem layer_divisor {z e d : ℕ} (layer : e%(2*d)=d) : z^d+1∣z^e+1 := by
  have eq := Nat.mod_add_div e (2*d)
  rw [layer] at eq
  have value : e=d*(2*(e/(2*d))+1) := by calc
    e = d+(2*d)*(e/(2*d)) := eq.symm
    _ = _ := by ring
  rw [value,pow_mul]
  simpa using (show Odd (2*(e/(2*d))+1) from ⟨e/(2*d),rfl⟩).nat_add_dvd_pow_add_pow (z^d) 1

end OMA.FermatPaths
#print axioms OMA.FermatPaths.unique_small_residue
#print axioms OMA.FermatPaths.no_five_in_repeated_component
#print axioms OMA.FermatPaths.forbidden_shift_factor
#print axioms OMA.FermatPaths.layer_divisor
