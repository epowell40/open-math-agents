import DayUnknownFermatPrime
import DayAnyBaseOrder
import Mathlib.Data.Nat.Squarefree

/-! For any sole repeated odd prime above three, an even multiplicity forces
all odd prime factors of its unitary component into one residue class. -/
namespace OMA.FermatPaths
open Finset

private theorem own_misses {n z : ℕ} (zm : z∈n.primeFactors) (nz : n≠0) :
    ¬z∣component n z := by
  have pr := Nat.prime_of_mem_primeFactors zm
  have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors zm)
  have d := dvd_pow_self z pos.ne'
  intro hit
  change z∣1+z^(n.factorization z) at hit
  exact pr.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left d).mp hit))

private theorem even_component_residues {z e : ℕ} (prime : z.Prime) (gt : 3<z)
    (even : Even e) : (1+z^e)%4=2 ∧ (1+z^e)%3=2 := by
  obtain ⟨v,hv⟩ := even
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have mod4 : z%4=1 ∨ z%4=3 := by omega
  have mod3 : z%3=1 ∨ z%3=2 := by
    have no : ¬3∣z := fun d => (by omega : 3≠z) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
    omega
  have f4 : z^2%4=1 := by rcases mod4 with a|a <;> rw [Nat.pow_mod,a]
  have f3 : z^2%3=1 := by rcases mod3 with a|a <;> rw [Nat.pow_mod,a]
  rw [hv,show v+v=2*v by omega,pow_mul]
  constructor
  · rw [Nat.add_mod,Nat.pow_mod,f4,one_pow]; decide
  · rw [Nat.add_mod,Nat.pow_mod,f3,one_pow]; decide

theorem even_component_prime {n z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zm : z∈n.primeFactors) (zg : 3<z) (even : Even (n.factorization z))
    (rp : r.Prime) (rg : 2<r) (rd : r∣component n z) : r%3=1 := by
  let A := component n z
  obtain ⟨mod4,mod3⟩ := even_component_residues (Nat.prime_of_mem_primeFactors zm) zg even
  change A%4=2 at mod4
  change A%3=2 at mod3
  have clear := own_misses zm h.2.ne'
  have rz : r≠z := fun eq => clear (eq ▸ rd)
  have no3 : ¬3∣r := fun d => (show ¬3∣A by omega) (d.trans rd)
  by_contra wrong
  have res : r%3=2 := by omega
  have twice : 2∣A := by omega
  obtain ⟨k,hk⟩ := ((cop_two rp rg).symm.mul_dvd_of_dvd_of_dvd twice rd)
  have kodd : ¬2∣k := by
    rintro ⟨a,ha⟩
    have four : 4∣A := ⟨r*a,by rw [hk,ha]; ring⟩
    omega
  have kr : k%3=2 := by
    have eq := congrArg (fun x : ℕ => x%3) hk
    change A%3=(2*r*k)%3 at eq
    have rr : (2*r)%3=1 := by rw [Nat.mul_mod,res]
    rw [Nat.mul_mod (2*r),rr,one_mul,Nat.mod_mod,mod3] at eq
    exact eq.symm
  obtain ⟨s,sp,sk,sres⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ kr
  have sg : 2<s := by
    have ge := sp.two_le
    by_contra! low
    exact kodd ((by omega : s=2) ▸ sk)
  have kA : k∣A := ⟨2*r,by nth_rw 1 [hk]; ring⟩
  have sd : s∣component n z := sk.trans kA
  have sz : s≠z := fun eq => clear (eq ▸ sd)
  by_cases same : r=s
  · subst s
    obtain ⟨v,hv⟩ := sk
    have sq : r^2∣A := ⟨2*v,by rw [hk,hv]; ring⟩
    exact rz (only r rp rg (square h zm rp rg sq))
  · have rm := member h zm rp rg rd
    have sm := member h zm sp sg sd
    have r3 : 3∣component n r := by rw [simple_at h only rm rg rz]; omega
    have s3 : 3∣component n s := by rw [simple_at h only sm sg sz]; omega
    have clash := only 3 Nat.prime_three (by decide) (collision h rm sm same Nat.prime_three (by decide) r3 s3)
    omega

theorem even_component_half {n z j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zm : z∈n.primeFactors) (zg : 3<z)
    (jp : 0<j) (dv : 2^j∣n.factorization z) :
    Squarefree (component n z/2) ∧
      ∀q∈(component n z/2).primeFactors,3*2^(j+1)∣q-1 := by
  have even := even_iff_two_dvd.mpr ((dvd_pow_self 2 jp.ne').trans dv)
  have mod4 := (even_component_residues (Nat.prime_of_mem_primeFactors zm) zg even).1
  change component n z%4=2 at mod4
  have half : component n z/2∣component n z := ⟨2,by omega⟩
  have odd : ¬2∣component n z/2 := by omega
  have clear := own_misses zm h.2.ne'
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr ds
    have part : p∣component n z/2 := (dvd_mul_right p p).trans ds
    have gt : 2<p := by
      have ge := pr.two_le
      by_contra! low
      exact odd ((by omega : p=2) ▸ part)
    have rep := square h zm pr gt (by simpa only [pow_two] using ds.trans half)
    have ph := part.trans half
    rw [only p pr gt rep] at ph
    exact clear ph
  · intro q qm
    have pr := Nat.prime_of_mem_primeFactors qm
    have part := Nat.dvd_of_mem_primeFactors qm
    have gt : 2<q := by
      have ge := pr.two_le
      by_contra! low
      exact odd ((by omega : q=2) ▸ part)
    have hit := part.trans half
    have res := even_component_prime h only zm zg even pr gt hit
    have qz : ¬q∣z := by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors zm)).mp d
      exact clear (eq ▸ hit)
    have order := base_successor_power pr gt qz dv (by simpa [component,Nat.add_comm] using hit)
    exact ((by decide : Nat.Coprime 3 2).pow_right (j+1)).mul_dvd_of_dvd_of_dvd (by omega) order

end OMA.FermatPaths
#print axioms OMA.FermatPaths.even_component_prime
#print axioms OMA.FermatPaths.even_component_half
