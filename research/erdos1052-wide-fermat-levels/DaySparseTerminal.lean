import DaySparseIncoming
import DayAnyBaseOrder

/-! Follow suppliers of an odd prime in the unitary divisor equation until a
nonlinear component must supply an endpoint. Track both integer coefficients
of each prime along the chain to bound that endpoint from below. -/
namespace OMA.FermatPaths
open Finset

private def reachable (z q : ℕ) : Prop := ∃a b : ℕ,1<b ∧ b≤a ∧ q=a*(z-1)+b

private theorem reach_large {z q : ℕ} (hz : 2<z) (hr : reachable z q) : z<q := by
  obtain ⟨a,b,big,ab,rfl⟩ := hr
  have grow := Nat.mul_le_mul_right (z-1) (by omega : 2≤a)
  omega

private theorem first_reachable {p z k : ℕ} (hz : 2<z) (size : 4≤k) (hk : p+1=z*k) :
    reachable z p := by
  refine ⟨k,k-1,by omega,by omega,?_⟩
  have eq := congrArg (fun x : ℕ => k*x) (by omega : z-1+1=z)
  change k*(z-1+1)=k*z at eq
  rw [Nat.mul_add,Nat.mul_one] at eq
  rw [Nat.mul_comm z k] at hk
  omega

private theorem next_reachable {p q z k : ℕ} (hr : reachable z q) (size : 2≤k)
    (hk : p+1=q*k) : reachable z p := by
  obtain ⟨a,b,big,ab,hq⟩ := hr
  have grow := Nat.mul_le_mul size (by omega : 2≤b)
  have upper := Nat.mul_le_mul_left k ab
  refine ⟨k*a,k*b-1,by omega,by omega,?_⟩
  have eq : q*k=(k*a)*(z-1)+k*b := by rw [hq]; ring
  omega

theorem terminal_supplier {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (evenZ : Even (n.factorization z)) :
    ∃q∈n.primeFactors, (∃a b : ℕ,1<b ∧ b≤a ∧ q=a*(z-1)+b) ∧
      (q∣2^(padicValNat 2 n)+1 ∨ q∣z^(n.factorization z)+1) := by
  classical
  let T := n.primeFactors.filter (reachable z)
  obtain ⟨p,pm,k,ks,hk⟩ := larger_supplier h only zp large tl level evenZ
  have nonempty : T.Nonempty := ⟨p,mem_filter.mpr ⟨pm,first_reachable (by omega) ks hk⟩⟩
  let q := T.max' nonempty
  have qr := mem_filter.mp (show q∈T from T.max'_mem nonempty)
  have qp := Nat.prime_of_mem_primeFactors qr.1
  have qlarge := reach_large (by omega : 2<z) qr.2
  have whole : q∣∏r∈n.primeFactors,component n r := by
    unfold component
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors qr.1) _
  obtain ⟨s,sm,div⟩ := (qp.prime.dvd_finsetProd_iff (fun r : ℕ => component n r)).mp whole
  refine ⟨q,qr.1,qr.2,?_⟩
  by_cases s2 : s=2
  · subst s
    left
    simpa only [component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using div
  by_cases sz : s=z
  · subst s
    right
    simpa only [component,Nat.add_comm] using div
  have sp := Nat.prime_of_mem_primeFactors sm
  have sq : 2<s := by have := sp.two_le; omega
  rw [simple_at h only sm sq sz] at div
  obtain ⟨l,hl⟩ := div
  have so := Nat.odd_iff.mp (sp.odd_of_ne_two s2)
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have size : 2≤l := by
    by_contra! small
    interval_cases l <;> omega
  have st : s∈T := mem_filter.mpr ⟨sm,next_reachable qr.2 size hl⟩
  have upper : s≤q := T.le_max' s st
  have grow := Nat.mul_le_mul_left q size
  omega

theorem large_terminal_prime {n z t j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (zp : z.Prime) (large : 2100≤z) (tl : 4≤t)
    (level : padicValNat 2 n%(2*2^t)=2^t) (jp : 1≤j) (jt : j≤t)
    (highZ : 2^j∣n.factorization z) :
    ∃q∈n.primeFactors,(2^(j+1)+1)*z≤q ∧ 2^(j+1)∣q-1 := by
  have evenZ := even_iff_two_dvd.mpr ((dvd_pow_self 2 (by omega : j≠0)).trans highZ)
  obtain ⟨q,mem,⟨a,b,big,ab,repr⟩,source⟩ := terminal_supplier h only zp large tl level evenZ
  have qlarge := reach_large (by omega : 2<z) (show reachable z q from ⟨a,b,big,ab,repr⟩)
  have qp := Nat.prime_of_mem_primeFactors mem
  have Dq : 2^(j+1)∣q-1 := by
    rcases source with d|d
    · obtain ⟨v,_,form⟩ := split_odd_multiplier level (by decide : Odd 1) (one_dvd _)
      have dm : 2^t∣padicValNat 2 n := ⟨v,by simpa only [one_mul] using form⟩
      exact successor_power qp (by omega) ((pow_dvd_pow 2 jt).trans dm) d
    · exact base_successor_power qp (by omega) (fun v => (not_lt_of_ge (Nat.le_of_dvd (by omega) v)) qlarge)
        highZ d
  have Dz : 2^(j+1)∣z-1 := (pow_dvd_pow 2 (by omega : j+1≤t+2)).trans
    (sparse_double_order h only zp large tl level).2
  have part : 2^(j+1)∣a*(z-1) := dvd_mul_of_dvd_right Dz a
  have expr : q-1=a*(z-1)+(b-1) := by omega
  rw [expr] at Dq
  have Db := (Nat.dvd_add_right part).mp Dq
  have Db' := Nat.le_of_dvd (by omega : 0<b-1) Db
  refine ⟨q,mem,?_,?_⟩
  · calc
      (2^(j+1)+1)*z ≤ b*z := Nat.mul_le_mul_right z (by omega)
      _ = b*(z-1)+b := by rw [←Nat.mul_succ]; congr 1; omega
      _ ≤ a*(z-1)+b := Nat.add_le_add_right (Nat.mul_le_mul_right (z-1) ab) b
      _ = q := repr.symm
  · rwa [expr]

end OMA.FermatPaths
#print axioms OMA.FermatPaths.terminal_supplier
#print axioms OMA.FermatPaths.large_terminal_prime
