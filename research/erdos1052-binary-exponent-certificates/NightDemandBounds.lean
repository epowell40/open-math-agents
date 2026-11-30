import NightDemandExec
import NightBinaryMeaning
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Distinct denominator primes require distinct prime-power blocks in the remaining product. -/
namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery OMA.BinarySearch

def legal (s : Finset ℕ) (rs : Requirements) :=
  (rs.map Prod.fst).Nodup ∧
  ∀ z ∈ rs, z.1.Prime ∧ 0<z.2 ∧ z.1^z.2 ∣ denominator s

private theorem lower_le {p e q x : ℕ} (pr : p.Prime) (ep : 0<e) (dv : p^e∣q)
    (qp : IsPrimePow q) (bound : x≤q) :
    (∃j, q=p^j) ∧ lowerPower x (p,e)≤q := by
  obtain ⟨t,j,tprime,jp,rfl⟩ := (isPrimePow_nat_iff _).mp qp
  have mult := (dvd_pow_self p ep.ne').trans dv
  have same : p=t := (Nat.prime_dvd_prime_iff_eq pr tprime).mp (pr.dvd_of_dvd_pow mult)
  subst t
  have ej : e≤j := (Nat.pow_le_pow_iff_right pr.one_lt).mp (Nat.le_of_dvd (Nat.pow_pos pr.pos) dv)
  exact ⟨⟨j,rfl⟩,Nat.pow_le_pow_right pr.pos (max_le ej (Nat.clog_le_of_le_pow bound))⟩

theorem demand_bound {s : Finset ℕ} {r x : ℕ} {rs : Requirements} (legalR : legal s rs)
    (form : ∀q∈s,IsPrimePow q) (distinct : ∀p∈s,∀q∈s,p≠q→p.Coprime q)
    (lower : ∀q∈s,x≤q) (card : s.card≤r) :
    rs.length≤r ∧ x*weightD x rs*numerator s ≤ (x+(r-rs.length))*weightN x rs*denominator s := by
  induction rs generalizing s r with
  | nil =>
    refine ⟨by simp,?_⟩
    have top := (telescope s x lower).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left card x))
    simpa [weightD,weightN] using top
  | cons v rest ih =>
    obtain ⟨p,e⟩ := v
    obtain ⟨list,legalEach⟩ := legalR
    obtain ⟨pr,ep,dv⟩ := legalEach (p,e) (by simp)
    have anyP : p ∣ denominator s := (dvd_pow_self p ep.ne').trans dv
    obtain ⟨q,member,pq⟩ := (pr.prime.dvd_finsetProd_iff id).mp anyP
    let tail := s.erase q
    have cleanQ : q.Coprime (denominator tail) := Nat.coprime_prod_right_iff.mpr
      (fun t ht => distinct q member t (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm)
    have clean := cleanQ.of_dvd_left pq
    have D : q*denominator tail=denominator s := mul_prod_erase s id member
    have N : (q+1)*numerator tail=numerator s := mul_prod_erase s (fun t=>t+1) member
    have block : p^e∣q := (clean.pow_left e).dvd_of_dvd_mul_right (D.symm ▸ dv)
    obtain ⟨⟨j,power⟩,size⟩ := lower_le pr ep block (form q member) (lower q member)
    have nodup : p ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp list
    have legalT : legal tail rest := by
      refine ⟨nodup.2,?_⟩
      intro z hz
      obtain ⟨zp,ze,zd⟩ := legalEach z (List.mem_cons_of_mem _ hz)
      have ne : z.1≠p := fun eq => nodup.1 (eq ▸ List.mem_map_of_mem hz)
      have cp : (z.1^z.2).Coprime q := power ▸ (((Nat.coprime_primes zp pr).mpr ne).pow_left _).pow_right _
      exact ⟨zp,ze,cp.dvd_of_dvd_mul_left (D.symm ▸ zd)⟩
    have eraseSize : tail.card+1=s.card := card_erase_add_one member
    obtain ⟨count,ineq⟩ := ih (r:=r-1) legalT (fun t h=>form t (mem_of_mem_erase h))
      (fun t ht u hu=>distinct t (mem_of_mem_erase ht) u (mem_of_mem_erase hu))
      (fun t h=>lower t (mem_of_mem_erase h)) (by omega)
    have ratio : lowerPower x (p,e)*(q+1)≤(lowerPower x (p,e)+1)*q := by nlinarith only [size]
    have mult := Nat.mul_le_mul ineq ratio
    have subEq : r-1-rest.length=r-(rest.length+1) := by omega
    rw [subEq] at mult
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    simpa only [weightD,weightN,List.map_cons,List.prod_cons,List.length_cons,←D,←N,
      Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using mult

theorem cutoff {s : Finset ℕ} {r x A B : ℕ} {rs : Requirements}
    (pass : stopAt A B r x rs=true) (cop : A.Coprime B) (fit : fits A B s)
    (form : ∀q∈s,IsPrimePow q) (distinct : ∀p∈s,∀q∈s,p≠q→p.Coprime q)
    (lower : ∀q∈s,x≤q) (card : s.card≤r) : False := by
  obtain ⟨checked,stop⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨unique,items⟩ := Bool.and_eq_true_iff.mp checked
  have dvd : B∣denominator s := cop.symm.dvd_of_dvd_mul_left (fit ▸ dvd_mul_right B (numerator s))
  have legalR : legal s rs := by
    refine ⟨of_decide_eq_true unique,?_⟩
    intro z hz
    obtain ⟨prime,extra⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp items z hz)
    obtain ⟨pos,div⟩ := of_decide_eq_true extra
    exact ⟨OMA.ProfileCheck.primeTest_sound prime,pos,div.trans dvd⟩
  obtain ⟨count,ineq⟩ := demand_bound legalR form distinct lower card
  rcases of_decide_eq_true stop with many | tooLow
  · omega
  · have positive : 0<denominator s := prod_pos (fun q hq => (form q hq).pos)
    have cross := Nat.mul_le_mul_left B ineq
    have id : B*(x*weightD x rs*numerator s)=A*x*weightD x rs*denominator s := by
      calc
        _ = x*weightD x rs*(B*numerator s) := by ring
        _ = _ := by rw [←show A*denominator s=B*numerator s from fit]; ring
    rw [id] at cross
    have contra := Nat.mul_lt_mul_of_pos_right tooLow positive
    exact (not_lt_of_ge cross) (by simpa only [Nat.mul_assoc] using contra)

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.cutoff
