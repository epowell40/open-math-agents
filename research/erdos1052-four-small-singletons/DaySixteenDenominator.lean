import DayActualDenominators

/-! Use the extra factor of two supplied by the simple prime three, then bound three further small prime powers. -/
namespace OMA.FermatPaths.DenominatorBound
open Finset
open scoped BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 160000

theorem remove_one {S : Finset ℕ} {v : ℕ → ℕ} {A P a : ℕ} (ma : a∈S)
    (bal : A*(∏j∈S,(v j+1))=2*P*(∏j∈S,v j)) :
    (A*(v a+1))*(∏j∈S.erase a,(v j+1))=2*(P*v a)*(∏j∈S.erase a,v j) := by
  rw [←Finset.mul_prod_erase S (fun j => v j+1) ma,←Finset.mul_prod_erase S v ma] at bal
  nlinarith only [bal]

private theorem card_after_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (m3 : 3∈odds n)
    (v3 : val n 3=3) : ((odds n).erase 3).card+2≤padicValNat 2 n+1 := by
  let T := (odds n).erase 3
  have div (p : ℕ) (mp : p∈T) : 2∣val n p+1 := by
    obtain ⟨off,mem⟩ := odd_mem.mp (mem_of_mem_erase mp)
    exact even_iff_two_dvd.mp (((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two off).pow.add_one)
  have all : 2^T.card∣∏p∈T,(val n p+1) := by
    rw [←Finset.prod_const]; exact Finset.prod_dvd_prod_of_dvd _ _ div
  have dv : 2^(T.card+2)∣∏p∈odds n,(val n p+1) := by
    rw [←Finset.mul_prod_erase (odds n) (fun j => val n j+1) m3,pow_add,v3,mul_comm (2^T.card)]
    exact Nat.mul_dvd_mul (by decide) all
  have full := Finset.prod_dvd_prod_of_subset (odds n) n.primeFactors (fun p => val n p+1) (Finset.erase_subset ..)
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  simp_rw [Nat.add_comm 1] at eq
  have nv : 2^(T.card+2)∣2*n := by rw [←eq]; exact dv.trans full
  change 2^(T.card+2)∣2*n at nv
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ge := (padicValNat_dvd_iff_le (by have := h.2; omega : 2*n≠0)).mp nv
  rw [padicValNat.mul (by decide) h.2.ne',padicValNat_self] at ge
  change T.card+2≤padicValNat 2 n+1
  omega

private theorem next_small {S : Finset ℕ} {v : ℕ → ℕ} {A P z : ℕ}
    (m : z∈S) (big : 750<v z) (card : S.card≤15) (pos : ∀j∈S,0<v j)
    (ap : 0<A) (pp : 0<P) (ratio : 25*A≤49*P)
    (bal : A*(∏j∈S,(v j+1))=2*P*(∏j∈S,v j)) :
    ∃a∈S,v a≤750 ∧ z∈S.erase a := by
  obtain ⟨a,ma,least⟩ := Finset.exists_min_image S v ⟨z,m⟩
  obtain ⟨apos,gap⟩ := integer_gap ⟨z,m⟩ pos ap least bal
  have d : P ≤25*(2*P-A) := by omega
  have side := Nat.mul_le_mul_left (v a+1) d
  have cs := Nat.mul_le_mul_left (2*P) card
  have bound : (v a+1)*P≤750*P := by nlinarith only [side,gap,cs]
  have small := (mul_le_mul_iff_left₀ pp).mp bound
  have ne : z≠a := by rintro rfl; omega
  exact ⟨a,ma,by omega,Finset.mem_erase.mpr ⟨ne,m⟩⟩

private theorem residual16 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (m16 : padicValNat 2 n=16)
    (m3 : 3∈odds n) (v3 : val n 3=3) (mz : 65537∈odds n) (big : 750<val n 65537) :
    val n 65537≤2^108544 := by
  let v := val n
  let T := (odds n).erase 3
  have mt : 65537∈T := Finset.mem_erase.mpr ⟨by decide,mz⟩
  have ct := card_after_three h m3 v3
  rw [m16] at ct
  change T.card+2≤16+1 at ct
  have pt (j : ℕ) (mj : j∈T) : 0<v j := pos_val (mem_of_mem_erase mj)
  have lower (j : ℕ) (mj : j∈T) : 5≤v j := by
    have o := odd_mem.mp (mem_of_mem_erase mj)
    have pr := Nat.prime_of_mem_primeFactors o.2
    have j3 := (mem_erase.mp mj).1
    have j2 := pr.two_le
    have j4 : j≠4 := by rintro rfl; norm_num at pr
    have low : 5≤j := by omega
    have exp := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors o.2)
    exact low.trans (Nat.le_self_pow exp.ne' j)
  have base := odd_balance h
  rw [m16] at base
  have ba := remove_one m3 base
  rw [v3] at ba
  change 262148*(∏j∈T,(v j+1))=2*196608*(∏j∈T,v j) at ba
  obtain ⟨a,ma,la,mz1⟩ := next_small (S:=T) (v:=v) (A:=262148) (P:=196608) mt big (by clear * - ct; omega) pt (by decide) (by decide) (by decide) ba
  let T1 := T.erase a
  have c1 : T1.card=T.card-1 := card_erase_of_mem ma
  have b1 := remove_one ma ba
  have va := lower a ma
  have ratio1 : 25*(262148*(v a+1))≤49*(196608*v a) := by clear * - va; omega
  obtain ⟨b,mb,lb,mz2⟩ := next_small (S:=T1) (v:=v) (A:=262148*(v a+1)) (P:=196608*v a) mz1 big (by change T1.card≤15; clear * - ct c1; omega)
    (fun j mj => pt j (mem_of_mem_erase mj)) (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos (by decide) (pt a ma)) ratio1 b1
  let T2 := T1.erase b
  have c2 : T2.card=T1.card-1 := card_erase_of_mem mb
  have b2 := remove_one mb b1
  have vb := lower b (mem_of_mem_erase mb)
  have ratio2 : 25*(262148*(v a+1)*(v b+1))≤49*(196608*v a*v b) := by
    obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le va
    obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le vb
    rw [eu,ew]; nlinarith only [Nat.zero_le u,Nat.zero_le w,Nat.zero_le (u*w)]
  obtain ⟨c,mc,lc,mz3⟩ := next_small (S:=T2) (v:=v) (A:=262148*(v a+1)*(v b+1)) (P:=196608*v a*v b) mz2 big (by change T2.card≤15; clear * - ct c1 c2; omega)
    (fun j mj => pt j (mem_of_mem_erase (mem_of_mem_erase mj))) (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.mul_pos (Nat.mul_pos (by decide) (pt a ma)) (pt b (mem_of_mem_erase mb))) ratio2 b2
  let T3 := T2.erase c
  have c3 : T3.card=T2.card-1 := card_erase_of_mem mc
  have b3 := remove_one mc b2
  have pos3 (j : ℕ) (mj : j∈T3) := pt j (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase mj)))
  have vc := lower c (mem_of_mem_erase (mem_of_mem_erase mc))
  have upper := factor_bound (S:=T3) (v:=v) (A:=262148*(v a+1)*(v b+1)*(v c+1)) (P:=196608*v a*v b*v c) (C:=24) 11 (by clear * - ct c1 c2 c3; omega) (by clear * - ct c1 c2 c3; omega) pos3
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0<5) va)) (lt_of_lt_of_le (by decide : 0<5) vb)) (lt_of_lt_of_le (by decide : 0<5) vc)) b3 65537 mz3
  have pp : 24*(196608*v a*v b*v c) ≤ 2^53 := by
    exact (Nat.mul_le_mul_left 24 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 196608 la) lb) lc)).trans (by decide)
  apply upper.trans
  calc
    _≤(2^53:ℕ)^(2^11:ℕ) := Nat.pow_le_pow_left pp _
    _=2^108544 := by rw [←pow_mul]; exact congrArg (fun k : ℕ => (2:ℕ)^k) (by decide : 53*2^11=108544)

theorem not_sixteen {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (zp : z.Prime) (zg : 3<z) (rep : z^2∣n) : padicValNat 2 n≠16 := by
  intro eq
  have four : 4∣padicValNat 2 n := by rw [eq] <;> decide
  obtain ⟨_,pick⟩ := OMA.GrahamVariable.singleton_alternatives h only zp zg rep four
  rw [eq] at pick
  norm_num at pick
  obtain rfl := pick
  have C := named_case h only zp zg rep four
  have large := NamedMultiplicity.bound65537 C
  have ep := zp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors C.mem)
  have low := Nat.pow_le_pow_right (n:=65537) (by decide) (Nat.le_of_dvd ep large)
  have mz := odd_mem.mpr ⟨(by decide : 65537≠2),C.mem⟩
  have lv : padicValNat 2 n%(2*2^4)=2^4 := by rw [eq] <;> decide
  obtain ⟨_,_,_,_,_,_,p,pm,pg,_,res,ne,_⟩ := OMA.GrahamVariable.all_fermat_singletons h only zp (by decide) rep (by decide) lv
  have simple := simple_at h only pm pg ne
  have m3 := member h pm Nat.prime_three (by decide) (by rw [simple]; clear * - res; omega)
  have c3 := simple_at h only m3 (by decide : 2<3) (by decide)
  change 1+val n 3=3+1 at c3
  change 65537^8192≤val n 65537 at low
  have big : 750<val n 65537 := lt_of_lt_of_le ((by decide : 750<65537).trans_le (Nat.le_self_pow (by decide : 8192≠0) 65537)) low
  have bound := residual16 h eq (odd_mem.mpr ⟨by decide,m3⟩) (by clear * - c3; omega) mz big
  have strong : 2^108544<2^131072 := Nat.pow_lt_pow_right (by decide : 1<2) (by decide)
  have grow := Nat.pow_le_pow_left (by decide : 2^16≤65537) 8192
  rw [←pow_mul,show 16*8192=131072 by decide] at grow
  exact (not_lt_of_ge (low.trans bound)) (strong.trans_le grow)
end OMA.FermatPaths.DenominatorBound
#print axioms OMA.FermatPaths.DenominatorBound.not_sixteen
