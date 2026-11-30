import NightDemandNodes
import NightDemandFull

/-! Correctness of a complete finite certificate assembled from literal states. -/
namespace OMA.BinaryDemand
open Finset OMA.SquarefreeRecovery OMA.BinarySearch

private theorem not_mixed {q : ℕ} (qp : IsPrimePow q) (d : ℕ) : mixed q d=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨d1,less,dv,cop⟩ := of_decide_eq_true yes
  let other := q/d
  have mult : d*other=q := Nat.mul_div_cancel' dv
  have e1 : 1<other := by
    by_contra! small
    have := Nat.mul_le_mul_left d small
    omega
  obtain ⟨p,j,prime,_,eq⟩ := (isPrimePow_nat_iff _).mp qp
  have pc {v : ℕ} (gt : 1<v) (dvd : v∣q) : p∣v := by
    have pr := Nat.minFac_prime (by omega : v≠1)
    have t := (Nat.minFac_dvd v).trans dvd
    have same := (Nat.prime_dvd_prime_iff_eq pr prime).mp (pr.dvd_of_dvd_pow (eq ▸ t))
    exact same ▸ Nat.minFac_dvd v
  have absurd := Nat.dvd_gcd (pc d1 dv) (pc e1 (mult ▸ dvd_mul_left other d))
  rw [cop.gcd_eq_one] at absurd
  exact prime.not_dvd_one absurd

def models (scale : ℕ) (s : State) := ∀ S : Finset ℕ,
  Admissible S s.last s.used s.budget → (∀q∈S,IsPrimePow q) →
  0 < s.num → 0 < s.den → s.num.Coprime s.den → fits s.num s.den S →
  recognised (scale*s.used*denominator S)=true

theorem step_sound {scale : ℕ} {s : State} {proposal : Hint} {fac : ℕ→ℕ} {kids : Keys}
    (pass : checkedStep scale s proposal fac kids=true)
    (saved : ∀q,kids.has q=true → models scale (successor s q)) : models scale s := by
  intro S valid form apos bpos cop f
  let A := s.num
  let B := s.den
  let r := s.budget
  let used := s.used
  let last := s.last
  have pos (q) (h : q∈S) : 0<q := (form q h).pos
  have clean := reduced_coprime valid cop f
  unfold checkedStep at pass
  rw [if_neg (not_not_intro clean)] at pass
  by_cases eq : s.num=s.den
  · rw [if_pos eq] at pass
    have empty : S=∅ := by
      by_contra bad
      have strict := strict_product (nonempty_iff_ne_empty.mpr bad) pos
      have same : denominator S=numerator S := Nat.eq_of_mul_eq_mul_left bpos (by simpa [fits,eq] using f)
      omega
    simpa [empty,denominator] using pass
  · rw [if_neg eq] at pass
    have ba : s.den < s.num := by
      have weak : denominator S≤numerator S := prod_le_prod' (fun q _=>Nat.le_succ q)
      have ge : s.den ≤ s.num := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ weak).trans f.symm.le) (prod_pos pos)
      omega
    rw [if_neg (by omega : ¬s.num < s.den)] at pass
    have ne : S.Nonempty := by
      by_contra no
      have empty := Finset.not_nonempty_iff_eq_empty.mp no
      apply eq
      simpa [fits,empty,denominator,numerator] using f
    let p := S.min' ne
    let tail := S.erase p
    have member : p∈S := min'_mem _ _
    have smallest (q) (h : q∈S) : p≤q := min'_le _ _ h
    obtain ⟨lo,hi⟩ := bounds ba bpos member smallest pos f (small_card valid)
    have refined := adjusted_bound proposal hi cop f form valid.distinct smallest (small_card valid)
    have low := max_le (valid.lower p member) lo
    have memberList := option_mem proposal cop f form valid.distinct (small_card valid) member low refined
    have chosen := List.all_eq_true.mp pass p memberList
    have cost : charge p+(∑q∈tail,charge q)=∑q∈S,charge q := add_sum_erase S charge member
    have enough : charge p ≤ s.budget := by have := valid.budget; omega
    have allowed := And.intro (Nat.odd_iff.mp (valid.odd p member)) (And.intro enough
      (And.intro (valid.fresh p member) (And.intro (real_block (form p member)) (not_mixed (form p member) (fac p)))))
    rw [if_pos allowed] at chosen
    have next := saved p chosen
    have tv : Admissible tail p (s.used*p) (s.budget-charge p) := by
      constructor
      · intro q hq
        exact lt_of_le_of_ne (smallest q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
      · exact fun q h=>valid.odd q (mem_of_mem_erase h)
      · intro q h
        have old := mem_of_mem_erase h
        exact (valid.fresh q old).mul_right (valid.distinct q old p member (ne_of_mem_erase h))
      · exact fun q h t h' => valid.distinct q (mem_of_mem_erase h) t (mem_of_mem_erase h')
      · have := valid.budget; omega
    have aPos := Nat.mul_pos apos (pos p member)
    have bPos := Nat.mul_pos bpos (Nat.succ_pos p)
    have gPos := Nat.gcd_pos_of_pos_left (s.den*(p+1)) aPos
    have reduced := (normalize aPos tail).mpr ((remove_factor member).mp f)
    have result := next tail tv (fun q h=>form q (mem_of_mem_erase h))
      (Nat.div_pos (Nat.le_of_dvd aPos (Nat.gcd_dvd_left _ _)) gPos)
      (Nat.div_pos (Nat.le_of_dvd bPos (Nat.gcd_dvd_right _ _)) gPos)
      (Nat.gcd_div_gcd_div_gcd_of_pos_left aPos) reduced
    change recognised (scale*(s.used*p)*denominator tail)=true at result
    have D : p*denominator tail=denominator S := mul_prod_erase S id member
    simpa only [←D,Nat.mul_assoc] using result

theorem covered_sound {scale : ℕ} {s : State} (c : Covered scale s) : models scale s :=
  c (models scale) (fun _ _ _ _ pass saved => step_sound pass saved)

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.covered_sound
