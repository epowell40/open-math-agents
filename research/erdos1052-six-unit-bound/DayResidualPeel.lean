import DayResidualProfile

/-! Consequences of the forced prime profile for @PastaPastaPasta's
47-absent and 61-absent branch of the residual equations of @Raimo33. -/
namespace OMA.OddResidualProfile
open scoped BigOperators
set_option maxRecDepth 64000

def extra : Finset ℕ := {13,19,31,37,43}
def weight (q : ℕ) (S : Finset ℕ) := ∑p∈S,(p+1).factorization q
def shifted (S : Finset ℕ) := ∏p∈S,(p+1)
def plain (S : Finset ℕ) := ∏p∈S,p
def unavailable : Finset ℕ := {5,7,11,17,19,23,47,61,137,547}

theorem peel {R : Finset ℕ} (good : ∀x∈R,x.Prime ∧ x∉banned)
    (odd : Odd (weight 2 R+13)) (res : (2^(weight 2 R+13)+1)*shifted R=2^(weight 2 R)*10395*plain R)
    (no47 : 47∉R) (no61 : 61∉R) :
    let T := R \ extra
    weight 2 R = weight 2 T + 11 ∧ weight 3 R = weight 3 T ∧
    (2^(weight 2 T+24)+1)*shifted T = 2^(weight 2 T)*17311671*plain T := by
  let T := R \ extra
  have inc : extra ⊆ R := five_forced good odd res no47 no61
  have twos : weight 2 T + weight 2 extra = weight 2 R := Finset.sum_sdiff inc
  have threes : weight 3 T + weight 3 extra = weight 3 R := Finset.sum_sdiff inc
  have ups : shifted T * shifted extra = shifted R := Finset.prod_sdiff inc
  have downs : plain T * plain extra = plain R := Finset.prod_sdiff inc
  have a : weight 2 extra = 11 := by decide +kernel
  have b : weight 3 extra = 0 := by decide +kernel
  have c : shifted extra = 14981120 := by decide +kernel
  have d : plain extra = 12182287 := by decide +kernel
  rw [a] at twos
  rw [b, Nat.add_zero] at threes
  rw [c] at ups
  rw [d] at downs
  refine ⟨twos.symm,threes.symm,?_⟩
  change (2^(weight 2 T+24)+1)*shifted T = 2^(weight 2 T)*17311671*plain T
  rw [←twos,←ups,←downs, show weight 2 T+11+13=weight 2 T+24 by omega, pow_add 2 (weight 2 T) 11] at res
  apply Nat.eq_of_mul_eq_mul_left (n:=14981120) (by decide)
  calc
    _ = (2^(weight 2 T+24)+1)*(shifted T*14981120) := by ring
    _ = _ := res.trans (by ring)

theorem no_used_supplier {R : Finset ℕ} (good : ∀x∈R,x.Prime ∧ x∉banned)
    (odd : Odd (weight 2 R+13)) (res : (2^(weight 2 R+13)+1)*shifted R=2^(weight 2 R)*10395*plain R)
    (no47 : 47∉R) (no61 : 61∉R) :
    ∀q∈unavailable,∀p∈R \ extra,¬q∣p+1 := by
  let T := R \ extra
  have bal := (peel good odd res no47 no61).2.2
  change (2^(weight 2 T+24)+1)*shifted T=2^(weight 2 T)*17311671*plain T at bal
  intro q hq p hp dvd
  have facts : ∀q∈unavailable,q.Prime ∧ ¬q∣2 ∧ ¬q∣17311671 ∧ (q∈banned ∨ q∈extra ∨ q=47 ∨ q=61) := by decide +kernel
  obtain ⟨prime,not2,notC,whereq⟩ := facts q hq
  have pshift : p+1 ∣ shifted T := Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp
  have forced := (dvd.trans pshift).trans (dvd_mul_left (shifted T) (2^(weight 2 T+24)+1))
  rw [bal] at forced
  have inprod := (prime.dvd_mul.mp forced).resolve_left (fun h => (prime.dvd_mul.mp h).elim
    (fun hw => not2 (prime.dvd_of_dvd_pow hw)) notC)
  obtain ⟨r,mem,qr⟩ := (prime.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp inprod
  have parts := Finset.mem_sdiff.mp mem
  have rp := (good r parts.1).1
  have eq := (Nat.dvd_prime rp).mp qr
  rcases eq with one|same
  · exact prime.ne_one one
  · subst r
    rcases whereq with ban|removed|rfl|rfl
    · exact (good q parts.1).2 ban
    · exact parts.2 removed
    · exact no47 parts.1
    · exact no61 parts.1

end OMA.OddResidualProfile
#print axioms OMA.OddResidualProfile.peel
#print axioms OMA.OddResidualProfile.no_used_supplier
