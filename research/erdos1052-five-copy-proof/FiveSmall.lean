import NightDecodeStep
import FivePrimes
/-! The exact short contradictions for the 64 small exponents. -/
namespace OMA.FiveCopies
open Finset OMA.SquarefreeRecovery
def avoids (c : ℕ) (s : Finset ℕ) := ∀ p∈s, ¬p∣c
private theorem forced_member {a b p : ℕ} {s : Finset ℕ} (odd : oddPrimes s)
    (f : fits a b s) (pr : p.Prime) (yes : p∣b) (no : ¬p∣a) : p∈s := by
  have multiple : p ∣ a * denominator s := f ▸ dvd_mul_of_dvd_left yes _
  have prod := (pr.dvd_mul.mp multiple).resolve_left no
  obtain ⟨q,mem,div⟩ := (pr.prime.dvd_finsetProd_iff id).mp prod
  have eq := (Nat.prime_dvd_prime_iff_eq pr (odd q mem).1).mp div
  exact eq ▸ mem


def trail (c a b : ℕ) : List ℕ → Bool
  | [] => false
  | p::rest =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    decide (p∣gb ∧ ¬p∣ga) &&
        (decide (p=2 ∨ p∣c) || trail (c*p) (ga*p) (gb*(p+1)) rest)
theorem trail_sound {s : Finset ℕ} {c a b : ℕ} {w : List ℕ} (ha : 0<a)
    (odd : oddPrimes s) (av : avoids c s) (fit : fits a b s) (ps : ∀ p∈w, Nat.Prime p) (pass : trail c a b w=true) : False := by
  induction w generalizing s c a b with
  | nil => simp [trail] at pass
  | cons p rest ih =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    change (decide (p∣gb ∧ ¬p∣ga) && (decide (p=2 ∨ p∣c) ||
      trail (c*p) (ga*p) (gb*(p+1)) rest)) = true at pass
    obtain ⟨divides,action⟩ := Bool.and_eq_true_iff.mp pass
    have pr := ps p (List.mem_cons_self ..)
    obtain ⟨yes,no⟩ := of_decide_eq_true divides
    have reduced := (normalize ha s).mpr fit
    have member := forced_member odd reduced pr yes no
    rcases Bool.or_eq_true_iff.mp action with finish | further
    · rcases of_decide_eq_true finish with rfl | fixed
      · have := (odd 2 member).2; omega
      · exact av p member fixed
    · have gpos := Nat.gcd_pos_of_pos_left b ha
      have pos : 0<ga := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) gpos
      apply ih (s:=s.erase p) (Nat.mul_pos pos pr.pos)
        (fun q h => odd q (mem_of_mem_erase h)) _ ((remove_factor member).mp reduced) (fun q h => ps q (List.mem_cons_of_mem p h)) further
      intro q hq div
      have old := mem_of_mem_erase hq
      rcases (odd q old).1.dvd_mul.mp div with dc | dp
      · exact av q old dc
      · exact ne_of_mem_erase hq ((Nat.prime_dvd_prime_iff_eq (odd q old).1 pr).mp dp)


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
private theorem row0 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(0+1)*243) ((2^0+1)*244) w=true := by
  refine ⟨[2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl <;> first | exact prime2
private theorem row1 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(1+1)*243) ((2^1+1)*244) w=true := by
  refine ⟨[61,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl <;> first | exact prime61 | exact prime2
private theorem row2 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(2+1)*243) ((2^2+1)*244) w=true := by
  refine ⟨[5,61,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime2
private theorem row3 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(3+1)*243) ((2^3+1)*244) w=true := by
  refine ⟨[61,31,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2
private theorem row4 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(4+1)*243) ((2^4+1)*244) w=true := by
  refine ⟨[17,61,31,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime2
private theorem row5 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(5+1)*243) ((2^5+1)*244) w=true := by
  refine ⟨[11,61,31,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime11 | exact prime61 | exact prime31 | exact prime2
private theorem row6 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(6+1)*243) ((2^6+1)*244) w=true := by
  refine ⟨[5,13,7,61,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime13 | exact prime7 | exact prime61 | exact prime2
private theorem row7 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(7+1)*243) ((2^7+1)*244) w=true := by
  refine ⟨[43,11,61,31,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime43 | exact prime11 | exact prime61 | exact prime31 | exact prime2
private theorem row8 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(8+1)*243) ((2^8+1)*244) w=true := by
  refine ⟨[61,31,257,43,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime257 | exact prime43 | exact prime2
private theorem row9 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(9+1)*243) ((2^9+1)*244) w=true := by
  refine ⟨[19,5,61,31,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime19 | exact prime5 | exact prime61 | exact prime31 | exact prime2
private theorem row10 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(10+1)*243) ((2^10+1)*244) w=true := by
  refine ⟨[5,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl <;> first | exact prime5
private theorem row11 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(11+1)*243) ((2^11+1)*244) w=true := by
  refine ⟨[61,31,683,19,5,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime683 | exact prime19 | exact prime5 | exact prime2
private theorem row12 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(12+1)*243) ((2^12+1)*244) w=true := by
  refine ⟨[17,61,31,241,11,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime241 | exact prime11
private theorem row13 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(13+1)*243) ((2^13+1)*244) w=true := by
  refine ⟨[61,31,2731,683,19,5,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2731 | exact prime683 | exact prime19 | exact prime5 | exact prime2
private theorem row14 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(14+1)*243) ((2^14+1)*244) w=true := by
  refine ⟨[5,29,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime5 | exact prime29
private theorem row15 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(15+1)*243) ((2^15+1)*244) w=true := by
  refine ⟨[11,61,31,331,83,7,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime11 | exact prime61 | exact prime31 | exact prime331 | exact prime83 | exact prime7 | exact prime2
private theorem row16 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(16+1)*243) ((2^16+1)*244) w=true := by
  refine ⟨[61,31,65537,11,331,83,7,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime65537 | exact prime11 | exact prime331 | exact prime83 | exact prime7 | exact prime2
private theorem row17 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(17+1)*243) ((2^17+1)*244) w=true := by
  refine ⟨[61,31,43691,11,331,83,7,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime43691 | exact prime11 | exact prime331 | exact prime83 | exact prime7 | exact prime2
private theorem row18 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(18+1)*243) ((2^18+1)*244) w=true := by
  refine ⟨[5,13,7,37,19,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime13 | exact prime7 | exact prime37 | exact prime19
private theorem row19 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(19+1)*243) ((2^19+1)*244) w=true := by
  refine ⟨[61,31,174763,43691,11,331,83,7,2], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime174763 | exact prime43691 | exact prime11 | exact prime331 | exact prime83 | exact prime7 | exact prime2
private theorem row20 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(20+1)*243) ((2^20+1)*244) w=true := by
  refine ⟨[17,61,31,61681,30841,7,2203,19,5,29,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime61681 | exact prime30841 | exact prime7 | exact prime2203 | exact prime19 | exact prime5 | exact prime29
private theorem row21 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(21+1)*243) ((2^21+1)*244) w=true := by
  refine ⟨[43,11,61,31,5419,5,271,17,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime43 | exact prime11 | exact prime61 | exact prime31 | exact prime5419 | exact prime5 | exact prime271 | exact prime17 | exact prime3
private theorem row22 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(22+1)*243) ((2^22+1)*244) w=true := by
  refine ⟨[5,61,31,397,199,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime397 | exact prime199
private theorem row23 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(23+1)*243) ((2^23+1)*244) w=true := by
  refine ⟨[61,31,2796203,43,11,5419,5,271,17,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2796203 | exact prime43 | exact prime11 | exact prime5419 | exact prime5 | exact prime271 | exact prime17 | exact prime3
private theorem row24 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(24+1)*243) ((2^24+1)*244) w=true := by
  refine ⟨[61,31,97,7,7], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime97 | exact prime7
private theorem row25 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(25+1)*243) ((2^25+1)*244) w=true := by
  refine ⟨[11,61,31,251,7,4051,1013,13,7], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime11 | exact prime61 | exact prime31 | exact prime251 | exact prime7 | exact prime4051 | exact prime1013 | exact prime13
private theorem row26 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(26+1)*243) ((2^26+1)*244) w=true := by
  refine ⟨[5,53,61,31,157,79,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime53 | exact prime61 | exact prime31 | exact prime157 | exact prime79
private theorem row27 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(27+1)*243) ((2^27+1)*244) w=true := by
  refine ⟨[19,5,61,31,87211,21803,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime19 | exact prime5 | exact prime61 | exact prime31 | exact prime87211 | exact prime21803 | exact prime3
private theorem row28 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(28+1)*243) ((2^28+1)*244) w=true := by
  refine ⟨[17,61,31,15790321,1361,227,19,5,5801,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime15790321 | exact prime1361 | exact prime227 | exact prime19 | exact prime5 | exact prime5801 | exact prime3
private theorem row29 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(29+1)*243) ((2^29+1)*244) w=true := by
  refine ⟨[59,5,61,31,3033169,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime59 | exact prime5 | exact prime61 | exact prime31 | exact prime3033169
private theorem row30 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(30+1)*243) ((2^30+1)*244) w=true := by
  refine ⟨[5,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl <;> first | exact prime5
private theorem row31 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(31+1)*243) ((2^31+1)*244) w=true := by
  refine ⟨[61,31,715827883,59,5,3033169,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime715827883 | exact prime59 | exact prime5 | exact prime3033169
private theorem row32 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(32+1)*243) ((2^32+1)*244) w=true := by
  refine ⟨[61,31,641,107,6700417,3350209,5,335021,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime641 | exact prime107 | exact prime6700417 | exact prime3350209 | exact prime5 | exact prime335021 | exact prime3
private theorem row33 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(33+1)*243) ((2^33+1)*244) w=true := by
  refine ⟨[61,31,67,17,683,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime67 | exact prime17 | exact prime683 | exact prime3
private theorem row34 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(34+1)*243) ((2^34+1)*244) w=true := by
  refine ⟨[5,61,31,137,23,953,53,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime137 | exact prime23 | exact prime953 | exact prime53 | exact prime3
private theorem row35 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(35+1)*243) ((2^35+1)*244) w=true := by
  refine ⟨[11,43,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime11 | exact prime43
private theorem row36 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(36+1)*243) ((2^36+1)*244) w=true := by
  refine ⟨[17,61,31,241,11,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime241 | exact prime11
private theorem row37 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(37+1)*243) ((2^37+1)*244) w=true := by
  refine ⟨[61,31,1777,7,127,25781083,7], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime1777 | exact prime7 | exact prime127 | exact prime25781083
private theorem row38 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(38+1)*243) ((2^38+1)*244) w=true := by
  refine ⟨[5,61,31,229,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime229
private theorem row39 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(39+1)*243) ((2^39+1)*244) w=true := by
  refine ⟨[61,31,2731,683,19,5,22366891,557,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2731 | exact prime683 | exact prime19 | exact prime5 | exact prime22366891 | exact prime557 | exact prime3
private theorem row40 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(40+1)*243) ((2^40+1)*244) w=true := by
  refine ⟨[61,31,257,43,11,4278255361,2139127681,101,17,10589741,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime257 | exact prime43 | exact prime11 | exact prime4278255361 | exact prime2139127681 | exact prime101 | exact prime17 | exact prime10589741 | exact prime3
private theorem row41 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(41+1)*243) ((2^41+1)*244) w=true := by
  refine ⟨[61,31,83,7,8831418697,23,761,127,252283,59,5,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime83 | exact prime7 | exact prime8831418697 | exact prime23 | exact prime761 | exact prime127 | exact prime252283 | exact prime59 | exact prime5 | exact prime3
private theorem row42 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(42+1)*243) ((2^42+1)*244) w=true := by
  refine ⟨[5,13,7,29,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime13 | exact prime7 | exact prime29
private theorem row43 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(43+1)*243) ((2^43+1)*244) w=true := by
  refine ⟨[61,31,2932031007403,83,7,8831418697,23,761,127,252283,59,5,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2932031007403 | exact prime83 | exact prime7 | exact prime8831418697 | exact prime23 | exact prime761 | exact prime127 | exact prime252283 | exact prime59 | exact prime5 | exact prime3
private theorem row44 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(44+1)*243) ((2^44+1)*244) w=true := by
  refine ⟨[17,61,31,353,59,5,2931542417,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime353 | exact prime59 | exact prime5 | exact prime2931542417 | exact prime3
private theorem row45 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(45+1)*243) ((2^45+1)*244) w=true := by
  refine ⟨[11,19,5,61,31,331,83,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime11 | exact prime19 | exact prime5 | exact prime61 | exact prime31 | exact prime331 | exact prime83 | exact prime3
private theorem row46 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(46+1)*243) ((2^46+1)*244) w=true := by
  refine ⟨[5,61,31,277,139,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime277 | exact prime139
private theorem row47 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(47+1)*243) ((2^47+1)*244) w=true := by
  refine ⟨[61,31,283,71,165768537521,7,7], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime283 | exact prime71 | exact prime165768537521 | exact prime7
private theorem row48 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(48+1)*243) ((2^48+1)*244) w=true := by
  refine ⟨[61,31,193,97,7,7], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime193 | exact prime97 | exact prime7
private theorem row49 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(49+1)*243) ((2^49+1)*244) w=true := by
  refine ⟨[43,11,61,31,4363953127297,19,19], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime43 | exact prime11 | exact prime61 | exact prime31 | exact prime4363953127297 | exact prime19
private theorem row50 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(50+1)*243) ((2^50+1)*244) w=true := by
  refine ⟨[5,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl <;> first | exact prime5
private theorem row51 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(51+1)*243) ((2^51+1)*244) w=true := by
  refine ⟨[61,31,307,7,11,2857,1429,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime307 | exact prime7 | exact prime11 | exact prime2857 | exact prime1429
private theorem row52 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(52+1)*243) ((2^52+1)*244) w=true := by
  refine ⟨[17,61,31,858001,19,5,67,17], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime858001 | exact prime19 | exact prime5 | exact prime67
private theorem row53 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(53+1)*243) ((2^53+1)*244) w=true := by
  refine ⟨[61,31,107,28059810762433,11,1275445943747,3], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime107 | exact prime28059810762433 | exact prime11 | exact prime1275445943747 | exact prime3
private theorem row54 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(54+1)*243) ((2^54+1)*244) w=true := by
  refine ⟨[5,13,7,37,19,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime13 | exact prime7 | exact prime37 | exact prime19
private theorem row55 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(55+1)*243) ((2^55+1)*244) w=true := by
  refine ⟨[11,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl <;> first | exact prime11
private theorem row56 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(56+1)*243) ((2^56+1)*244) w=true := by
  refine ⟨[61,31,257,43,11,5153,859,43], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime257 | exact prime43 | exact prime11 | exact prime5153 | exact prime859
private theorem row57 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(57+1)*243) ((2^57+1)*244) w=true := by
  refine ⟨[61,31,571,11,13,7,174763,43691,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime571 | exact prime11 | exact prime13 | exact prime7 | exact prime174763 | exact prime43691
private theorem row58 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(58+1)*243) ((2^58+1)*244) w=true := by
  refine ⟨[5,61,31,107367629,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime107367629
private theorem row59 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(59+1)*243) ((2^59+1)*244) w=true := by
  refine ⟨[61,31,2833,13,7,109,5,11,37171,9293,1549,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime2833 | exact prime13 | exact prime7 | exact prime109 | exact prime5 | exact prime11 | exact prime37171 | exact prime9293 | exact prime1549
private theorem row60 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(60+1)*243) ((2^60+1)*244) w=true := by
  refine ⟨[17,61,31,241,11,11], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17 | exact prime61 | exact prime31 | exact prime241 | exact prime11
private theorem row61 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(61+1)*243) ((2^61+1)*244) w=true := by
  refine ⟨[61,31,768614336404564651,2833,13,7,109,5,11,37171,9293,1549,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61 | exact prime31 | exact prime768614336404564651 | exact prime2833 | exact prime13 | exact prime7 | exact prime109 | exact prime5 | exact prime11 | exact prime37171 | exact prime9293 | exact prime1549
private theorem row62 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(62+1)*243) ((2^62+1)*244) w=true := by
  refine ⟨[5,61,31,5581,2791,349,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5 | exact prime61 | exact prime31 | exact prime5581 | exact prime2791 | exact prime349
private theorem row63 : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(63+1)*243) ((2^63+1)*244) w=true := by
  refine ⟨[19,5,43,11,61,31,5419,5], ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime19 | exact prime5 | exact prime43 | exact prime11 | exact prime61 | exact prime31 | exact prime5419
theorem small_conflict (m : ℕ) (h : m<64) : ∃ w : List ℕ, (∀ p∈w, Nat.Prime p) ∧ trail 6 (2^(m+1)*243) ((2^m+1)*244) w=true := by
  interval_cases m <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11 | exact row12 | exact row13 | exact row14 | exact row15 | exact row16 | exact row17 | exact row18 | exact row19 | exact row20 | exact row21 | exact row22 | exact row23 | exact row24 | exact row25 | exact row26 | exact row27 | exact row28 | exact row29 | exact row30 | exact row31 | exact row32 | exact row33 | exact row34 | exact row35 | exact row36 | exact row37 | exact row38 | exact row39 | exact row40 | exact row41 | exact row42 | exact row43 | exact row44 | exact row45 | exact row46 | exact row47 | exact row48 | exact row49 | exact row50 | exact row51 | exact row52 | exact row53 | exact row54 | exact row55 | exact row56 | exact row57 | exact row58 | exact row59 | exact row60 | exact row61 | exact row62 | exact row63
end OMA.FiveCopies
#print axioms OMA.FiveCopies.small_conflict
#print axioms OMA.FiveCopies.trail_sound
