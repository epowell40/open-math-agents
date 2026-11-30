import NightPowerfulRange
import NightProfileExec

/-! An independently checked sequence of forced denominator primes can rule out a profile. -/
namespace OMA.PerfectRecovery
open Finset OMA.SquarefreeRecovery

def avoids (c : ℕ) (s : Finset ℕ) := ∀ p∈s, ¬p∣c

private theorem forced_member {a b p : ℕ} {s : Finset ℕ} (odd : oddPrimes s)
    (f : fits a b s) (pr : p.Prime) (yes : p∣b) (no : ¬p∣a) : p∈s := by
  have multiple : p ∣ a * denominator s := f ▸ dvd_mul_of_dvd_left yes _
  have prod := (pr.dvd_mul.mp multiple).resolve_left no
  obtain ⟨q,mem,div⟩ := (pr.prime.dvd_finsetProd_iff id).mp prod
  have eq := (Nat.prime_dvd_prime_iff_eq pr (odd q mem).1).mp div
  exact eq ▸ mem

open OMA.ProfileCheck (conflict)

theorem conflict_sound {s : Finset ℕ} {c a b : ℕ} {w : List ℕ} (ha : 0<a)
    (odd : oddPrimes s) (av : avoids c s) (fit : fits a b s) (pass : conflict c a b w=true) : False := by
  induction w generalizing s c a b with
  | nil => simp [conflict] at pass
  | cons p rest ih =>
    let ga := a / a.gcd b
    let gb := b / a.gcd b
    change ((OMA.ProfileCheck.primeTest p && decide (p∣gb ∧ ¬p∣ga)) && (decide (p=2 ∨ p∣c) ||
      conflict (c*p) (ga*p) (gb*(p+1)) rest)) = true at pass
    obtain ⟨req,action⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨isPrime,divides⟩ := Bool.and_eq_true_iff.mp req
    have pr := OMA.ProfileCheck.primeTest_sound isPrime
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
        (fun q h => odd q (mem_of_mem_erase h)) _ ((remove_factor member).mp reduced) further
      intro q hq div
      have old := mem_of_mem_erase hq
      rcases (odd q old).1.dvd_mul.mp div with dc | dp
      · exact av q old dc
      · exact ne_of_mem_erase hq ((Nat.prime_dvd_prime_iff_eq (odd q old).1 pr).mp dp)

theorem trial_excludes {k n : ℕ} {w : List ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (part : powerfulPart n=k)
    (pass : conflict (withTwo k) (2*withTwo k) (unitarySum (withTwo k)) w=true) : False := by
  let c := withTwo k
  let u := unitarySum c
  have found := fromPowerfulPart_iff.mpr ⟨h,part⟩
  have trial := (Option.filter_eq_some_iff.mp found).1
  obtain ⟨dc,uc,_⟩ := completeTrial_iff.mp trial
  change fixedProduct n=c at dc
  change fixedSigma n=u at uc
  have delivered := recover_singles h
  have positive : 0 < fixedProduct n := Finset.prod_pos (fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
  have sp : 0 < fixedSigma n := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨odd,ratio⟩ := (recover_iff _ _ _ (Nat.mul_pos (by decide) positive) sp).mp delivered
  change conflict c (2*c) u w=true at pass
  rw [←uc,←dc] at pass
  apply conflict_sound (Nat.mul_pos (by decide) positive) odd _ ratio pass
  intro p mem dv
  have hp := (odd p mem).1
  have contain := Nat.mem_primeFactors.mpr ⟨hp,dv,positive.ne'⟩
  have sub : fixed n ⊆ n.primeFactors := filter_subset _ _
  have pf : (fixedProduct n).primeFactors = fixed n := OMA.R_Erdos1052_erdos_1052_R1.primeFactors_ppart sub
  rw [pf] at contain
  exact (mem_filter.mp mem).2 (mem_filter.mp contain).2

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.conflict_sound
#print axioms OMA.PerfectRecovery.trial_excludes
