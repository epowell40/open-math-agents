import NightProfileExec

/-! Check the repeated-prime product at 4096 times each square times a cube. -/
namespace OMA.ScaledProfiles
open OMA.ProfileCheck
def chunk (b first : ℕ) : List Witness → Bool
  | [] => true
  | w::rest => certifies (4096*(first^2*b^3)) w && chunk b (first+1) rest
def available (b a : ℕ) := ∃ w, certifies (4096*(a^2*b^3)) w=true
def window (b lo hi : ℕ) := ∀ a, lo≤a → a<hi → available b a
def rows (limit lo hi : ℕ) := ∀ b, lo≤b → b<hi → ∀ a, 0<a → a^2*b^3≤limit → available b a

theorem chunk_window {b first hi : ℕ} {ws : List Witness} (h : chunk b first ws=true)
    (endEq : first+ws.length=hi) : window b first hi := by
  intro a low high
  induction ws generalizing first with
  | nil => simp at endEq; omega
  | cons w rest ih =>
    obtain ⟨checked,tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : first=a
    · exact ⟨w,eq ▸ checked⟩
    · apply ih tail _ (by omega)
      simp only [List.length_cons] at endEq
      omega

theorem join_windows {b a cut z : ℕ} (lo : window b a cut) (hi : window b cut z) : window b a z := by
  intro v h1 h2
  by_cases first : v<cut
  · exact lo v h1 first
  · exact hi v (by omega) h2

theorem entire_row {limit b hi : ℕ} (checked : window b 1 hi) (cap : limit<hi^2*b^3) :
    rows limit b (b+1) := by
  intro j h1 h2 a pos bound
  have eq : j=b := by omega
  subst j
  apply checked a pos
  by_contra! bad
  have := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left bad 2)
  omega

theorem join_rows {limit a cut z : ℕ} (lo : rows limit a cut) (hi : rows limit cut z) :
    rows limit a z := by
  intro b h1 h2
  by_cases first : b<cut
  · exact lo b h1 first
  · exact hi b (by omega) h2
end OMA.ScaledProfiles
#print axioms OMA.ScaledProfiles.entire_row
