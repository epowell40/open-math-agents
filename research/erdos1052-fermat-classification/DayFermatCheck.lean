import Mathlib

/-! Exact modular screens for arithmetic progressions of putative divisors
of Fermat numbers. The optional gcd test only discards certified composites. -/
namespace OMA.FermatBudgetScreen

def tower (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let x := tower q t; (x*x)%q

theorem tower_eq (q t : ℕ) : tower q t = 2^(2^t)%q := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    simp only [tower,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

def cell (t q : ℕ) : Bool :=
  let d := Nat.gcd q 384261327324253070792183691221959345
  decide (1<d ∧ d<q) || decide (tower q t + 1 ≠ q)

theorem cell_sound {t q : ℕ} (pr : q.Prime) (pass : cell t q=true) : ¬q∣2^(2^t)+1 := by
  intro div
  let d := Nat.gcd q 384261327324253070792183691221959345
  have choices : d=1 ∨ d=q := (Nat.dvd_prime pr).mp (Nat.gcd_dvd_left ..)
  have clean : ¬(1<d ∧ d<q) := by omega
  have eq : (tower q t+1)%q=0 := by rw [tower_eq,Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd div
  have lt : tower q t<q := by rw [tower_eq]; exact Nat.mod_lt _ pr.pos
  have equals : tower q t+1=q := by
    by_contra! ne
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  simpa [cell,d,clean,equals] using pass

def scan (t stride : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,q => cell t q && scan t stride n (q+stride)

def Clear (t q stride n : ℕ) : Prop :=
  ∀i<n, (q+stride*i).Prime → ¬(q+stride*i)∣2^(2^t)+1

theorem scan_sound {t stride q n : ℕ} (ok : scan t stride n q=true) : Clear t q stride n := by
  induction n generalizing q with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    cases i with
    | zero => simpa using (fun pr => cell_sound pr head)
    | succ i =>
      have eq : q+stride*(i+1)=(q+stride)+stride*i := by ring
      rw [eq]
      exact ih tail i (by omega)

theorem combine {t q stride a b : ℕ} (left : Clear t q stride a)
    (right : Clear t (q+stride*a) stride b) : Clear t q stride (a+b) := by
  intro i hi
  by_cases small : i<a
  · exact left i small
  · have sz : i-a<b := by omega
    have eq : q+stride*i=(q+stride*a)+stride*(i-a) := by
      have split : i=a+(i-a) := by omega
      conv_lhs => rw [split]
      ring
    rw [eq]
    exact right (i-a) sz

end OMA.FermatBudgetScreen
#print axioms OMA.FermatBudgetScreen.scan_sound
#print axioms OMA.FermatBudgetScreen.combine
