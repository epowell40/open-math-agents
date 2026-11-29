import DayFermatCheck

namespace OMA.FermatBudgetScreen

/-- Cover a full congruence class of multipliers by one checked progression. -/
theorem level_sound {t cap c first count : ℕ} (cp : 0<c)
    (classify : ∀z : Fin c, (z.val*(2^(t+2)%c)+2)%c=0 → z.val=first)
    (last : (cap-1)/2^(t+2)<first+c*count)
    (clear : Clear t (first*2^(t+2)+1) (c*2^(t+2)) count)
    {k q : ℕ} (size : q≤cap) (form : q=k*2^(t+2)+1) (prime : q.Prime) (shift : c∣q+1) :
    ¬q∣2^(2^t)+1 := by
  let f := 2^(t+2)
  change q=k*f+1 at form
  have modq : (k*f+2)%c=0 := Nat.mod_eq_zero_of_dvd (by simpa [form,Nat.add_assoc] using shift)
  have usable : ((k%c)*(f%c)+2)%c=0 := by
    rw [←Nat.mod_add_mod,←Nat.mul_mod,Nat.mod_add_mod]
    exact modq
  have residue := classify ⟨k%c,Nat.mod_lt _ cp⟩ usable
  change k%c=first at residue
  have rep : k=first+c*(k/c) := by rw [←residue,Nat.mod_add_div]
  have hi : k≤(cap-1)/f := (Nat.le_div_iff_mul_le (by dsimp [f]; positivity)).mpr (by omega)
  change (cap-1)/f<first+c*count at last
  have idx : k/c<count := by
    by_contra! large
    have bound := Nat.mul_le_mul_left c large
    omega
  have point : q=(first*f+1)+(c*f)*(k/c) := by
    rw [form]
    conv_lhs => rw [rep]
    ring
  rw [point] at prime ⊢
  exact clear (k/c) idx prime

end OMA.FermatBudgetScreen
#print axioms OMA.FermatBudgetScreen.level_sound
