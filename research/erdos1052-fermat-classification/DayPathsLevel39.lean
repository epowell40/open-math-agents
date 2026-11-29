import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level39

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^39)=2^39) (keep : Preserves n {263,46179488366593}) :
    11^2∣n := by
  have e2_46179488366593 := seed (r:=46179488366593) level (by decide +kernel)
  have m46179488366593 := member h (two_member h) OMA.FermatPathPrimes.p46179488366593 (by decide) e2_46179488366593
  have s46179488366593 := preserved_shift (keep 46179488366593 (by decide) m46179488366593 (by decide))
  have e46179488366593_263 := (by decide : 263∣46179488366593+1).trans s46179488366593
  have m263 := member h m46179488366593 OMA.FermatPathPrimes.p263 (by decide) e46179488366593_263
  have s263 := preserved_shift (keep 263 (by decide) m263 (by decide))
  exact collision h m46179488366593 m263 (by decide) OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11∣46179488366593+1).trans s46179488366593) ((by decide : 11∣263+1).trans s263)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^39)=2^39) (keep : Preserves n {20335849,6300047635658008393597059073}) :
    5^2∣n := by
  have e2_6300047635658008393597059073 := seed (r:=6300047635658008393597059073) level (by decide +kernel)
  have m6300047635658008393597059073 := member h (two_member h) OMA.FermatPathPrimes.p6300047635658008393597059073 (by decide) e2_6300047635658008393597059073
  have s6300047635658008393597059073 := preserved_shift (keep 6300047635658008393597059073 (by decide) m6300047635658008393597059073 (by decide))
  have e6300047635658008393597059073_20335849 := (by decide : 20335849∣6300047635658008393597059073+1).trans s6300047635658008393597059073
  have m20335849 := member h m6300047635658008393597059073 OMA.FermatPathPrimes.p20335849 (by decide) e6300047635658008393597059073_20335849
  have s20335849 := preserved_shift (keep 20335849 (by decide) m20335849 (by decide))
  exact square h m20335849 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣20335849+1).trans s20335849)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^39)=2^39) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 11 ({263,46179488366593} : Finset ℕ)) ∩ (insert 5 ({20335849,6300047635658008393597059073} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 11 ({263,46179488366593} : Finset ℕ)) ∩ (insert 5 ({20335849,6300047635658008393597059073} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^39)=2^39) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^39)=2^39) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level39
#print axioms OMA.FermatPaths.Level39.restriction
#print axioms OMA.FermatPaths.Level39.two_repeats
#print axioms OMA.FermatPaths.Level39.even_repeat
