import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level25

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^25)=2^25) (keep : Preserves n {204393464266227713}) :
    3^2∣n := by
  have e2_204393464266227713 := seed (r:=204393464266227713) level (by decide +kernel)
  have m204393464266227713 := member h (two_member h) OMA.FermatPathPrimes.p204393464266227713 (by decide) e2_204393464266227713
  have s204393464266227713 := preserved_shift (keep 204393464266227713 (by decide) m204393464266227713 (by decide))
  exact square h m204393464266227713 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣204393464266227713+1).trans s204393464266227713)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^25)=2^25) (keep : Preserves n {738622411333013,2170072644496392193}) :
    13^2∣n := by
  have e2_2170072644496392193 := seed (r:=2170072644496392193) level (by decide +kernel)
  have m2170072644496392193 := member h (two_member h) OMA.FermatPathPrimes.p2170072644496392193 (by decide) e2_2170072644496392193
  have s2170072644496392193 := preserved_shift (keep 2170072644496392193 (by decide) m2170072644496392193 (by decide))
  have e2170072644496392193_738622411333013 := (by decide : 738622411333013∣2170072644496392193+1).trans s2170072644496392193
  have m738622411333013 := member h m2170072644496392193 OMA.FermatPathPrimes.p738622411333013 (by decide) e2170072644496392193_738622411333013
  have s738622411333013 := preserved_shift (keep 738622411333013 (by decide) m738622411333013 (by decide))
  exact collision h m2170072644496392193 m738622411333013 (by decide) OMA.FermatPathPrimes.p13 (by decide) ((by decide : 13∣2170072644496392193+1).trans s2170072644496392193) ((by decide : 13∣738622411333013+1).trans s738622411333013)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^25)=2^25) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p13 (by decide) (path1 h level)
  have all : z∈(insert 3 ({204393464266227713} : Finset ℕ)) ∩ (insert 13 ({738622411333013,2170072644496392193} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({204393464266227713} : Finset ℕ)) ∩ (insert 13 ({738622411333013,2170072644496392193} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^25)=2^25) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^25)=2^25) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p13 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level25
#print axioms OMA.FermatPaths.Level25.restriction
#print axioms OMA.FermatPaths.Level25.two_repeats
#print axioms OMA.FermatPaths.Level25.even_repeat
