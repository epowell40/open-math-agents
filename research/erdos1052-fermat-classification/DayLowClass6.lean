import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level6
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^6)=2^6) (keep : Preserves n {67280421310721}) :
    3^2∣n := by
  have e2_67280421310721 := seed (r:=67280421310721) level (by decide +kernel)
  have m67280421310721 := member h (two_member h) OMA.LowClassPrimes.p67280421310721 (by decide) e2_67280421310721
  have s67280421310721 := preserved_shift (keep 67280421310721 (by decide) m67280421310721 (by decide))
  exact square h m67280421310721 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣67280421310721+1).trans s67280421310721)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^6)=2^6) (keep : Preserves n {13709,137089,274177}) :
    5^2∣n := by
  have e2_274177 := seed (r:=274177) level (by decide +kernel)
  have m274177 := member h (two_member h) OMA.LowClassPrimes.p274177 (by decide) e2_274177
  have s274177 := preserved_shift (keep 274177 (by decide) m274177 (by decide))
  have e274177_137089 := (by decide : 137089∣274177+1).trans s274177
  have m137089 := member h m274177 OMA.LowClassPrimes.p137089 (by decide) e274177_137089
  have s137089 := preserved_shift (keep 137089 (by decide) m137089 (by decide))
  have e137089_13709 := (by decide : 13709∣137089+1).trans s137089
  have m13709 := member h m137089 OMA.LowClassPrimes.p13709 (by decide) e137089_13709
  have s13709 := preserved_shift (keep 13709 (by decide) m13709 (by decide))
  exact collision h m137089 m13709 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣137089+1).trans s137089) ((by decide : 5∣13709+1).trans s13709)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^6)=2^6) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({67280421310721} : Finset ℕ)) ∩ (insert 5 ({13709,137089,274177} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({67280421310721} : Finset ℕ)) ∩ (insert 5 ({13709,137089,274177} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^6)=2^6) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^6)=2^6) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level6
#print axioms OMA.FermatPaths.LowClass.Level6.restriction
#print axioms OMA.FermatPaths.LowClass.Level6.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level6.even_repeat
