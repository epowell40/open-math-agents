import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level77

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^77)=2^77) (keep : Preserves n {256896736668108699625062401}) :
    11^2∣n := by
  have e2_256896736668108699625062401 := seed (r:=256896736668108699625062401) level (by decide +kernel)
  have m256896736668108699625062401 := member h (two_member h) OMA.WidePathPrimes.p256896736668108699625062401 (by decide) e2_256896736668108699625062401
  have s256896736668108699625062401 := preserved_shift (keep 256896736668108699625062401 (by decide) m256896736668108699625062401 (by decide))
  exact square h m256896736668108699625062401 OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11^2∣256896736668108699625062401+1).trans s256896736668108699625062401)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^77)=2^77) (keep : Preserves n {23,256896736668108699625062401}) :
    3^2∣n := by
  have e2_256896736668108699625062401 := seed (r:=256896736668108699625062401) level (by decide +kernel)
  have m256896736668108699625062401 := member h (two_member h) OMA.WidePathPrimes.p256896736668108699625062401 (by decide) e2_256896736668108699625062401
  have s256896736668108699625062401 := preserved_shift (keep 256896736668108699625062401 (by decide) m256896736668108699625062401 (by decide))
  have e256896736668108699625062401_23 := (by decide : 23∣256896736668108699625062401+1).trans s256896736668108699625062401
  have m23 := member h m256896736668108699625062401 OMA.FermatPathPrimes.p23 (by decide) e256896736668108699625062401_23
  have s23 := preserved_shift (keep 23 (by decide) m23 (by decide))
  exact collision h m256896736668108699625062401 m23 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣256896736668108699625062401+1).trans s256896736668108699625062401) ((by decide : 3∣23+1).trans s23)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^77)=2^77) (only : Only n z) :
    z∈({256896736668108699625062401} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 11 ({256896736668108699625062401} : Finset ℕ)) ∩ (insert 3 ({23,256896736668108699625062401} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 11 ({256896736668108699625062401} : Finset ℕ)) ∩ (insert 3 ({23,256896736668108699625062401} : Finset ℕ))=({256896736668108699625062401} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^77)=2^77) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level77
#print axioms OMA.FermatPaths.Level77.restriction
#print axioms OMA.FermatPaths.Level77.even_repeat
