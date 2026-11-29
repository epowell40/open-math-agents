import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level58

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^58)=2^58) (keep : Preserves n {1667,219055085875300925441}) :
    3^2∣n := by
  have e2_219055085875300925441 := seed (r:=219055085875300925441) level (by decide +kernel)
  have m219055085875300925441 := member h (two_member h) OMA.WidePathPrimes.p219055085875300925441 (by decide) e2_219055085875300925441
  have s219055085875300925441 := preserved_shift (keep 219055085875300925441 (by decide) m219055085875300925441 (by decide))
  have e219055085875300925441_1667 := (by decide : 1667∣219055085875300925441+1).trans s219055085875300925441
  have m1667 := member h m219055085875300925441 OMA.FermatPathPrimes.p1667 (by decide) e219055085875300925441_1667
  have s1667 := preserved_shift (keep 1667 (by decide) m1667 (by decide))
  exact collision h m219055085875300925441 m1667 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣219055085875300925441+1).trans s219055085875300925441) ((by decide : 3∣1667+1).trans s1667)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^58)=2^58) (keep : Preserves n {139,157562074545739,219055085875300925441}) :
    5^2∣n := by
  have e2_219055085875300925441 := seed (r:=219055085875300925441) level (by decide +kernel)
  have m219055085875300925441 := member h (two_member h) OMA.WidePathPrimes.p219055085875300925441 (by decide) e2_219055085875300925441
  have s219055085875300925441 := preserved_shift (keep 219055085875300925441 (by decide) m219055085875300925441 (by decide))
  have e219055085875300925441_139 := (by decide : 139∣219055085875300925441+1).trans s219055085875300925441
  have m139 := member h m219055085875300925441 OMA.FermatPathPrimes.p139 (by decide) e219055085875300925441_139
  have s139 := preserved_shift (keep 139 (by decide) m139 (by decide))
  have e219055085875300925441_157562074545739 := (by decide : 157562074545739∣219055085875300925441+1).trans s219055085875300925441
  have m157562074545739 := member h m219055085875300925441 OMA.WidePathPrimes.p157562074545739 (by decide) e219055085875300925441_157562074545739
  have s157562074545739 := preserved_shift (keep 157562074545739 (by decide) m157562074545739 (by decide))
  exact collision h m139 m157562074545739 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣139+1).trans s139) ((by decide : 5∣157562074545739+1).trans s157562074545739)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^58)=2^58) (only : Only n z) :
    z∈({219055085875300925441} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({1667,219055085875300925441} : Finset ℕ)) ∩ (insert 5 ({139,157562074545739,219055085875300925441} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({1667,219055085875300925441} : Finset ℕ)) ∩ (insert 5 ({139,157562074545739,219055085875300925441} : Finset ℕ))=({219055085875300925441} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^58)=2^58) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level58
#print axioms OMA.FermatPaths.Level58.restriction
#print axioms OMA.FermatPaths.Level58.even_repeat
