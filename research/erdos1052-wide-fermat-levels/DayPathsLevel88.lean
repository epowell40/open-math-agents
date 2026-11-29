import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level88

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^88)=2^88) (keep : Preserves n {148481934042154969241780501829489000449}) :
    5^2∣n := by
  have e2_148481934042154969241780501829489000449 := seed (r:=148481934042154969241780501829489000449) level (by decide +kernel)
  have m148481934042154969241780501829489000449 := member h (two_member h) OMA.WidePathPrimes.p148481934042154969241780501829489000449 (by decide) e2_148481934042154969241780501829489000449
  have s148481934042154969241780501829489000449 := preserved_shift (keep 148481934042154969241780501829489000449 (by decide) m148481934042154969241780501829489000449 (by decide))
  exact square h m148481934042154969241780501829489000449 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣148481934042154969241780501829489000449+1).trans s148481934042154969241780501829489000449)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^88)=2^88) (keep : Preserves n {11,373,148481934042154969241780501829489000449}) :
    3^2∣n := by
  have e2_148481934042154969241780501829489000449 := seed (r:=148481934042154969241780501829489000449) level (by decide +kernel)
  have m148481934042154969241780501829489000449 := member h (two_member h) OMA.WidePathPrimes.p148481934042154969241780501829489000449 (by decide) e2_148481934042154969241780501829489000449
  have s148481934042154969241780501829489000449 := preserved_shift (keep 148481934042154969241780501829489000449 (by decide) m148481934042154969241780501829489000449 (by decide))
  have e148481934042154969241780501829489000449_373 := (by decide : 373∣148481934042154969241780501829489000449+1).trans s148481934042154969241780501829489000449
  have m373 := member h m148481934042154969241780501829489000449 OMA.WidePathPrimes.p373 (by decide) e148481934042154969241780501829489000449_373
  have s373 := preserved_shift (keep 373 (by decide) m373 (by decide))
  have e373_11 := (by decide : 11∣373+1).trans s373
  have m11 := member h m373 OMA.FermatPathPrimes.p11 (by decide) e373_11
  have s11 := preserved_shift (keep 11 (by decide) m11 (by decide))
  exact collision h m148481934042154969241780501829489000449 m11 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣148481934042154969241780501829489000449+1).trans s148481934042154969241780501829489000449) ((by decide : 3∣11+1).trans s11)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^88)=2^88) (only : Only n z) :
    z∈({148481934042154969241780501829489000449} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 5 ({148481934042154969241780501829489000449} : Finset ℕ)) ∩ (insert 3 ({11,373,148481934042154969241780501829489000449} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 5 ({148481934042154969241780501829489000449} : Finset ℕ)) ∩ (insert 3 ({11,373,148481934042154969241780501829489000449} : Finset ℕ))=({148481934042154969241780501829489000449} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^88)=2^88) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level88
#print axioms OMA.FermatPaths.Level88.restriction
#print axioms OMA.FermatPaths.Level88.even_repeat
