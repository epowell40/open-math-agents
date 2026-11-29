import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level65

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^65)=2^65) (keep : Preserves n {357393347081793620781479724788482049}) :
    3^2∣n := by
  have e2_357393347081793620781479724788482049 := seed (r:=357393347081793620781479724788482049) level (by decide +kernel)
  have m357393347081793620781479724788482049 := member h (two_member h) OMA.WidePathPrimes.p357393347081793620781479724788482049 (by decide) e2_357393347081793620781479724788482049
  have s357393347081793620781479724788482049 := preserved_shift (keep 357393347081793620781479724788482049 (by decide) m357393347081793620781479724788482049 (by decide))
  exact square h m357393347081793620781479724788482049 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣357393347081793620781479724788482049+1).trans s357393347081793620781479724788482049)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^65)=2^65) (keep : Preserves n {357393347081793620781479724788482049}) :
    5^2∣n := by
  have e2_357393347081793620781479724788482049 := seed (r:=357393347081793620781479724788482049) level (by decide +kernel)
  have m357393347081793620781479724788482049 := member h (two_member h) OMA.WidePathPrimes.p357393347081793620781479724788482049 (by decide) e2_357393347081793620781479724788482049
  have s357393347081793620781479724788482049 := preserved_shift (keep 357393347081793620781479724788482049 (by decide) m357393347081793620781479724788482049 (by decide))
  exact square h m357393347081793620781479724788482049 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣357393347081793620781479724788482049+1).trans s357393347081793620781479724788482049)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^65)=2^65) (only : Only n z) :
    z∈({357393347081793620781479724788482049} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({357393347081793620781479724788482049} : Finset ℕ)) ∩ (insert 5 ({357393347081793620781479724788482049} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({357393347081793620781479724788482049} : Finset ℕ)) ∩ (insert 5 ({357393347081793620781479724788482049} : Finset ℕ))=({357393347081793620781479724788482049} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^65)=2^65) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level65
#print axioms OMA.FermatPaths.Level65.restriction
#print axioms OMA.FermatPaths.Level65.even_repeat
