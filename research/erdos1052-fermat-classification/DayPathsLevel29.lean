import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level29

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^29)=2^29) (keep : Preserves n {2405286912458753}) :
    3^2∣n := by
  have e2_2405286912458753 := seed (r:=2405286912458753) level (by decide +kernel)
  have m2405286912458753 := member h (two_member h) OMA.FermatPathPrimes.p2405286912458753 (by decide) e2_2405286912458753
  have s2405286912458753 := preserved_shift (keep 2405286912458753 (by decide) m2405286912458753 (by decide))
  exact square h m2405286912458753 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣2405286912458753+1).trans s2405286912458753)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^29)=2^29) (keep : Preserves n {199,133627050692153,2405286912458753}) :
    5^2∣n := by
  have e2_2405286912458753 := seed (r:=2405286912458753) level (by decide +kernel)
  have m2405286912458753 := member h (two_member h) OMA.FermatPathPrimes.p2405286912458753 (by decide) e2_2405286912458753
  have s2405286912458753 := preserved_shift (keep 2405286912458753 (by decide) m2405286912458753 (by decide))
  have e2405286912458753_133627050692153 := (by decide : 133627050692153∣2405286912458753+1).trans s2405286912458753
  have m133627050692153 := member h m2405286912458753 OMA.FermatPathPrimes.p133627050692153 (by decide) e2405286912458753_133627050692153
  have s133627050692153 := preserved_shift (keep 133627050692153 (by decide) m133627050692153 (by decide))
  have e133627050692153_199 := (by decide : 199∣133627050692153+1).trans s133627050692153
  have m199 := member h m133627050692153 OMA.FermatPathPrimes.p199 (by decide) e133627050692153_199
  have s199 := preserved_shift (keep 199 (by decide) m199 (by decide))
  exact square h m199 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣199+1).trans s199)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^29)=2^29) (only : Only n z) :
    z∈({2405286912458753} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({2405286912458753} : Finset ℕ)) ∩ (insert 5 ({199,133627050692153,2405286912458753} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({2405286912458753} : Finset ℕ)) ∩ (insert 5 ({199,133627050692153,2405286912458753} : Finset ℕ))=({2405286912458753} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^29)=2^29) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level29
#print axioms OMA.FermatPaths.Level29.restriction
#print axioms OMA.FermatPaths.Level29.even_repeat
