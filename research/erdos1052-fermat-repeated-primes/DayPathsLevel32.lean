import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level32

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^32)=2^32) (keep : Preserves n {5,167,12704513261569,25409026523137}) :
    3^2∣n := by
  have e2_25409026523137 := seed (r:=25409026523137) level (by decide +kernel)
  have m25409026523137 := member h (two_member h) OMA.FermatPathPrimes.p25409026523137 (by decide) e2_25409026523137
  have s25409026523137 := preserved_shift (keep 25409026523137 (by decide) m25409026523137 (by decide))
  have e25409026523137_12704513261569 := (by decide : 12704513261569∣25409026523137+1).trans s25409026523137
  have m12704513261569 := member h m25409026523137 OMA.FermatPathPrimes.p12704513261569 (by decide) e25409026523137_12704513261569
  have s12704513261569 := preserved_shift (keep 12704513261569 (by decide) m12704513261569 (by decide))
  have e12704513261569_5 := (by decide : 5∣12704513261569+1).trans s12704513261569
  have m5 := member h m12704513261569 OMA.FermatPathPrimes.p5 (by decide) e12704513261569_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  have e12704513261569_167 := (by decide : 167∣12704513261569+1).trans s12704513261569
  have m167 := member h m12704513261569 OMA.FermatPathPrimes.p167 (by decide) e12704513261569_167
  have s167 := preserved_shift (keep 167 (by decide) m167 (by decide))
  exact collision h m5 m167 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣5+1).trans s5) ((by decide : 3∣167+1).trans s167)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^32)=2^32) (keep : Preserves n {13,11717,281207,12704513261569,25409026523137}) :
    7^2∣n := by
  have e2_25409026523137 := seed (r:=25409026523137) level (by decide +kernel)
  have m25409026523137 := member h (two_member h) OMA.FermatPathPrimes.p25409026523137 (by decide) e2_25409026523137
  have s25409026523137 := preserved_shift (keep 25409026523137 (by decide) m25409026523137 (by decide))
  have e25409026523137_12704513261569 := (by decide : 12704513261569∣25409026523137+1).trans s25409026523137
  have m12704513261569 := member h m25409026523137 OMA.FermatPathPrimes.p12704513261569 (by decide) e25409026523137_12704513261569
  have s12704513261569 := preserved_shift (keep 12704513261569 (by decide) m12704513261569 (by decide))
  have e12704513261569_13 := (by decide : 13∣12704513261569+1).trans s12704513261569
  have m13 := member h m12704513261569 OMA.FermatPathPrimes.p13 (by decide) e12704513261569_13
  have s13 := preserved_shift (keep 13 (by decide) m13 (by decide))
  have e12704513261569_281207 := (by decide : 281207∣12704513261569+1).trans s12704513261569
  have m281207 := member h m12704513261569 OMA.FermatPathPrimes.p281207 (by decide) e12704513261569_281207
  have s281207 := preserved_shift (keep 281207 (by decide) m281207 (by decide))
  have e281207_11717 := (by decide : 11717∣281207+1).trans s281207
  have m11717 := member h m281207 OMA.FermatPathPrimes.p11717 (by decide) e281207_11717
  have s11717 := preserved_shift (keep 11717 (by decide) m11717 (by decide))
  exact collision h m13 m11717 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣13+1).trans s13) ((by decide : 7∣11717+1).trans s11717)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^32)=2^32) (only : Only n z) :
    z∈({12704513261569,25409026523137} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,167,12704513261569,25409026523137} : Finset ℕ)) ∩ (insert 7 ({13,11717,281207,12704513261569,25409026523137} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,167,12704513261569,25409026523137} : Finset ℕ)) ∩ (insert 7 ({13,11717,281207,12704513261569,25409026523137} : Finset ℕ))=({12704513261569,25409026523137} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^32)=2^32) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level32
#print axioms OMA.FermatPaths.Level32.restriction
#print axioms OMA.FermatPaths.Level32.even_repeat
