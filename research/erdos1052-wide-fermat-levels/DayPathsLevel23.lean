import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level23

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (keep : Preserves n {27962027,167772161}) :
    3^2∣n := by
  have e2_167772161 := seed (r:=167772161) level (by decide +kernel)
  have m167772161 := member h (two_member h) OMA.FermatPathPrimes.p167772161 (by decide) e2_167772161
  have s167772161 := preserved_shift (keep 167772161 (by decide) m167772161 (by decide))
  have e167772161_27962027 := (by decide : 27962027∣167772161+1).trans s167772161
  have m27962027 := member h m167772161 OMA.FermatPathPrimes.p27962027 (by decide) e167772161_27962027
  have s27962027 := preserved_shift (keep 27962027 (by decide) m27962027 (by decide))
  exact collision h m167772161 m27962027 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣167772161+1).trans s167772161) ((by decide : 3∣27962027+1).trans s27962027)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (keep : Preserves n {13,103,419,7541,27962027,167772161}) :
    7^2∣n := by
  have e2_167772161 := seed (r:=167772161) level (by decide +kernel)
  have m167772161 := member h (two_member h) OMA.FermatPathPrimes.p167772161 (by decide) e2_167772161
  have s167772161 := preserved_shift (keep 167772161 (by decide) m167772161 (by decide))
  have e167772161_27962027 := (by decide : 27962027∣167772161+1).trans s167772161
  have m27962027 := member h m167772161 OMA.FermatPathPrimes.p27962027 (by decide) e167772161_27962027
  have s27962027 := preserved_shift (keep 27962027 (by decide) m27962027 (by decide))
  have e27962027_103 := (by decide : 103∣27962027+1).trans s27962027
  have m103 := member h m27962027 OMA.FermatPathPrimes.p103 (by decide) e27962027_103
  have s103 := preserved_shift (keep 103 (by decide) m103 (by decide))
  have e103_13 := (by decide : 13∣103+1).trans s103
  have m13 := member h m103 OMA.FermatPathPrimes.p13 (by decide) e103_13
  have s13 := preserved_shift (keep 13 (by decide) m13 (by decide))
  have e27962027_7541 := (by decide : 7541∣27962027+1).trans s27962027
  have m7541 := member h m27962027 OMA.FermatPathPrimes.p7541 (by decide) e27962027_7541
  have s7541 := preserved_shift (keep 7541 (by decide) m7541 (by decide))
  have e7541_419 := (by decide : 419∣7541+1).trans s7541
  have m419 := member h m7541 OMA.FermatPathPrimes.p419 (by decide) e7541_419
  have s419 := preserved_shift (keep 419 (by decide) m419 (by decide))
  exact collision h m13 m419 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣13+1).trans s13) ((by decide : 7∣419+1).trans s419)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (only : Only n z) :
    z∈({27962027,167772161} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({27962027,167772161} : Finset ℕ)) ∩ (insert 7 ({13,103,419,7541,27962027,167772161} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({27962027,167772161} : Finset ℕ)) ∩ (insert 7 ({13,103,419,7541,27962027,167772161} : Finset ℕ))=({27962027,167772161} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^23)=2^23) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level23
#print axioms OMA.FermatPaths.Level23.restriction
#print axioms OMA.FermatPaths.Level23.even_repeat
