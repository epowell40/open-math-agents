import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level21

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (keep : Preserves n {10487,4485296422913}) :
    3^2∣n := by
  have e2_4485296422913 := seed (r:=4485296422913) level (by decide +kernel)
  have m4485296422913 := member h (two_member h) OMA.FermatPathPrimes.p4485296422913 (by decide) e2_4485296422913
  have s4485296422913 := preserved_shift (keep 4485296422913 (by decide) m4485296422913 (by decide))
  have e4485296422913_10487 := (by decide : 10487∣4485296422913+1).trans s4485296422913
  have m10487 := member h m4485296422913 OMA.FermatPathPrimes.p10487 (by decide) e4485296422913_10487
  have s10487 := preserved_shift (keep 10487 (by decide) m10487 (by decide))
  exact collision h m4485296422913 m10487 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣4485296422913+1).trans s4485296422913) ((by decide : 3∣10487+1).trans s10487)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (keep : Preserves n {10487,81281,4485296422913}) :
    19^2∣n := by
  have e2_4485296422913 := seed (r:=4485296422913) level (by decide +kernel)
  have m4485296422913 := member h (two_member h) OMA.FermatPathPrimes.p4485296422913 (by decide) e2_4485296422913
  have s4485296422913 := preserved_shift (keep 4485296422913 (by decide) m4485296422913 (by decide))
  have e4485296422913_10487 := (by decide : 10487∣4485296422913+1).trans s4485296422913
  have m10487 := member h m4485296422913 OMA.FermatPathPrimes.p10487 (by decide) e4485296422913_10487
  have s10487 := preserved_shift (keep 10487 (by decide) m10487 (by decide))
  have e4485296422913_81281 := (by decide : 81281∣4485296422913+1).trans s4485296422913
  have m81281 := member h m4485296422913 OMA.FermatPathPrimes.p81281 (by decide) e4485296422913_81281
  have s81281 := preserved_shift (keep 81281 (by decide) m81281 (by decide))
  exact collision h m10487 m81281 (by decide) OMA.FermatPathPrimes.p19 (by decide) ((by decide : 19∣10487+1).trans s10487) ((by decide : 19∣81281+1).trans s81281)

private theorem path2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (keep : Preserves n {81281,4485296422913}) :
    3^2∣n := by
  have e2_4485296422913 := seed (r:=4485296422913) level (by decide +kernel)
  have m4485296422913 := member h (two_member h) OMA.FermatPathPrimes.p4485296422913 (by decide) e2_4485296422913
  have s4485296422913 := preserved_shift (keep 4485296422913 (by decide) m4485296422913 (by decide))
  have e4485296422913_81281 := (by decide : 81281∣4485296422913+1).trans s4485296422913
  have m81281 := member h m4485296422913 OMA.FermatPathPrimes.p81281 (by decide) e4485296422913_81281
  have s81281 := preserved_shift (keep 81281 (by decide) m81281 (by decide))
  exact collision h m4485296422913 m81281 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣4485296422913+1).trans s4485296422913) ((by decide : 3∣81281+1).trans s81281)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (only : Only n z) :
    z∈({4485296422913} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p19 (by decide) (path1 h level)
  have g2 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path2 h level)
  have all : z∈(insert 3 ({10487,4485296422913} : Finset ℕ)) ∩ (insert 19 ({10487,81281,4485296422913} : Finset ℕ)) ∩ (insert 3 ({81281,4485296422913} : Finset ℕ)) := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨g0,g1⟩,g2⟩
  exact (show (insert 3 ({10487,4485296422913} : Finset ℕ)) ∩ (insert 19 ({10487,81281,4485296422913} : Finset ℕ)) ∩ (insert 3 ({81281,4485296422913} : Finset ℕ))=({4485296422913} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^21)=2^21) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p19 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level21
#print axioms OMA.FermatPaths.Level21.restriction
#print axioms OMA.FermatPaths.Level21.even_repeat
