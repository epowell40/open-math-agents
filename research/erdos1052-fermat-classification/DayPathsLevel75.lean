import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level75

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^75)=2^75) (keep : Preserves n {17,520961043404985083798310879233}) :
    3^2∣n := by
  have e2_520961043404985083798310879233 := seed (r:=520961043404985083798310879233) level (by decide +kernel)
  have m520961043404985083798310879233 := member h (two_member h) OMA.WidePathPrimes.p520961043404985083798310879233 (by decide) e2_520961043404985083798310879233
  have s520961043404985083798310879233 := preserved_shift (keep 520961043404985083798310879233 (by decide) m520961043404985083798310879233 (by decide))
  have e520961043404985083798310879233_17 := (by decide : 17∣520961043404985083798310879233+1).trans s520961043404985083798310879233
  have m17 := member h m520961043404985083798310879233 OMA.FermatPathPrimes.p17 (by decide) e520961043404985083798310879233_17
  have s17 := preserved_shift (keep 17 (by decide) m17 (by decide))
  exact collision h m520961043404985083798310879233 m17 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣520961043404985083798310879233+1).trans s520961043404985083798310879233) ((by decide : 3∣17+1).trans s17)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^75)=2^75) (keep : Preserves n {43,138039492158183647005381791,520961043404985083798310879233}) :
    11^2∣n := by
  have e2_520961043404985083798310879233 := seed (r:=520961043404985083798310879233) level (by decide +kernel)
  have m520961043404985083798310879233 := member h (two_member h) OMA.WidePathPrimes.p520961043404985083798310879233 (by decide) e2_520961043404985083798310879233
  have s520961043404985083798310879233 := preserved_shift (keep 520961043404985083798310879233 (by decide) m520961043404985083798310879233 (by decide))
  have e520961043404985083798310879233_138039492158183647005381791 := (by decide : 138039492158183647005381791∣520961043404985083798310879233+1).trans s520961043404985083798310879233
  have m138039492158183647005381791 := member h m520961043404985083798310879233 OMA.WidePathPrimes.p138039492158183647005381791 (by decide) e520961043404985083798310879233_138039492158183647005381791
  have s138039492158183647005381791 := preserved_shift (keep 138039492158183647005381791 (by decide) m138039492158183647005381791 (by decide))
  have e138039492158183647005381791_43 := (by decide : 43∣138039492158183647005381791+1).trans s138039492158183647005381791
  have m43 := member h m138039492158183647005381791 OMA.FermatPathPrimes.p43 (by decide) e138039492158183647005381791_43
  have s43 := preserved_shift (keep 43 (by decide) m43 (by decide))
  exact collision h m138039492158183647005381791 m43 (by decide) OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11∣138039492158183647005381791+1).trans s138039492158183647005381791) ((by decide : 11∣43+1).trans s43)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^75)=2^75) (only : Only n z) :
    z∈({520961043404985083798310879233} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path1 h level)
  have all : z∈(insert 3 ({17,520961043404985083798310879233} : Finset ℕ)) ∩ (insert 11 ({43,138039492158183647005381791,520961043404985083798310879233} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({17,520961043404985083798310879233} : Finset ℕ)) ∩ (insert 11 ({43,138039492158183647005381791,520961043404985083798310879233} : Finset ℕ))=({520961043404985083798310879233} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^75)=2^75) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p11 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level75
#print axioms OMA.FermatPaths.Level75.restriction
#print axioms OMA.FermatPaths.Level75.even_repeat
