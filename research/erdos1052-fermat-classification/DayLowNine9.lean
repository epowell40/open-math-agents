import DayFermatPaths
import DayLowNinePrime00

namespace OMA.FermatPaths.LowNine.Level9
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^9)=2^9) (keep : Preserves n {2424833}) :
    3^2∣n := by
  have e2_2424833 := seed (r:=2424833) level (by decide +kernel)
  have m2424833 := member h (two_member h) OMA.LowClassPrimes.p2424833 (by decide) e2_2424833
  have s2424833 := preserved_shift (keep 2424833 (by decide) m2424833 (by decide))
  exact square h m2424833 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣2424833+1).trans s2424833)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^9)=2^9) (keep : Preserves n {293,167982422287027,7455602825647884208337395736200454918783366342657}) :
    7^2∣n := by
  have e2_7455602825647884208337395736200454918783366342657 := seed (r:=7455602825647884208337395736200454918783366342657) level (by decide +kernel)
  have m7455602825647884208337395736200454918783366342657 := member h (two_member h) OMA.LowNinePrimes.p7455602825647884208337395736200454918783366342657 (by decide) e2_7455602825647884208337395736200454918783366342657
  have s7455602825647884208337395736200454918783366342657 := preserved_shift (keep 7455602825647884208337395736200454918783366342657 (by decide) m7455602825647884208337395736200454918783366342657 (by decide))
  have e7455602825647884208337395736200454918783366342657_167982422287027 := (by decide : 167982422287027∣7455602825647884208337395736200454918783366342657+1).trans s7455602825647884208337395736200454918783366342657
  have m167982422287027 := member h m7455602825647884208337395736200454918783366342657 OMA.LowNinePrimes.p167982422287027 (by decide) e7455602825647884208337395736200454918783366342657_167982422287027
  have s167982422287027 := preserved_shift (keep 167982422287027 (by decide) m167982422287027 (by decide))
  have e167982422287027_293 := (by decide : 293∣167982422287027+1).trans s167982422287027
  have m293 := member h m167982422287027 OMA.SevenMultPrimes.p293 (by decide) e167982422287027_293
  have s293 := preserved_shift (keep 293 (by decide) m293 (by decide))
  exact square h m293 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣293+1).trans s293)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^9)=2^9) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({2424833} : Finset ℕ)) ∩ (insert 7 ({293,167982422287027,7455602825647884208337395736200454918783366342657} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({2424833} : Finset ℕ)) ∩ (insert 7 ({293,167982422287027,7455602825647884208337395736200454918783366342657} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^9)=2^9) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^9)=2^9) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowNine.Level9
#print axioms OMA.FermatPaths.LowNine.Level9.restriction
#print axioms OMA.FermatPaths.LowNine.Level9.two_repeats
#print axioms OMA.FermatPaths.LowNine.Level9.even_repeat
