import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level19
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^19)=2^19) (keep : Preserves n {5,70525124609}) :
    3^2∣n := by
  have e2_70525124609 := seed (r:=70525124609) level (by decide +kernel)
  have m70525124609 := member h (two_member h) OMA.LowClassPrimes.p70525124609 (by decide) e2_70525124609
  have s70525124609 := preserved_shift (keep 70525124609 (by decide) m70525124609 (by decide))
  have e70525124609_5 := (by decide : 5∣70525124609+1).trans s70525124609
  have m5 := member h m70525124609 OMA.FermatPathPrimes.p5 (by decide) e70525124609_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m70525124609 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣70525124609+1).trans s70525124609) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^19)=2^19) (keep : Preserves n {577,1153,37590055514133754286524446080499713}) :
    17^2∣n := by
  have e2_37590055514133754286524446080499713 := seed (r:=37590055514133754286524446080499713) level (by decide +kernel)
  have m37590055514133754286524446080499713 := member h (two_member h) OMA.LowClassPrimes.p37590055514133754286524446080499713 (by decide) e2_37590055514133754286524446080499713
  have s37590055514133754286524446080499713 := preserved_shift (keep 37590055514133754286524446080499713 (by decide) m37590055514133754286524446080499713 (by decide))
  have e37590055514133754286524446080499713_1153 := (by decide : 1153∣37590055514133754286524446080499713+1).trans s37590055514133754286524446080499713
  have m1153 := member h m37590055514133754286524446080499713 OMA.LowClassPrimes.p1153 (by decide) e37590055514133754286524446080499713_1153
  have s1153 := preserved_shift (keep 1153 (by decide) m1153 (by decide))
  have e1153_577 := (by decide : 577∣1153+1).trans s1153
  have m577 := member h m1153 OMA.SevenMultPrimes.p577 (by decide) e1153_577
  have s577 := preserved_shift (keep 577 (by decide) m577 (by decide))
  exact square h m577 OMA.FermatPathPrimes.p17 (by decide) ((by decide : 17^2∣577+1).trans s577)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^19)=2^19) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p17 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,70525124609} : Finset ℕ)) ∩ (insert 17 ({577,1153,37590055514133754286524446080499713} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,70525124609} : Finset ℕ)) ∩ (insert 17 ({577,1153,37590055514133754286524446080499713} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^19)=2^19) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^19)=2^19) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p17 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level19
#print axioms OMA.FermatPaths.LowClass.Level19.restriction
#print axioms OMA.FermatPaths.LowClass.Level19.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level19.even_repeat
