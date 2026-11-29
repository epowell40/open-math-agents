import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level7
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^7)=2^7) (keep : Preserves n {37967,13562889751591,59649589127497217}) :
    3^2∣n := by
  have e2_59649589127497217 := seed (r:=59649589127497217) level (by decide +kernel)
  have m59649589127497217 := member h (two_member h) OMA.LowClassPrimes.p59649589127497217 (by decide) e2_59649589127497217
  have s59649589127497217 := preserved_shift (keep 59649589127497217 (by decide) m59649589127497217 (by decide))
  have e59649589127497217_13562889751591 := (by decide : 13562889751591∣59649589127497217+1).trans s59649589127497217
  have m13562889751591 := member h m59649589127497217 OMA.LowClassPrimes.p13562889751591 (by decide) e59649589127497217_13562889751591
  have s13562889751591 := preserved_shift (keep 13562889751591 (by decide) m13562889751591 (by decide))
  have e13562889751591_37967 := (by decide : 37967∣13562889751591+1).trans s13562889751591
  have m37967 := member h m13562889751591 OMA.LowClassPrimes.p37967 (by decide) e13562889751591_37967
  have s37967 := preserved_shift (keep 37967 (by decide) m37967 (by decide))
  exact collision h m59649589127497217 m37967 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣59649589127497217+1).trans s59649589127497217) ((by decide : 3∣37967+1).trans s37967)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^7)=2^7) (keep : Preserves n {71699,407477800048937789623,5704689200685129054721}) :
    5^2∣n := by
  have e2_5704689200685129054721 := seed (r:=5704689200685129054721) level (by decide +kernel)
  have m5704689200685129054721 := member h (two_member h) OMA.LowClassPrimes.p5704689200685129054721 (by decide) e2_5704689200685129054721
  have s5704689200685129054721 := preserved_shift (keep 5704689200685129054721 (by decide) m5704689200685129054721 (by decide))
  have e5704689200685129054721_407477800048937789623 := (by decide : 407477800048937789623∣5704689200685129054721+1).trans s5704689200685129054721
  have m407477800048937789623 := member h m5704689200685129054721 OMA.LowClassPrimes.p407477800048937789623 (by decide) e5704689200685129054721_407477800048937789623
  have s407477800048937789623 := preserved_shift (keep 407477800048937789623 (by decide) m407477800048937789623 (by decide))
  have e407477800048937789623_71699 := (by decide : 71699∣407477800048937789623+1).trans s407477800048937789623
  have m71699 := member h m407477800048937789623 OMA.LowClassPrimes.p71699 (by decide) e407477800048937789623_71699
  have s71699 := preserved_shift (keep 71699 (by decide) m71699 (by decide))
  exact square h m71699 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣71699+1).trans s71699)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^7)=2^7) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({37967,13562889751591,59649589127497217} : Finset ℕ)) ∩ (insert 5 ({71699,407477800048937789623,5704689200685129054721} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({37967,13562889751591,59649589127497217} : Finset ℕ)) ∩ (insert 5 ({71699,407477800048937789623,5704689200685129054721} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^7)=2^7) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^7)=2^7) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level7
#print axioms OMA.FermatPaths.LowClass.Level7.restriction
#print axioms OMA.FermatPaths.LowClass.Level7.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level7.even_repeat
