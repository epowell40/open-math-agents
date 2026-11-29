import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level17
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^17)=2^17) (keep : Preserves n {7751061099802522589358967058392886922693580423169}) :
    3^2∣n := by
  have e2_7751061099802522589358967058392886922693580423169 := seed (r:=7751061099802522589358967058392886922693580423169) level (by decide +kernel)
  have m7751061099802522589358967058392886922693580423169 := member h (two_member h) OMA.LowClassPrimes.p7751061099802522589358967058392886922693580423169 (by decide) e2_7751061099802522589358967058392886922693580423169
  have s7751061099802522589358967058392886922693580423169 := preserved_shift (keep 7751061099802522589358967058392886922693580423169 (by decide) m7751061099802522589358967058392886922693580423169 (by decide))
  exact square h m7751061099802522589358967058392886922693580423169 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣7751061099802522589358967058392886922693580423169+1).trans s7751061099802522589358967058392886922693580423169)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^17)=2^17) (keep : Preserves n {67,1028941,231828638827,31065037602817}) :
    17^2∣n := by
  have e2_31065037602817 := seed (r:=31065037602817) level (by decide +kernel)
  have m31065037602817 := member h (two_member h) OMA.LowClassPrimes.p31065037602817 (by decide) e2_31065037602817
  have s31065037602817 := preserved_shift (keep 31065037602817 (by decide) m31065037602817 (by decide))
  have e31065037602817_67 := (by decide : 67∣31065037602817+1).trans s31065037602817
  have m67 := member h m31065037602817 OMA.FermatPathPrimes.p67 (by decide) e31065037602817_67
  have s67 := preserved_shift (keep 67 (by decide) m67 (by decide))
  have e31065037602817_231828638827 := (by decide : 231828638827∣31065037602817+1).trans s31065037602817
  have m231828638827 := member h m31065037602817 OMA.LowClassPrimes.p231828638827 (by decide) e31065037602817_231828638827
  have s231828638827 := preserved_shift (keep 231828638827 (by decide) m231828638827 (by decide))
  have e231828638827_1028941 := (by decide : 1028941∣231828638827+1).trans s231828638827
  have m1028941 := member h m231828638827 OMA.LowClassPrimes.p1028941 (by decide) e231828638827_1028941
  have s1028941 := preserved_shift (keep 1028941 (by decide) m1028941 (by decide))
  exact collision h m67 m1028941 (by decide) OMA.FermatPathPrimes.p17 (by decide) ((by decide : 17∣67+1).trans s67) ((by decide : 17∣1028941+1).trans s1028941)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^17)=2^17) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p17 (by decide) (path1 h level)
  have all : z∈(insert 3 ({7751061099802522589358967058392886922693580423169} : Finset ℕ)) ∩ (insert 17 ({67,1028941,231828638827,31065037602817} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({7751061099802522589358967058392886922693580423169} : Finset ℕ)) ∩ (insert 17 ({67,1028941,231828638827,31065037602817} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^17)=2^17) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^17)=2^17) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p17 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level17
#print axioms OMA.FermatPaths.LowClass.Level17.restriction
#print axioms OMA.FermatPaths.LowClass.Level17.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level17.even_repeat
