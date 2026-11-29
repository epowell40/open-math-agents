import DayFermatPaths
import DayLowClassPrime06

namespace OMA.FermatPaths.LowClass.Level11
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^11)=2^11) (keep : Preserves n {974849}) :
    5^2∣n := by
  have e2_974849 := seed (r:=974849) level (by decide +kernel)
  have m974849 := member h (two_member h) OMA.LowClassPrimes.p974849 (by decide) e2_974849
  have s974849 := preserved_shift (keep 974849 (by decide) m974849 (by decide))
  exact square h m974849 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣974849+1).trans s974849)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^11)=2^11) (keep : Preserves n {3560841906445833920513}) :
    3^2∣n := by
  have e2_3560841906445833920513 := seed (r:=3560841906445833920513) level (by decide +kernel)
  have m3560841906445833920513 := member h (two_member h) OMA.LowClassPrimes.p3560841906445833920513 (by decide) e2_3560841906445833920513
  have s3560841906445833920513 := preserved_shift (keep 3560841906445833920513 (by decide) m3560841906445833920513 (by decide))
  exact square h m3560841906445833920513 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣3560841906445833920513+1).trans s3560841906445833920513)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^11)=2^11) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 5 ({974849} : Finset ℕ)) ∩ (insert 3 ({3560841906445833920513} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 5 ({974849} : Finset ℕ)) ∩ (insert 3 ({3560841906445833920513} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^11)=2^11) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^11)=2^11) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowClass.Level11
#print axioms OMA.FermatPaths.LowClass.Level11.restriction
#print axioms OMA.FermatPaths.LowClass.Level11.two_repeats
#print axioms OMA.FermatPaths.LowClass.Level11.even_repeat
