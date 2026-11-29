import DayFermatPaths
import DayLowExtraPrime03

namespace OMA.FermatPaths.LowExtra.Level8
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^8)=2^8) (keep : Preserves n {6813678835133,93461639715357977769163558199606896584051237541638188580280321}) :
    3^2∣n := by
  have e2_93461639715357977769163558199606896584051237541638188580280321 := seed (r:=93461639715357977769163558199606896584051237541638188580280321) level (by decide +kernel)
  have m93461639715357977769163558199606896584051237541638188580280321 := member h (two_member h) OMA.LowExtraPrimes.p93461639715357977769163558199606896584051237541638188580280321 (by decide) e2_93461639715357977769163558199606896584051237541638188580280321
  have s93461639715357977769163558199606896584051237541638188580280321 := preserved_shift (keep 93461639715357977769163558199606896584051237541638188580280321 (by decide) m93461639715357977769163558199606896584051237541638188580280321 (by decide))
  have e93461639715357977769163558199606896584051237541638188580280321_6813678835133 := (by decide : 6813678835133∣93461639715357977769163558199606896584051237541638188580280321+1).trans s93461639715357977769163558199606896584051237541638188580280321
  have m6813678835133 := member h m93461639715357977769163558199606896584051237541638188580280321 OMA.LowExtraPrimes.p6813678835133 (by decide) e93461639715357977769163558199606896584051237541638188580280321_6813678835133
  have s6813678835133 := preserved_shift (keep 6813678835133 (by decide) m6813678835133 (by decide))
  exact square h m6813678835133 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣6813678835133+1).trans s6813678835133)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^8)=2^8) (keep : Preserves n {11621,4442124751,206487726925483,1238926361552897}) :
    13^2∣n := by
  have e2_1238926361552897 := seed (r:=1238926361552897) level (by decide +kernel)
  have m1238926361552897 := member h (two_member h) OMA.LowClassPrimes.p1238926361552897 (by decide) e2_1238926361552897
  have s1238926361552897 := preserved_shift (keep 1238926361552897 (by decide) m1238926361552897 (by decide))
  have e1238926361552897_206487726925483 := (by decide : 206487726925483∣1238926361552897+1).trans s1238926361552897
  have m206487726925483 := member h m1238926361552897 OMA.LowClassPrimes.p206487726925483 (by decide) e1238926361552897_206487726925483
  have s206487726925483 := preserved_shift (keep 206487726925483 (by decide) m206487726925483 (by decide))
  have e206487726925483_11621 := (by decide : 11621∣206487726925483+1).trans s206487726925483
  have m11621 := member h m206487726925483 OMA.LowClassPrimes.p11621 (by decide) e206487726925483_11621
  have s11621 := preserved_shift (keep 11621 (by decide) m11621 (by decide))
  have e206487726925483_4442124751 := (by decide : 4442124751∣206487726925483+1).trans s206487726925483
  have m4442124751 := member h m206487726925483 OMA.LowClassPrimes.p4442124751 (by decide) e206487726925483_4442124751
  have s4442124751 := preserved_shift (keep 4442124751 (by decide) m4442124751 (by decide))
  exact collision h m11621 m4442124751 (by decide) OMA.FermatPathPrimes.p13 (by decide) ((by decide : 13∣11621+1).trans s11621) ((by decide : 13∣4442124751+1).trans s4442124751)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^8)=2^8) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p13 (by decide) (path1 h level)
  have all : z∈(insert 3 ({6813678835133,93461639715357977769163558199606896584051237541638188580280321} : Finset ℕ)) ∩ (insert 13 ({11621,4442124751,206487726925483,1238926361552897} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({6813678835133,93461639715357977769163558199606896584051237541638188580280321} : Finset ℕ)) ∩ (insert 13 ({11621,4442124751,206487726925483,1238926361552897} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^8)=2^8) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^8)=2^8) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p13 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.LowExtra.Level8
#print axioms OMA.FermatPaths.LowExtra.Level8.restriction
#print axioms OMA.FermatPaths.LowExtra.Level8.two_repeats
#print axioms OMA.FermatPaths.LowExtra.Level8.even_repeat
