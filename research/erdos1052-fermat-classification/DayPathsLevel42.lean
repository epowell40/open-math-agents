import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level42

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^42)=2^42) (keep : Preserves n {3916660235220715932328394753}) :
    3^2∣n := by
  have e2_3916660235220715932328394753 := seed (r:=3916660235220715932328394753) level (by decide +kernel)
  have m3916660235220715932328394753 := member h (two_member h) OMA.FermatPathPrimes.p3916660235220715932328394753 (by decide) e2_3916660235220715932328394753
  have s3916660235220715932328394753 := preserved_shift (keep 3916660235220715932328394753 (by decide) m3916660235220715932328394753 (by decide))
  exact square h m3916660235220715932328394753 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣3916660235220715932328394753+1).trans s3916660235220715932328394753)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^42)=2^42) (keep : Preserves n {5235749,341852523707,69545110012857251,1529992420282859521}) :
    5^2∣n := by
  have e2_1529992420282859521 := seed (r:=1529992420282859521) level (by decide +kernel)
  have m1529992420282859521 := member h (two_member h) OMA.FermatPathPrimes.p1529992420282859521 (by decide) e2_1529992420282859521
  have s1529992420282859521 := preserved_shift (keep 1529992420282859521 (by decide) m1529992420282859521 (by decide))
  have e1529992420282859521_69545110012857251 := (by decide : 69545110012857251∣1529992420282859521+1).trans s1529992420282859521
  have m69545110012857251 := member h m1529992420282859521 OMA.FermatPathPrimes.p69545110012857251 (by decide) e1529992420282859521_69545110012857251
  have s69545110012857251 := preserved_shift (keep 69545110012857251 (by decide) m69545110012857251 (by decide))
  have e69545110012857251_341852523707 := (by decide : 341852523707∣69545110012857251+1).trans s69545110012857251
  have m341852523707 := member h m69545110012857251 OMA.FermatPathPrimes.p341852523707 (by decide) e69545110012857251_341852523707
  have s341852523707 := preserved_shift (keep 341852523707 (by decide) m341852523707 (by decide))
  have e341852523707_5235749 := (by decide : 5235749∣341852523707+1).trans s341852523707
  have m5235749 := member h m341852523707 OMA.FermatPathPrimes.p5235749 (by decide) e341852523707_5235749
  have s5235749 := preserved_shift (keep 5235749 (by decide) m5235749 (by decide))
  exact square h m5235749 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣5235749+1).trans s5235749)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^42)=2^42) (only : Only n z) :
    z∈(∅ : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({3916660235220715932328394753} : Finset ℕ)) ∩ (insert 5 ({5235749,341852523707,69545110012857251,1529992420282859521} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({3916660235220715932328394753} : Finset ℕ)) ∩ (insert 5 ({5235749,341852523707,69545110012857251,1529992420282859521} : Finset ℕ))=(∅ : Finset ℕ) by decide) ▸ all

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^42)=2^42) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (restriction h level only)

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^42)=2^42) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level42
#print axioms OMA.FermatPaths.Level42.restriction
#print axioms OMA.FermatPaths.Level42.two_repeats
#print axioms OMA.FermatPaths.Level42.even_repeat
