import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level81

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^81)=2^81) (keep : Preserves n {13,5241902353849032101525979137}) :
    7^2∣n := by
  have e2_5241902353849032101525979137 := seed (r:=5241902353849032101525979137) level (by decide +kernel)
  have m5241902353849032101525979137 := member h (two_member h) OMA.WidePathPrimes.p5241902353849032101525979137 (by decide) e2_5241902353849032101525979137
  have s5241902353849032101525979137 := preserved_shift (keep 5241902353849032101525979137 (by decide) m5241902353849032101525979137 (by decide))
  have e5241902353849032101525979137_13 := (by decide : 13∣5241902353849032101525979137+1).trans s5241902353849032101525979137
  have m13 := member h m5241902353849032101525979137 OMA.FermatPathPrimes.p13 (by decide) e5241902353849032101525979137_13
  have s13 := preserved_shift (keep 13 (by decide) m13 (by decide))
  exact collision h m5241902353849032101525979137 m13 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣5241902353849032101525979137+1).trans s5241902353849032101525979137) ((by decide : 7∣13+1).trans s13)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^81)=2^81) (keep : Preserves n {227,5241902353849032101525979137}) :
    3^2∣n := by
  have e2_5241902353849032101525979137 := seed (r:=5241902353849032101525979137) level (by decide +kernel)
  have m5241902353849032101525979137 := member h (two_member h) OMA.WidePathPrimes.p5241902353849032101525979137 (by decide) e2_5241902353849032101525979137
  have s5241902353849032101525979137 := preserved_shift (keep 5241902353849032101525979137 (by decide) m5241902353849032101525979137 (by decide))
  have e5241902353849032101525979137_227 := (by decide : 227∣5241902353849032101525979137+1).trans s5241902353849032101525979137
  have m227 := member h m5241902353849032101525979137 OMA.SparsePowerPrimes.p227 (by decide) e5241902353849032101525979137_227
  have s227 := preserved_shift (keep 227 (by decide) m227 (by decide))
  exact collision h m5241902353849032101525979137 m227 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣5241902353849032101525979137+1).trans s5241902353849032101525979137) ((by decide : 3∣227+1).trans s227)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^81)=2^81) (only : Only n z) :
    z∈({5241902353849032101525979137} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 7 ({13,5241902353849032101525979137} : Finset ℕ)) ∩ (insert 3 ({227,5241902353849032101525979137} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 7 ({13,5241902353849032101525979137} : Finset ℕ)) ∩ (insert 3 ({227,5241902353849032101525979137} : Finset ℕ))=({5241902353849032101525979137} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^81)=2^81) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)



end OMA.FermatPaths.Level81
#print axioms OMA.FermatPaths.Level81.restriction
#print axioms OMA.FermatPaths.Level81.even_repeat
