import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level28

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^28)=2^28) (keep : Preserves n {5,1766730974551267606529}) :
    3^2∣n := by
  have e2_1766730974551267606529 := seed (r:=1766730974551267606529) level (by decide +kernel)
  have m1766730974551267606529 := member h (two_member h) OMA.FermatPathPrimes.p1766730974551267606529 (by decide) e2_1766730974551267606529
  have s1766730974551267606529 := preserved_shift (keep 1766730974551267606529 (by decide) m1766730974551267606529 (by decide))
  have e1766730974551267606529_5 := (by decide : 5∣1766730974551267606529+1).trans s1766730974551267606529
  have m5 := member h m1766730974551267606529 OMA.FermatPathPrimes.p5 (by decide) e1766730974551267606529_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m1766730974551267606529 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣1766730974551267606529+1).trans s1766730974551267606529) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^28)=2^28) (keep : Preserves n {43,257,122109957139,1766730974551267606529}) :
    11^2∣n := by
  have e2_1766730974551267606529 := seed (r:=1766730974551267606529) level (by decide +kernel)
  have m1766730974551267606529 := member h (two_member h) OMA.FermatPathPrimes.p1766730974551267606529 (by decide) e2_1766730974551267606529
  have s1766730974551267606529 := preserved_shift (keep 1766730974551267606529 (by decide) m1766730974551267606529 (by decide))
  have e1766730974551267606529_122109957139 := (by decide : 122109957139∣1766730974551267606529+1).trans s1766730974551267606529
  have m122109957139 := member h m1766730974551267606529 OMA.FermatPathPrimes.p122109957139 (by decide) e1766730974551267606529_122109957139
  have s122109957139 := preserved_shift (keep 122109957139 (by decide) m122109957139 (by decide))
  have e122109957139_257 := (by decide : 257∣122109957139+1).trans s122109957139
  have m257 := member h m122109957139 OMA.FermatPathPrimes.p257 (by decide) e122109957139_257
  have s257 := preserved_shift (keep 257 (by decide) m257 (by decide))
  have e257_43 := (by decide : 43∣257+1).trans s257
  have m43 := member h m257 OMA.FermatPathPrimes.p43 (by decide) e257_43
  have s43 := preserved_shift (keep 43 (by decide) m43 (by decide))
  exact collision h m1766730974551267606529 m43 (by decide) OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11∣1766730974551267606529+1).trans s1766730974551267606529) ((by decide : 11∣43+1).trans s43)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^28)=2^28) (only : Only n z) :
    z∈({1766730974551267606529} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,1766730974551267606529} : Finset ℕ)) ∩ (insert 11 ({43,257,122109957139,1766730974551267606529} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,1766730974551267606529} : Finset ℕ)) ∩ (insert 11 ({43,257,122109957139,1766730974551267606529} : Finset ℕ))=({1766730974551267606529} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^28)=2^28) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p11 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level28
#print axioms OMA.FermatPaths.Level28.restriction
#print axioms OMA.FermatPaths.Level28.even_repeat
