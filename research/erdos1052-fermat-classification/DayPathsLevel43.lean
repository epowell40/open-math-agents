import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level43

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^43)=2^43) (keep : Preserves n {5,23339,7482850493766970889994241}) :
    3^2∣n := by
  have e2_7482850493766970889994241 := seed (r:=7482850493766970889994241) level (by decide +kernel)
  have m7482850493766970889994241 := member h (two_member h) OMA.FermatPathPrimes.p7482850493766970889994241 (by decide) e2_7482850493766970889994241
  have s7482850493766970889994241 := preserved_shift (keep 7482850493766970889994241 (by decide) m7482850493766970889994241 (by decide))
  have e7482850493766970889994241_23339 := (by decide : 23339∣7482850493766970889994241+1).trans s7482850493766970889994241
  have m23339 := member h m7482850493766970889994241 OMA.FermatPathPrimes.p23339 (by decide) e7482850493766970889994241_23339
  have s23339 := preserved_shift (keep 23339 (by decide) m23339 (by decide))
  have e23339_5 := (by decide : 5∣23339+1).trans s23339
  have m5 := member h m23339 OMA.FermatPathPrimes.p5 (by decide) e23339_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m23339 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣23339+1).trans s23339) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^43)=2^43) (keep : Preserves n {43,439,165611917259143,7482850493766970889994241}) :
    11^2∣n := by
  have e2_7482850493766970889994241 := seed (r:=7482850493766970889994241) level (by decide +kernel)
  have m7482850493766970889994241 := member h (two_member h) OMA.FermatPathPrimes.p7482850493766970889994241 (by decide) e2_7482850493766970889994241
  have s7482850493766970889994241 := preserved_shift (keep 7482850493766970889994241 (by decide) m7482850493766970889994241 (by decide))
  have e7482850493766970889994241_43 := (by decide : 43∣7482850493766970889994241+1).trans s7482850493766970889994241
  have m43 := member h m7482850493766970889994241 OMA.FermatPathPrimes.p43 (by decide) e7482850493766970889994241_43
  have s43 := preserved_shift (keep 43 (by decide) m43 (by decide))
  have e7482850493766970889994241_165611917259143 := (by decide : 165611917259143∣7482850493766970889994241+1).trans s7482850493766970889994241
  have m165611917259143 := member h m7482850493766970889994241 OMA.FermatPathPrimes.p165611917259143 (by decide) e7482850493766970889994241_165611917259143
  have s165611917259143 := preserved_shift (keep 165611917259143 (by decide) m165611917259143 (by decide))
  have e165611917259143_439 := (by decide : 439∣165611917259143+1).trans s165611917259143
  have m439 := member h m165611917259143 OMA.FermatPathPrimes.p439 (by decide) e165611917259143_439
  have s439 := preserved_shift (keep 439 (by decide) m439 (by decide))
  exact collision h m43 m439 (by decide) OMA.FermatPathPrimes.p11 (by decide) ((by decide : 11∣43+1).trans s43) ((by decide : 11∣439+1).trans s439)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^43)=2^43) (only : Only n z) :
    z∈({7482850493766970889994241} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p11 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,23339,7482850493766970889994241} : Finset ℕ)) ∩ (insert 11 ({43,439,165611917259143,7482850493766970889994241} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,23339,7482850493766970889994241} : Finset ℕ)) ∩ (insert 11 ({43,439,165611917259143,7482850493766970889994241} : Finset ℕ))=({7482850493766970889994241} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^43)=2^43) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p11 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level43
#print axioms OMA.FermatPaths.Level43.restriction
#print axioms OMA.FermatPaths.Level43.even_repeat
