import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level37

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^37)=2^37) (keep : Preserves n {43069799,701179711390136401921}) :
    5^2∣n := by
  have e2_701179711390136401921 := seed (r:=701179711390136401921) level (by decide +kernel)
  have m701179711390136401921 := member h (two_member h) OMA.FermatPathPrimes.p701179711390136401921 (by decide) e2_701179711390136401921
  have s701179711390136401921 := preserved_shift (keep 701179711390136401921 (by decide) m701179711390136401921 (by decide))
  have e701179711390136401921_43069799 := (by decide : 43069799∣701179711390136401921+1).trans s701179711390136401921
  have m43069799 := member h m701179711390136401921 OMA.FermatPathPrimes.p43069799 (by decide) e701179711390136401921_43069799
  have s43069799 := preserved_shift (keep 43069799 (by decide) m43069799 (by decide))
  exact square h m43069799 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣43069799+1).trans s43069799)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^37)=2^37) (keep : Preserves n {84706487,701179711390136401921}) :
    3^2∣n := by
  have e2_701179711390136401921 := seed (r:=701179711390136401921) level (by decide +kernel)
  have m701179711390136401921 := member h (two_member h) OMA.FermatPathPrimes.p701179711390136401921 (by decide) e2_701179711390136401921
  have s701179711390136401921 := preserved_shift (keep 701179711390136401921 (by decide) m701179711390136401921 (by decide))
  have e701179711390136401921_84706487 := (by decide : 84706487∣701179711390136401921+1).trans s701179711390136401921
  have m84706487 := member h m701179711390136401921 OMA.FermatPathPrimes.p84706487 (by decide) e701179711390136401921_84706487
  have s84706487 := preserved_shift (keep 84706487 (by decide) m84706487 (by decide))
  exact square h m84706487 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣84706487+1).trans s84706487)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^37)=2^37) (only : Only n z) :
    z∈({701179711390136401921} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path1 h level)
  have all : z∈(insert 5 ({43069799,701179711390136401921} : Finset ℕ)) ∩ (insert 3 ({84706487,701179711390136401921} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 5 ({43069799,701179711390136401921} : Finset ℕ)) ∩ (insert 3 ({84706487,701179711390136401921} : Finset ℕ))=({701179711390136401921} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^37)=2^37) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) OMA.FermatPathPrimes.p3 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level37
#print axioms OMA.FermatPaths.Level37.restriction
#print axioms OMA.FermatPaths.Level37.even_repeat
