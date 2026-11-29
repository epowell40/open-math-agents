import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level26

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^26)=2^26) (keep : Preserves n {12810187352747,76861124116481}) :
    3^2∣n := by
  have e2_76861124116481 := seed (r:=76861124116481) level (by decide +kernel)
  have m76861124116481 := member h (two_member h) OMA.FermatPathPrimes.p76861124116481 (by decide) e2_76861124116481
  have s76861124116481 := preserved_shift (keep 76861124116481 (by decide) m76861124116481 (by decide))
  have e76861124116481_12810187352747 := (by decide : 12810187352747∣76861124116481+1).trans s76861124116481
  have m12810187352747 := member h m76861124116481 OMA.FermatPathPrimes.p12810187352747 (by decide) e76861124116481_12810187352747
  have s12810187352747 := preserved_shift (keep 12810187352747 (by decide) m12810187352747 (by decide))
  exact collision h m76861124116481 m12810187352747 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣76861124116481+1).trans s76861124116481) ((by decide : 3∣12810187352747+1).trans s12810187352747)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^26)=2^26) (keep : Preserves n {19,37,14425886659,28851773317,12810187352747,76861124116481}) :
    5^2∣n := by
  have e2_76861124116481 := seed (r:=76861124116481) level (by decide +kernel)
  have m76861124116481 := member h (two_member h) OMA.FermatPathPrimes.p76861124116481 (by decide) e2_76861124116481
  have s76861124116481 := preserved_shift (keep 76861124116481 (by decide) m76861124116481 (by decide))
  have e76861124116481_12810187352747 := (by decide : 12810187352747∣76861124116481+1).trans s76861124116481
  have m12810187352747 := member h m76861124116481 OMA.FermatPathPrimes.p12810187352747 (by decide) e76861124116481_12810187352747
  have s12810187352747 := preserved_shift (keep 12810187352747 (by decide) m12810187352747 (by decide))
  have e12810187352747_37 := (by decide : 37∣12810187352747+1).trans s12810187352747
  have m37 := member h m12810187352747 OMA.FermatPathPrimes.p37 (by decide) e12810187352747_37
  have s37 := preserved_shift (keep 37 (by decide) m37 (by decide))
  have e37_19 := (by decide : 19∣37+1).trans s37
  have m19 := member h m37 OMA.FermatPathPrimes.p19 (by decide) e37_19
  have s19 := preserved_shift (keep 19 (by decide) m19 (by decide))
  have e12810187352747_28851773317 := (by decide : 28851773317∣12810187352747+1).trans s12810187352747
  have m28851773317 := member h m12810187352747 OMA.FermatPathPrimes.p28851773317 (by decide) e12810187352747_28851773317
  have s28851773317 := preserved_shift (keep 28851773317 (by decide) m28851773317 (by decide))
  have e28851773317_14425886659 := (by decide : 14425886659∣28851773317+1).trans s28851773317
  have m14425886659 := member h m28851773317 OMA.FermatPathPrimes.p14425886659 (by decide) e28851773317_14425886659
  have s14425886659 := preserved_shift (keep 14425886659 (by decide) m14425886659 (by decide))
  exact collision h m19 m14425886659 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣19+1).trans s19) ((by decide : 5∣14425886659+1).trans s14425886659)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^26)=2^26) (only : Only n z) :
    z∈({12810187352747,76861124116481} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({12810187352747,76861124116481} : Finset ℕ)) ∩ (insert 5 ({19,37,14425886659,28851773317,12810187352747,76861124116481} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({12810187352747,76861124116481} : Finset ℕ)) ∩ (insert 5 ({19,37,14425886659,28851773317,12810187352747,76861124116481} : Finset ℕ))=({12810187352747,76861124116481} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^26)=2^26) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level26
#print axioms OMA.FermatPaths.Level26.restriction
#print axioms OMA.FermatPaths.Level26.even_repeat
