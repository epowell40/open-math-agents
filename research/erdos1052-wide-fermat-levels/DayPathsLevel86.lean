import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level86

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^86)=2^86) (keep : Preserves n {5,1109,6195449970597928748332522715641578258433}) :
    3^2∣n := by
  have e2_6195449970597928748332522715641578258433 := seed (r:=6195449970597928748332522715641578258433) level (by decide +kernel)
  have m6195449970597928748332522715641578258433 := member h (two_member h) OMA.WidePathPrimes.p6195449970597928748332522715641578258433 (by decide) e2_6195449970597928748332522715641578258433
  have s6195449970597928748332522715641578258433 := preserved_shift (keep 6195449970597928748332522715641578258433 (by decide) m6195449970597928748332522715641578258433 (by decide))
  have e6195449970597928748332522715641578258433_1109 := (by decide : 1109∣6195449970597928748332522715641578258433+1).trans s6195449970597928748332522715641578258433
  have m1109 := member h m6195449970597928748332522715641578258433 OMA.SevenMultPrimes.p1109 (by decide) e6195449970597928748332522715641578258433_1109
  have s1109 := preserved_shift (keep 1109 (by decide) m1109 (by decide))
  have e1109_5 := (by decide : 5∣1109+1).trans s1109
  have m5 := member h m1109 OMA.FermatPathPrimes.p5 (by decide) e1109_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m1109 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣1109+1).trans s1109) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^86)=2^86) (keep : Preserves n {19,37,1109,6195449970597928748332522715641578258433}) :
    5^2∣n := by
  have e2_6195449970597928748332522715641578258433 := seed (r:=6195449970597928748332522715641578258433) level (by decide +kernel)
  have m6195449970597928748332522715641578258433 := member h (two_member h) OMA.WidePathPrimes.p6195449970597928748332522715641578258433 (by decide) e2_6195449970597928748332522715641578258433
  have s6195449970597928748332522715641578258433 := preserved_shift (keep 6195449970597928748332522715641578258433 (by decide) m6195449970597928748332522715641578258433 (by decide))
  have e6195449970597928748332522715641578258433_1109 := (by decide : 1109∣6195449970597928748332522715641578258433+1).trans s6195449970597928748332522715641578258433
  have m1109 := member h m6195449970597928748332522715641578258433 OMA.SevenMultPrimes.p1109 (by decide) e6195449970597928748332522715641578258433_1109
  have s1109 := preserved_shift (keep 1109 (by decide) m1109 (by decide))
  have e1109_37 := (by decide : 37∣1109+1).trans s1109
  have m37 := member h m1109 OMA.FermatPathPrimes.p37 (by decide) e1109_37
  have s37 := preserved_shift (keep 37 (by decide) m37 (by decide))
  have e37_19 := (by decide : 19∣37+1).trans s37
  have m19 := member h m37 OMA.FermatPathPrimes.p19 (by decide) e37_19
  have s19 := preserved_shift (keep 19 (by decide) m19 (by decide))
  exact collision h m1109 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣1109+1).trans s1109) ((by decide : 5∣19+1).trans s19)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^86)=2^86) (only : Only n z) :
    z∈({5,1109,6195449970597928748332522715641578258433} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({5,1109,6195449970597928748332522715641578258433} : Finset ℕ)) ∩ (insert 5 ({19,37,1109,6195449970597928748332522715641578258433} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({5,1109,6195449970597928748332522715641578258433} : Finset ℕ)) ∩ (insert 5 ({19,37,1109,6195449970597928748332522715641578258433} : Finset ℕ))=({5,1109,6195449970597928748332522715641578258433} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^86)=2^86) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^86)=2^86)
    (only : Only n z) : z∈({5,1109} : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · decide
  · decide
  · have bad := sparse_order h only OMA.WidePathPrimes.p6195449970597928748332522715641578258433 (by decide) (by decide : 4≤86) level
    exact False.elim ((by decide : ¬(6195449970597928748332522715641578258433%3=2)) bad.1)

end OMA.FermatPaths.Level86
#print axioms OMA.FermatPaths.Level86.restriction
#print axioms OMA.FermatPaths.Level86.even_repeat
#print axioms OMA.FermatPaths.Level86.refined
