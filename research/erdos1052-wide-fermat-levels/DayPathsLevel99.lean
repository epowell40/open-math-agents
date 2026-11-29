import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level99

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^99)=2^99) (keep : Preserves n {17,329244355096077565991935730125897729}) :
    3^2∣n := by
  have e2_329244355096077565991935730125897729 := seed (r:=329244355096077565991935730125897729) level (by decide +kernel)
  have m329244355096077565991935730125897729 := member h (two_member h) OMA.WidePathPrimes.p329244355096077565991935730125897729 (by decide) e2_329244355096077565991935730125897729
  have s329244355096077565991935730125897729 := preserved_shift (keep 329244355096077565991935730125897729 (by decide) m329244355096077565991935730125897729 (by decide))
  have e329244355096077565991935730125897729_17 := (by decide : 17∣329244355096077565991935730125897729+1).trans s329244355096077565991935730125897729
  have m17 := member h m329244355096077565991935730125897729 OMA.FermatPathPrimes.p17 (by decide) e329244355096077565991935730125897729_17
  have s17 := preserved_shift (keep 17 (by decide) m17 (by decide))
  exact square h m17 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣17+1).trans s17)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^99)=2^99) (keep : Preserves n {19,227,329244355096077565991935730125897729}) :
    5^2∣n := by
  have e2_329244355096077565991935730125897729 := seed (r:=329244355096077565991935730125897729) level (by decide +kernel)
  have m329244355096077565991935730125897729 := member h (two_member h) OMA.WidePathPrimes.p329244355096077565991935730125897729 (by decide) e2_329244355096077565991935730125897729
  have s329244355096077565991935730125897729 := preserved_shift (keep 329244355096077565991935730125897729 (by decide) m329244355096077565991935730125897729 (by decide))
  have e329244355096077565991935730125897729_227 := (by decide : 227∣329244355096077565991935730125897729+1).trans s329244355096077565991935730125897729
  have m227 := member h m329244355096077565991935730125897729 OMA.SparsePowerPrimes.p227 (by decide) e329244355096077565991935730125897729_227
  have s227 := preserved_shift (keep 227 (by decide) m227 (by decide))
  have e227_19 := (by decide : 19∣227+1).trans s227
  have m19 := member h m227 OMA.FermatPathPrimes.p19 (by decide) e227_19
  have s19 := preserved_shift (keep 19 (by decide) m19 (by decide))
  exact collision h m329244355096077565991935730125897729 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣329244355096077565991935730125897729+1).trans s329244355096077565991935730125897729) ((by decide : 5∣19+1).trans s19)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^99)=2^99) (only : Only n z) :
    z∈({329244355096077565991935730125897729} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 3 ({17,329244355096077565991935730125897729} : Finset ℕ)) ∩ (insert 5 ({19,227,329244355096077565991935730125897729} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({17,329244355096077565991935730125897729} : Finset ℕ)) ∩ (insert 5 ({19,227,329244355096077565991935730125897729} : Finset ℕ))=({329244355096077565991935730125897729} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^99)=2^99) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^99)=2^99)
    (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  have bad := sparse_order h only OMA.WidePathPrimes.p329244355096077565991935730125897729 (by decide) (by decide : 4≤99) level
  exact False.elim ((by decide : ¬(329244355096077565991935730125897729%3=2)) bad.1)
theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^99)=2^99) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (refined h level only)

end OMA.FermatPaths.Level99
#print axioms OMA.FermatPaths.Level99.restriction
#print axioms OMA.FermatPaths.Level99.even_repeat
#print axioms OMA.FermatPaths.Level99.refined
#print axioms OMA.FermatPaths.Level99.two_repeats
