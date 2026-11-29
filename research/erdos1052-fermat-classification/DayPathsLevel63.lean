import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level63

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^63)=2^63) (keep : Preserves n {9097024474706080249,1328165573307087716353}) :
    5^2∣n := by
  have e2_1328165573307087716353 := seed (r:=1328165573307087716353) level (by decide +kernel)
  have m1328165573307087716353 := member h (two_member h) OMA.WidePathPrimes.p1328165573307087716353 (by decide) e2_1328165573307087716353
  have s1328165573307087716353 := preserved_shift (keep 1328165573307087716353 (by decide) m1328165573307087716353 (by decide))
  have e1328165573307087716353_9097024474706080249 := (by decide : 9097024474706080249∣1328165573307087716353+1).trans s1328165573307087716353
  have m9097024474706080249 := member h m1328165573307087716353 OMA.WidePathPrimes.p9097024474706080249 (by decide) e1328165573307087716353_9097024474706080249
  have s9097024474706080249 := preserved_shift (keep 9097024474706080249 (by decide) m9097024474706080249 (by decide))
  exact square h m9097024474706080249 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣9097024474706080249+1).trans s9097024474706080249)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^63)=2^63) (keep : Preserves n {37,73,911,9097024474706080249,1328165573307087716353}) :
    19^2∣n := by
  have e2_1328165573307087716353 := seed (r:=1328165573307087716353) level (by decide +kernel)
  have m1328165573307087716353 := member h (two_member h) OMA.WidePathPrimes.p1328165573307087716353 (by decide) e2_1328165573307087716353
  have s1328165573307087716353 := preserved_shift (keep 1328165573307087716353 (by decide) m1328165573307087716353 (by decide))
  have e1328165573307087716353_73 := (by decide : 73∣1328165573307087716353+1).trans s1328165573307087716353
  have m73 := member h m1328165573307087716353 OMA.FermatPathPrimes.p73 (by decide) e1328165573307087716353_73
  have s73 := preserved_shift (keep 73 (by decide) m73 (by decide))
  have e73_37 := (by decide : 37∣73+1).trans s73
  have m37 := member h m73 OMA.FermatPathPrimes.p37 (by decide) e73_37
  have s37 := preserved_shift (keep 37 (by decide) m37 (by decide))
  have e1328165573307087716353_9097024474706080249 := (by decide : 9097024474706080249∣1328165573307087716353+1).trans s1328165573307087716353
  have m9097024474706080249 := member h m1328165573307087716353 OMA.WidePathPrimes.p9097024474706080249 (by decide) e1328165573307087716353_9097024474706080249
  have s9097024474706080249 := preserved_shift (keep 9097024474706080249 (by decide) m9097024474706080249 (by decide))
  have e9097024474706080249_911 := (by decide : 911∣9097024474706080249+1).trans s9097024474706080249
  have m911 := member h m9097024474706080249 OMA.SparsePowerPrimes.p911 (by decide) e9097024474706080249_911
  have s911 := preserved_shift (keep 911 (by decide) m911 (by decide))
  exact collision h m37 m911 (by decide) OMA.FermatPathPrimes.p19 (by decide) ((by decide : 19∣37+1).trans s37) ((by decide : 19∣911+1).trans s911)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^63)=2^63) (only : Only n z) :
    z∈({9097024474706080249,1328165573307087716353} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p19 (by decide) (path1 h level)
  have all : z∈(insert 5 ({9097024474706080249,1328165573307087716353} : Finset ℕ)) ∩ (insert 19 ({37,73,911,9097024474706080249,1328165573307087716353} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 5 ({9097024474706080249,1328165573307087716353} : Finset ℕ)) ∩ (insert 19 ({37,73,911,9097024474706080249,1328165573307087716353} : Finset ℕ))=({9097024474706080249,1328165573307087716353} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^63)=2^63) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) OMA.FermatPathPrimes.p19 (by decide)
    (by decide) (path0 h level) (path1 h level)


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^63)=2^63)
    (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · have bad := sparse_order h only OMA.WidePathPrimes.p9097024474706080249 (by decide) (by decide : 4≤63) level
    exact False.elim ((by decide : ¬(9097024474706080249%3=2)) bad.1)
  · have bad := sparse_order h only OMA.WidePathPrimes.p1328165573307087716353 (by decide) (by decide : 4≤63) level
    exact False.elim ((by decide : ¬(1328165573307087716353%3=2)) bad.1)
theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^63)=2^63) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (refined h level only)

end OMA.FermatPaths.Level63
#print axioms OMA.FermatPaths.Level63.restriction
#print axioms OMA.FermatPaths.Level63.even_repeat
#print axioms OMA.FermatPaths.Level63.refined
#print axioms OMA.FermatPaths.Level63.two_repeats
