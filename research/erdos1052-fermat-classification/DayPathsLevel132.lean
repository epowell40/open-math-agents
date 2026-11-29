import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level132

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^132)=2^132) (keep : Preserves n {727,46842071212744845599962218807393559947324348854918184961}) :
    7^2∣n := by
  have e2_46842071212744845599962218807393559947324348854918184961 := seed (r:=46842071212744845599962218807393559947324348854918184961) level (by decide +kernel)
  have m46842071212744845599962218807393559947324348854918184961 := member h (two_member h) OMA.WidePathPrimes.p46842071212744845599962218807393559947324348854918184961 (by decide) e2_46842071212744845599962218807393559947324348854918184961
  have s46842071212744845599962218807393559947324348854918184961 := preserved_shift (keep 46842071212744845599962218807393559947324348854918184961 (by decide) m46842071212744845599962218807393559947324348854918184961 (by decide))
  have e46842071212744845599962218807393559947324348854918184961_727 := (by decide : 727∣46842071212744845599962218807393559947324348854918184961+1).trans s46842071212744845599962218807393559947324348854918184961
  have m727 := member h m46842071212744845599962218807393559947324348854918184961 OMA.SparsePowerPrimes.p727 (by decide) e46842071212744845599962218807393559947324348854918184961_727
  have s727 := preserved_shift (keep 727 (by decide) m727 (by decide))
  exact collision h m46842071212744845599962218807393559947324348854918184961 m727 (by decide) OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7∣46842071212744845599962218807393559947324348854918184961+1).trans s46842071212744845599962218807393559947324348854918184961) ((by decide : 7∣727+1).trans s727)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^132)=2^132) (keep : Preserves n {19,37,739,46842071212744845599962218807393559947324348854918184961}) :
    5^2∣n := by
  have e2_46842071212744845599962218807393559947324348854918184961 := seed (r:=46842071212744845599962218807393559947324348854918184961) level (by decide +kernel)
  have m46842071212744845599962218807393559947324348854918184961 := member h (two_member h) OMA.WidePathPrimes.p46842071212744845599962218807393559947324348854918184961 (by decide) e2_46842071212744845599962218807393559947324348854918184961
  have s46842071212744845599962218807393559947324348854918184961 := preserved_shift (keep 46842071212744845599962218807393559947324348854918184961 (by decide) m46842071212744845599962218807393559947324348854918184961 (by decide))
  have e46842071212744845599962218807393559947324348854918184961_739 := (by decide : 739∣46842071212744845599962218807393559947324348854918184961+1).trans s46842071212744845599962218807393559947324348854918184961
  have m739 := member h m46842071212744845599962218807393559947324348854918184961 OMA.SparsePowerPrimes.p739 (by decide) e46842071212744845599962218807393559947324348854918184961_739
  have s739 := preserved_shift (keep 739 (by decide) m739 (by decide))
  have e739_37 := (by decide : 37∣739+1).trans s739
  have m37 := member h m739 OMA.FermatPathPrimes.p37 (by decide) e739_37
  have s37 := preserved_shift (keep 37 (by decide) m37 (by decide))
  have e37_19 := (by decide : 19∣37+1).trans s37
  have m19 := member h m37 OMA.FermatPathPrimes.p19 (by decide) e37_19
  have s19 := preserved_shift (keep 19 (by decide) m19 (by decide))
  exact collision h m739 m19 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣739+1).trans s739) ((by decide : 5∣19+1).trans s19)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^132)=2^132) (only : Only n z) :
    z∈({46842071212744845599962218807393559947324348854918184961} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have all : z∈(insert 7 ({727,46842071212744845599962218807393559947324348854918184961} : Finset ℕ)) ∩ (insert 5 ({19,37,739,46842071212744845599962218807393559947324348854918184961} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 7 ({727,46842071212744845599962218807393559947324348854918184961} : Finset ℕ)) ∩ (insert 5 ({19,37,739,46842071212744845599962218807393559947324348854918184961} : Finset ℕ))=({46842071212744845599962218807393559947324348854918184961} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^132)=2^132) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^132)=2^132)
    (only : Only n z) : z∈(∅ : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  subst z
  have bad := sparse_order h only OMA.WidePathPrimes.p46842071212744845599962218807393559947324348854918184961 (by decide) (by decide : 4≤132) level
  exact False.elim ((by decide : ¬(46842071212744845599962218807393559947324348854918184961%3=2)) bad.1)
theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^132)=2^132) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ 2<r ∧ 2<s ∧ r≠s ∧ r^2∣n ∧ s^2∣n := by
  apply two_of_no_single
  intro z only
  exact Finset.notMem_empty z (refined h level only)

end OMA.FermatPaths.Level132
#print axioms OMA.FermatPaths.Level132.restriction
#print axioms OMA.FermatPaths.Level132.even_repeat
#print axioms OMA.FermatPaths.Level132.refined
#print axioms OMA.FermatPaths.Level132.two_repeats
