import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level122

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^122)=2^122) (keep : Preserves n {197,111331351706159727817280425663664652445286401}) :
    3^2∣n := by
  have e2_111331351706159727817280425663664652445286401 := seed (r:=111331351706159727817280425663664652445286401) level (by decide +kernel)
  have m111331351706159727817280425663664652445286401 := member h (two_member h) OMA.WidePathPrimes.p111331351706159727817280425663664652445286401 (by decide) e2_111331351706159727817280425663664652445286401
  have s111331351706159727817280425663664652445286401 := preserved_shift (keep 111331351706159727817280425663664652445286401 (by decide) m111331351706159727817280425663664652445286401 (by decide))
  have e111331351706159727817280425663664652445286401_197 := (by decide : 197∣111331351706159727817280425663664652445286401+1).trans s111331351706159727817280425663664652445286401
  have m197 := member h m111331351706159727817280425663664652445286401 OMA.FermatPathPrimes.p197 (by decide) e111331351706159727817280425663664652445286401_197
  have s197 := preserved_shift (keep 197 (by decide) m197 (by decide))
  exact square h m197 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣197+1).trans s197)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^122)=2^122) (only : Only n z) :
    z∈({3,197,111331351706159727817280425663664652445286401} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have all : z∈(insert 3 ({197,111331351706159727817280425663664652445286401} : Finset ℕ)) := g0
  exact (show (insert 3 ({197,111331351706159727817280425663664652445286401} : Finset ℕ))=({3,197,111331351706159727817280425663664652445286401} : Finset ℕ) by decide) ▸ all


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^122)=2^122)
    (only : Only n z) : z∈({3,197} : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · decide
  · decide
  · have bad := sparse_order h only OMA.WidePathPrimes.p111331351706159727817280425663664652445286401 (by decide) (by decide : 4≤122) level
    exact False.elim ((by decide : ¬(111331351706159727817280425663664652445286401%3=2)) bad.1)

end OMA.FermatPaths.Level122
#print axioms OMA.FermatPaths.Level122.restriction
#print axioms OMA.FermatPaths.Level122.refined
