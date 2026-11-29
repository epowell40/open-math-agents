import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level90

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^90)=2^90) (keep : Preserves n {985016348367230226078056532654006730753}) :
    23^2∣n := by
  have e2_985016348367230226078056532654006730753 := seed (r:=985016348367230226078056532654006730753) level (by decide +kernel)
  have m985016348367230226078056532654006730753 := member h (two_member h) OMA.WidePathPrimes.p985016348367230226078056532654006730753 (by decide) e2_985016348367230226078056532654006730753
  have s985016348367230226078056532654006730753 := preserved_shift (keep 985016348367230226078056532654006730753 (by decide) m985016348367230226078056532654006730753 (by decide))
  exact square h m985016348367230226078056532654006730753 OMA.FermatPathPrimes.p23 (by decide) ((by decide : 23^2∣985016348367230226078056532654006730753+1).trans s985016348367230226078056532654006730753)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^90)=2^90) (only : Only n z) :
    z∈({23,985016348367230226078056532654006730753} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p23 (by decide) (path0 h level)
  have all : z∈(insert 23 ({985016348367230226078056532654006730753} : Finset ℕ)) := g0
  exact (show (insert 23 ({985016348367230226078056532654006730753} : Finset ℕ))=({23,985016348367230226078056532654006730753} : Finset ℕ) by decide) ▸ all


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^90)=2^90)
    (only : Only n z) : z∈({23} : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · decide
  · have bad := sparse_order h only OMA.WidePathPrimes.p985016348367230226078056532654006730753 (by decide) (by decide : 4≤90) level
    exact False.elim ((by decide : ¬(985016348367230226078056532654006730753%3=2)) bad.1)

end OMA.FermatPaths.Level90
#print axioms OMA.FermatPaths.Level90.restriction
#print axioms OMA.FermatPaths.Level90.refined
