import DayFermatPaths
import DayHigherPrimeBatch02
import DayUnknownFermatPrime

namespace OMA.FermatPaths.Higher.Level150
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^150)=2^150) (keep : Preserves n {68749,287733134849521512021350451441018219494761719398401}) :
    5^2∣n := by
  have e2_287733134849521512021350451441018219494761719398401 := seed (r:=287733134849521512021350451441018219494761719398401) level (by decide +kernel)
  have m287733134849521512021350451441018219494761719398401 := member h (two_member h) OMA.HigherPrimes.p287733134849521512021350451441018219494761719398401 (by decide) e2_287733134849521512021350451441018219494761719398401
  have s287733134849521512021350451441018219494761719398401 := preserved_shift (keep 287733134849521512021350451441018219494761719398401 (by decide) m287733134849521512021350451441018219494761719398401 (by decide))
  have e287733134849521512021350451441018219494761719398401_68749 := (by decide : 68749∣287733134849521512021350451441018219494761719398401+1).trans s287733134849521512021350451441018219494761719398401
  have m68749 := member h m287733134849521512021350451441018219494761719398401 OMA.HigherPrimes.p68749 (by decide) e287733134849521512021350451441018219494761719398401_68749
  have s68749 := preserved_shift (keep 68749 (by decide) m68749 (by decide))
  exact square h m68749 OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5^2∣68749+1).trans s68749)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^150)=2^150) (only : Only n z) :
    z∈({5,68749,287733134849521512021350451441018219494761719398401} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path0 h level)
  have all : z∈(insert 5 ({68749,287733134849521512021350451441018219494761719398401} : Finset ℕ)) := g0
  exact (show (insert 5 ({68749,287733134849521512021350451441018219494761719398401} : Finset ℕ))=({5,68749,287733134849521512021350451441018219494761719398401} : Finset ℕ) by decide) ▸ all

private theorem no5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^150)=2^150) (only : Only n 5) : False := by
  have m287733134849521512021350451441018219494761719398401 := member h (two_member h) OMA.HigherPrimes.p287733134849521512021350451441018219494761719398401 (by decide) (seed (r:=287733134849521512021350451441018219494761719398401) level (by decide +kernel))
  have m68749 := member h m287733134849521512021350451441018219494761719398401 OMA.HigherPrimes.p68749 (by decide) (show 68749∣component n 287733134849521512021350451441018219494761719398401 by rw [simple_at h only m287733134849521512021350451441018219494761719398401 (by decide) (by decide)]; decide)
  have m11 := member h m68749 OMA.FermatPathPrimes.p11 (by decide) (show 11∣component n 68749 by rw [simple_at h only m68749 (by decide) (by decide)]; decide)
  exact UnknownPrime.excludes_small h only (by decide : 2≤150) level (by decide) (by decide) m11 (by decide) (by decide) (by decide) (UnknownPrime.misses (by decide +kernel))

theorem two_repeats {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^150)=2^150) :
    ∃p q : ℕ,p.Prime ∧ q.Prime ∧ 2<p ∧ 2<q ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  apply two_of_no_single
  intro z only
  have C := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at C
  rcases C with rfl|rfl|rfl
  · exact no5 h level only
  · exact (by decide : 68749%3≠2) ((singleton_fermat_factor h only OMA.HigherPrimes.p68749 (by decide) (by decide : 4≤150) level).2)
  · exact (by decide : 287733134849521512021350451441018219494761719398401%3≠2) ((singleton_fermat_factor h only OMA.HigherPrimes.p287733134849521512021350451441018219494761719398401 (by decide) (by decide : 4≤150) level).2)

end OMA.FermatPaths.Higher.Level150
#print axioms OMA.FermatPaths.Higher.Level150.restriction
#print axioms OMA.FermatPaths.Higher.Level150.two_repeats
