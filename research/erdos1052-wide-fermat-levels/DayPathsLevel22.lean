import DayFermatPaths
import DayFermatPathPrimes

namespace OMA.FermatPaths.Level22

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^22)=2^22) (keep : Preserves n {64658705994591851009055774868504577}) :
    3^2∣n := by
  have e2_64658705994591851009055774868504577 := seed (r:=64658705994591851009055774868504577) level (by decide +kernel)
  have m64658705994591851009055774868504577 := member h (two_member h) OMA.FermatPathPrimes.p64658705994591851009055774868504577 (by decide) e2_64658705994591851009055774868504577
  have s64658705994591851009055774868504577 := preserved_shift (keep 64658705994591851009055774868504577 (by decide) m64658705994591851009055774868504577 (by decide))
  exact square h m64658705994591851009055774868504577 OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3^2∣64658705994591851009055774868504577+1).trans s64658705994591851009055774868504577)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^22)=2^22) (keep : Preserves n {97,193,979856655854674839483443,64658705994591851009055774868504577}) :
    7^2∣n := by
  have e2_64658705994591851009055774868504577 := seed (r:=64658705994591851009055774868504577) level (by decide +kernel)
  have m64658705994591851009055774868504577 := member h (two_member h) OMA.FermatPathPrimes.p64658705994591851009055774868504577 (by decide) e2_64658705994591851009055774868504577
  have s64658705994591851009055774868504577 := preserved_shift (keep 64658705994591851009055774868504577 (by decide) m64658705994591851009055774868504577 (by decide))
  have e64658705994591851009055774868504577_979856655854674839483443 := (by decide : 979856655854674839483443∣64658705994591851009055774868504577+1).trans s64658705994591851009055774868504577
  have m979856655854674839483443 := member h m64658705994591851009055774868504577 OMA.FermatPathPrimes.p979856655854674839483443 (by decide) e64658705994591851009055774868504577_979856655854674839483443
  have s979856655854674839483443 := preserved_shift (keep 979856655854674839483443 (by decide) m979856655854674839483443 (by decide))
  have e979856655854674839483443_193 := (by decide : 193∣979856655854674839483443+1).trans s979856655854674839483443
  have m193 := member h m979856655854674839483443 OMA.FermatPathPrimes.p193 (by decide) e979856655854674839483443_193
  have s193 := preserved_shift (keep 193 (by decide) m193 (by decide))
  have e193_97 := (by decide : 97∣193+1).trans s193
  have m97 := member h m193 OMA.FermatPathPrimes.p97 (by decide) e193_97
  have s97 := preserved_shift (keep 97 (by decide) m97 (by decide))
  exact square h m97 OMA.FermatPathPrimes.p7 (by decide) ((by decide : 7^2∣97+1).trans s97)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^22)=2^22) (only : Only n z) :
    z∈({64658705994591851009055774868504577} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p7 (by decide) (path1 h level)
  have all : z∈(insert 3 ({64658705994591851009055774868504577} : Finset ℕ)) ∩ (insert 7 ({97,193,979856655854674839483443,64658705994591851009055774868504577} : Finset ℕ)) := Finset.mem_inter.mpr ⟨g0,g1⟩
  exact (show (insert 3 ({64658705994591851009055774868504577} : Finset ℕ)) ∩ (insert 7 ({97,193,979856655854674839483443,64658705994591851009055774868504577} : Finset ℕ))=({64658705994591851009055774868504577} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^22)=2^22) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p7 (by decide)
    (by decide) (path0 h level) (path1 h level)

end OMA.FermatPaths.Level22
#print axioms OMA.FermatPaths.Level22.restriction
#print axioms OMA.FermatPaths.Level22.even_repeat
