import DayFermatPaths
import DayWidePathPrimes
import DaySparseOrder

namespace OMA.FermatPaths.Level147

private theorem path0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^147)=2^147) (keep : Preserves n {5,3469,2230074519853062314153571827264836150598041600001}) :
    3^2∣n := by
  have e2_2230074519853062314153571827264836150598041600001 := seed (r:=2230074519853062314153571827264836150598041600001) level (by decide +kernel)
  have m2230074519853062314153571827264836150598041600001 := member h (two_member h) OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 (by decide) e2_2230074519853062314153571827264836150598041600001
  have s2230074519853062314153571827264836150598041600001 := preserved_shift (keep 2230074519853062314153571827264836150598041600001 (by decide) m2230074519853062314153571827264836150598041600001 (by decide))
  have e2230074519853062314153571827264836150598041600001_3469 := (by decide : 3469∣2230074519853062314153571827264836150598041600001+1).trans s2230074519853062314153571827264836150598041600001
  have m3469 := member h m2230074519853062314153571827264836150598041600001 OMA.WidePathPrimes.p3469 (by decide) e2230074519853062314153571827264836150598041600001_3469
  have s3469 := preserved_shift (keep 3469 (by decide) m3469 (by decide))
  have e3469_5 := (by decide : 5∣3469+1).trans s3469
  have m5 := member h m3469 OMA.FermatPathPrimes.p5 (by decide) e3469_5
  have s5 := preserved_shift (keep 5 (by decide) m5 (by decide))
  exact collision h m2230074519853062314153571827264836150598041600001 m5 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣2230074519853062314153571827264836150598041600001+1).trans s2230074519853062314153571827264836150598041600001) ((by decide : 3∣5+1).trans s5)

private theorem path1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^147)=2^147) (keep : Preserves n {29,347,3469,2230074519853062314153571827264836150598041600001}) :
    5^2∣n := by
  have e2_2230074519853062314153571827264836150598041600001 := seed (r:=2230074519853062314153571827264836150598041600001) level (by decide +kernel)
  have m2230074519853062314153571827264836150598041600001 := member h (two_member h) OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 (by decide) e2_2230074519853062314153571827264836150598041600001
  have s2230074519853062314153571827264836150598041600001 := preserved_shift (keep 2230074519853062314153571827264836150598041600001 (by decide) m2230074519853062314153571827264836150598041600001 (by decide))
  have e2230074519853062314153571827264836150598041600001_3469 := (by decide : 3469∣2230074519853062314153571827264836150598041600001+1).trans s2230074519853062314153571827264836150598041600001
  have m3469 := member h m2230074519853062314153571827264836150598041600001 OMA.WidePathPrimes.p3469 (by decide) e2230074519853062314153571827264836150598041600001_3469
  have s3469 := preserved_shift (keep 3469 (by decide) m3469 (by decide))
  have e3469_347 := (by decide : 347∣3469+1).trans s3469
  have m347 := member h m3469 OMA.SparsePowerPrimes.p347 (by decide) e3469_347
  have s347 := preserved_shift (keep 347 (by decide) m347 (by decide))
  have e347_29 := (by decide : 29∣347+1).trans s347
  have m29 := member h m347 OMA.FermatPathPrimes.p29 (by decide) e347_29
  have s29 := preserved_shift (keep 29 (by decide) m29 (by decide))
  exact collision h m3469 m29 (by decide) OMA.FermatPathPrimes.p5 (by decide) ((by decide : 5∣3469+1).trans s3469) ((by decide : 5∣29+1).trans s29)

private theorem path2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^147)=2^147) (keep : Preserves n {347,3469,2230074519853062314153571827264836150598041600001}) :
    3^2∣n := by
  have e2_2230074519853062314153571827264836150598041600001 := seed (r:=2230074519853062314153571827264836150598041600001) level (by decide +kernel)
  have m2230074519853062314153571827264836150598041600001 := member h (two_member h) OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 (by decide) e2_2230074519853062314153571827264836150598041600001
  have s2230074519853062314153571827264836150598041600001 := preserved_shift (keep 2230074519853062314153571827264836150598041600001 (by decide) m2230074519853062314153571827264836150598041600001 (by decide))
  have e2230074519853062314153571827264836150598041600001_3469 := (by decide : 3469∣2230074519853062314153571827264836150598041600001+1).trans s2230074519853062314153571827264836150598041600001
  have m3469 := member h m2230074519853062314153571827264836150598041600001 OMA.WidePathPrimes.p3469 (by decide) e2230074519853062314153571827264836150598041600001_3469
  have s3469 := preserved_shift (keep 3469 (by decide) m3469 (by decide))
  have e3469_347 := (by decide : 347∣3469+1).trans s3469
  have m347 := member h m3469 OMA.SparsePowerPrimes.p347 (by decide) e3469_347
  have s347 := preserved_shift (keep 347 (by decide) m347 (by decide))
  exact collision h m2230074519853062314153571827264836150598041600001 m347 (by decide) OMA.FermatPathPrimes.p3 (by decide) ((by decide : 3∣2230074519853062314153571827264836150598041600001+1).trans s2230074519853062314153571827264836150598041600001) ((by decide : 3∣347+1).trans s347)

theorem restriction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^147)=2^147) (only : Only n z) :
    z∈({3469,2230074519853062314153571827264836150598041600001} : Finset ℕ) := by
  have g0 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path0 h level)
  have g1 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p5 (by decide) (path1 h level)
  have g2 := guard_of_path h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) (path2 h level)
  have all : z∈(insert 3 ({5,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ)) ∩ (insert 5 ({29,347,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ)) ∩ (insert 3 ({347,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ)) := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨g0,g1⟩,g2⟩
  exact (show (insert 3 ({5,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ)) ∩ (insert 5 ({29,347,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ)) ∩ (insert 3 ({347,3469,2230074519853062314153571827264836150598041600001} : Finset ℕ))=({3469,2230074519853062314153571827264836150598041600001} : Finset ℕ) by decide) ▸ all

theorem even_repeat {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : padicValNat 2 n%(2*2^147)=2^147) (only : Only n z) :
    Even (n.factorization z) :=
  even_of_pair h.2.ne' only OMA.FermatPathPrimes.p3 (by decide) OMA.FermatPathPrimes.p5 (by decide)
    (by decide) (path0 h level) (path1 h level)


theorem refined {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (level : padicValNat 2 n%(2*2^147)=2^147)
    (only : Only n z) : z∈({2230074519853062314153571827264836150598041600001} : Finset ℕ) := by
  have hz := restriction h level only
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · have bad := sparse_order h only OMA.WidePathPrimes.p3469 (by decide) (by decide : 4≤147) level
    exact False.elim ((by decide : ¬(3469%3=2)) bad.1)
  · decide

end OMA.FermatPaths.Level147
#print axioms OMA.FermatPaths.Level147.restriction
#print axioms OMA.FermatPaths.Level147.even_repeat
#print axioms OMA.FermatPaths.Level147.refined
