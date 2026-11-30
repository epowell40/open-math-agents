import NightDemandChunks

namespace OMA.BinaryDemand

/-- Each interval supplies its own arithmetic witnesses and only the children it needs. -/
structure Segment (scale : ℕ) (s : State) (low stop : ℕ) where
  fac : ℕ → ℕ
  keys : Keys
  pass : OnInterval (rowPass s fac keys) low stop
  children : keys.Filled (fun q => Covered scale (successor s q))

def Segment.join {scale : ℕ} {s : State} {low mid stop : ℕ}
    (l : Segment scale s low mid) (r : Segment scale s mid stop) : Segment scale s low stop where
  fac := fun q => if q<mid then l.fac q else r.fac q
  keys := .branch mid l.keys r.keys
  pass := by
    intro q lo hi
    by_cases left : q<mid
    · simpa only [rowPass,if_pos left,Keys.has] using l.pass q lo left
    · simpa only [rowPass,if_neg left,Keys.has] using r.pass q (by omega) hi
  children := ⟨l.children,r.children⟩

theorem Segment.finish {scale : ℕ} {s : State} {low stop : ℕ}
    (seg : Segment scale s low stop) (hint : Hint) (ab : s.den<s.num)
    (start : low=max (s.last+1) (s.den/(s.num-s.den)))
    (finish : stop=adjust s.num s.den s.budget (s.den*s.budget/(s.num-s.den)) hint + 1) :
    Covered scale s :=
  node s hint seg.fac seg.keys (checked_interval ab start finish seg.pass) seg.children

end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.Segment.finish
