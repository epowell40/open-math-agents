import NightSevenStart

/-! Count the possible small prime factors of the binary component by assigning
a distinct smaller prime to each shifted term that is neither a power of two
nor a multiple of three. -/
namespace OMA.NightSeven
open Finset OMA.ReservedSeven.Search
open scoped BigOperators

def exponentPool (b : ℕ) : Finset ℕ := (range (b+1)).filter Nat.Prime

theorem terminal_card {P T : Finset ℕ} (D : Divisors P) (budget : ∑p∈P,cost p≤7)
    (b : ℕ) (sub : T⊆P) (cap : ∀p∈T,p≤2^b)
    (unused : ∀q∈T,∀p∈P,¬q∣p+1) : T.card≤(exponentPool b).card+7 := by
  classical
  let S := P.filter (fun p => p≤2^b)
  let R := S.filter (fun p => parents p≠∅)
  let V := P.filter (fun p => 0<cost p)
  let M := (exponentPool b).image (fun e => 2^e-1)
  have ts : T⊆S := fun p hp => mem_filter.mpr ⟨sub hp,cap p hp⟩
  have sp : S⊆P := filter_subset _ _
  have facts (p : ℕ) (hp : p∈R) : (supplier p).Prime ∧ 3<supplier p ∧ supplier p∣p+1 := by
    have hn := Finset.nonempty_iff_ne_empty.mpr (mem_filter.mp hp).2
    have hm : supplier p∈parents p := by simpa only [supplier,dif_pos hn] using Finset.min'_mem (parents p) hn
    exact parent_divides hm
  have maps : Set.MapsTo supplier (R : Set ℕ) ((S\T : Finset ℕ) : Set ℕ) := by
    intro p hp
    have ins := (mem_filter.mp hp).1
    have pp := D.prime p (sp ins)
    obtain ⟨pr,gt,dv⟩ := facts p hp
    have smaller : supplier p ≤ p := by
      have le := Nat.le_of_dvd (by omega : 0<p+1) dv
      by_contra! no
      have eq : supplier p=p+1 := by omega
      have odd1 := pr.odd_of_ne_two (by omega)
      have odd2 := pp.1.odd_of_ne_two (by omega)
      rw [eq] at odd1
      obtain ⟨a,ha⟩ := odd1
      obtain ⟨c,hc⟩ := odd2
      omega
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨D.step _ pr gt p (sp ins) dv,smaller.trans (mem_filter.mp ins).2⟩,
      fun ht => unused _ ht p (sp ins) dv⟩
  have inj : (R : Set ℕ).InjOn supplier := by
    intro p hp r hr same
    exact D.single _ (facts p hp).1 (facts p hp).2.1 p (sp (mem_filter.mp hp).1) r
      (sp (mem_filter.mp hr).1) (facts p hp).2.2 (same ▸ (facts r hr).2.2)
  have counted := card_le_card_of_injOn supplier maps inj
  have vcount : V.card≤7 := by
    have one : ∑p∈V,1 ≤ ∑p∈V,cost p := sum_le_sum fun p hp => (mem_filter.mp hp).2
    have le := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => 0<cost p) P) (f:=cost) (fun _ _ _ => Nat.zero_le _)
    simpa [V] using (one.trans (le.trans budget))
  have remain : S\R ⊆ V∪M := by
    intro p hp
    obtain ⟨ps,nr⟩ := mem_sdiff.mp hp
    by_cases used : 0<cost p
    · exact mem_union_left _ (mem_filter.mpr ⟨sp ps,used⟩)
    have empty : parents p=∅ := by by_contra h; exact nr (mem_filter.mpr ⟨ps,h⟩)
    obtain ⟨e,shape⟩ := bare_power (p:=p) ⟨empty,by omega⟩
    have mp : (mersenne e).Prime := by
      have id : mersenne e=p := by unfold mersenne; omega
      exact id ▸ (D.prime p (sp ps)).1
    have top : e≤b := by
      by_contra! big
      have power := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : b+1≤e)
      rw [pow_succ] at power
      have lim := (mem_filter.mp ps).2
      have pg := (D.prime p (sp ps)).2
      omega
    exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),mp.of_mersenne⟩,by omega⟩)
  have u := (card_le_card remain).trans (card_union_le V M)
  have im : M.card≤(exponentPool b).card := card_image_le
  rw [card_sdiff_of_subset ts] at counted
  rw [card_sdiff_of_subset (show R⊆S from filter_subset _ _)] at u
  have tc := card_le_card ts
  omega

end OMA.NightSeven
#print axioms OMA.NightSeven.terminal_card
