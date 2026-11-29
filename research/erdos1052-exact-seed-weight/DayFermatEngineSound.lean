import DayFermatEngine
import DayFermatBatch

namespace OMA.FermatBudgetScreen

private theorem same_tower (q t : ℕ) : OMA.FermatEngine.tower q t=tower q t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [OMA.FermatEngine.tower,tower,ih]
private theorem same_cell (t q : ℕ) : OMA.FermatEngine.cell t q=cell t q := by
  simp only [OMA.FermatEngine.cell,cell,same_tower]
private theorem same_scan (t s n q : ℕ) : OMA.FermatEngine.scan t s n q=scan t s n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [OMA.FermatEngine.scan,scan,same_cell,ih]
private theorem same_product (s h q : ℕ) : OMA.FermatEngine.blockProduct s h q=blockProduct s h q := by
  induction h generalizing q with
  | zero => rfl
  | succ h ih => simp only [OMA.FermatEngine.blockProduct,blockProduct,ih]
private theorem same_batch (t q s h : ℕ) : OMA.FermatEngine.batchCell t q s h=batchCell t q s h := by
  simp only [OMA.FermatEngine.batchCell,batchCell,same_product,same_tower]
private theorem same_blocks (t s h n q : ℕ) : OMA.FermatEngine.blocks t s h n q=blocks t s h n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [OMA.FermatEngine.blocks,blocks,same_batch,same_scan,ih]

theorem engine_blocks {t q s h n : ℕ} (ok : OMA.FermatEngine.blocks t s h n q=true) :
    Clear t q s (2^h*n) := by
  apply blocks_sound
  rwa [same_blocks] at ok

theorem engine_scan {t q s n : ℕ} (ok : OMA.FermatEngine.scan t s n q=true) :
    Clear t q s n := by
  apply scan_sound
  rwa [same_scan] at ok

end OMA.FermatBudgetScreen
#print axioms OMA.FermatBudgetScreen.engine_blocks
#print axioms OMA.FermatBudgetScreen.engine_scan
