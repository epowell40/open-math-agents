import DayBatch20Piece0
import DayBatch24Piece0
import DayBatch33Piece0
import DayBatch34Piece0
import DayBatch35Piece0
import DayBatch20Piece1
import DayBatch24Piece1
import DayBatch33Piece1
import DayBatch34Piece1
import DayBatch35Piece1
import DayBatch20Piece2
import DayBatch24Piece2
import DayBatch33Piece2
import DayBatch34Piece2
import DayBatch35Piece2
import DayBatch20Piece3
import DayBatch24Piece3
import DayBatch33Piece3
import DayBatch34Piece3
import DayBatch35Piece3
import DayBatch20Piece4
import DayBatch24Piece4
import DayBatch33Piece4
import DayBatch34Piece4
import DayBatch35Piece4
import DayBatch20Piece5
import DayBatch24Piece5
import DayBatch33Piece5
import DayBatch34Piece5
import DayBatch35Piece5

/-! Kernel-verified lower bounds on all five size-restricted factors. -/
namespace OMA.FiveTrials.Batch
set_option maxRecDepth 64000
theorem covered20 : Covered 20 41 := by
  intro i within prime
  have top : i<196608 := lt_of_lt_of_le within (by decide +kernel)
  apply no_residue
  by_cases h0 : i<32768
  · have idx : 0+(i-0)=i := by omega
    have pr : (candidate 20 (0+(i-0))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-0) b20_0 (by change i-0<32768; omega) pr
    rwa [idx] at closed
  by_cases h1 : i<65536
  · have idx : 32768+(i-32768)=i := by omega
    have pr : (candidate 20 (32768+(i-32768))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-32768) b20_1 (by change i-32768<32768; omega) pr
    rwa [idx] at closed
  by_cases h2 : i<98304
  · have idx : 65536+(i-65536)=i := by omega
    have pr : (candidate 20 (65536+(i-65536))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-65536) b20_2 (by change i-65536<32768; omega) pr
    rwa [idx] at closed
  by_cases h3 : i<131072
  · have idx : 98304+(i-98304)=i := by omega
    have pr : (candidate 20 (98304+(i-98304))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-98304) b20_3 (by change i-98304<32768; omega) pr
    rwa [idx] at closed
  by_cases h4 : i<163840
  · have idx : 131072+(i-131072)=i := by omega
    have pr : (candidate 20 (131072+(i-131072))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-131072) b20_4 (by change i-131072<32768; omega) pr
    rwa [idx] at closed
  by_cases h5 : i<196608
  · have idx : 163840+(i-163840)=i := by omega
    have pr : (candidate 20 (163840+(i-163840))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-163840) b20_5 (by change i-163840<32768; omega) pr
    rwa [idx] at closed
  omega
theorem covered24 : Covered 24 45 := by
  intro i within prime
  have top : i<196608 := lt_of_lt_of_le within (by decide +kernel)
  apply no_residue
  by_cases h0 : i<32768
  · have idx : 0+(i-0)=i := by omega
    have pr : (candidate 24 (0+(i-0))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-0) b24_0 (by change i-0<32768; omega) pr
    rwa [idx] at closed
  by_cases h1 : i<65536
  · have idx : 32768+(i-32768)=i := by omega
    have pr : (candidate 24 (32768+(i-32768))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-32768) b24_1 (by change i-32768<32768; omega) pr
    rwa [idx] at closed
  by_cases h2 : i<98304
  · have idx : 65536+(i-65536)=i := by omega
    have pr : (candidate 24 (65536+(i-65536))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-65536) b24_2 (by change i-65536<32768; omega) pr
    rwa [idx] at closed
  by_cases h3 : i<131072
  · have idx : 98304+(i-98304)=i := by omega
    have pr : (candidate 24 (98304+(i-98304))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-98304) b24_3 (by change i-98304<32768; omega) pr
    rwa [idx] at closed
  by_cases h4 : i<163840
  · have idx : 131072+(i-131072)=i := by omega
    have pr : (candidate 24 (131072+(i-131072))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-131072) b24_4 (by change i-131072<32768; omega) pr
    rwa [idx] at closed
  by_cases h5 : i<196608
  · have idx : 163840+(i-163840)=i := by omega
    have pr : (candidate 24 (163840+(i-163840))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-163840) b24_5 (by change i-163840<32768; omega) pr
    rwa [idx] at closed
  omega
theorem covered33 : Covered 33 54 := by
  intro i within prime
  have top : i<196608 := lt_of_lt_of_le within (by decide +kernel)
  apply no_residue
  by_cases h0 : i<32768
  · have idx : 0+(i-0)=i := by omega
    have pr : (candidate 33 (0+(i-0))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-0) b33_0 (by change i-0<32768; omega) pr
    rwa [idx] at closed
  by_cases h1 : i<65536
  · have idx : 32768+(i-32768)=i := by omega
    have pr : (candidate 33 (32768+(i-32768))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-32768) b33_1 (by change i-32768<32768; omega) pr
    rwa [idx] at closed
  by_cases h2 : i<98304
  · have idx : 65536+(i-65536)=i := by omega
    have pr : (candidate 33 (65536+(i-65536))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-65536) b33_2 (by change i-65536<32768; omega) pr
    rwa [idx] at closed
  by_cases h3 : i<131072
  · have idx : 98304+(i-98304)=i := by omega
    have pr : (candidate 33 (98304+(i-98304))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-98304) b33_3 (by change i-98304<32768; omega) pr
    rwa [idx] at closed
  by_cases h4 : i<163840
  · have idx : 131072+(i-131072)=i := by omega
    have pr : (candidate 33 (131072+(i-131072))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-131072) b33_4 (by change i-131072<32768; omega) pr
    rwa [idx] at closed
  by_cases h5 : i<196608
  · have idx : 163840+(i-163840)=i := by omega
    have pr : (candidate 33 (163840+(i-163840))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-163840) b33_5 (by change i-163840<32768; omega) pr
    rwa [idx] at closed
  omega
theorem covered34 : Covered 34 55 := by
  intro i within prime
  have top : i<196608 := lt_of_lt_of_le within (by decide +kernel)
  apply no_residue
  by_cases h0 : i<32768
  · have idx : 0+(i-0)=i := by omega
    have pr : (candidate 34 (0+(i-0))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-0) b34_0 (by change i-0<32768; omega) pr
    rwa [idx] at closed
  by_cases h1 : i<65536
  · have idx : 32768+(i-32768)=i := by omega
    have pr : (candidate 34 (32768+(i-32768))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-32768) b34_1 (by change i-32768<32768; omega) pr
    rwa [idx] at closed
  by_cases h2 : i<98304
  · have idx : 65536+(i-65536)=i := by omega
    have pr : (candidate 34 (65536+(i-65536))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-65536) b34_2 (by change i-65536<32768; omega) pr
    rwa [idx] at closed
  by_cases h3 : i<131072
  · have idx : 98304+(i-98304)=i := by omega
    have pr : (candidate 34 (98304+(i-98304))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-98304) b34_3 (by change i-98304<32768; omega) pr
    rwa [idx] at closed
  by_cases h4 : i<163840
  · have idx : 131072+(i-131072)=i := by omega
    have pr : (candidate 34 (131072+(i-131072))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-131072) b34_4 (by change i-131072<32768; omega) pr
    rwa [idx] at closed
  by_cases h5 : i<196608
  · have idx : 163840+(i-163840)=i := by omega
    have pr : (candidate 34 (163840+(i-163840))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-163840) b34_5 (by change i-163840<32768; omega) pr
    rwa [idx] at closed
  omega
theorem covered35 : Covered 35 56 := by
  intro i within prime
  have top : i<196608 := lt_of_lt_of_le within (by decide +kernel)
  apply no_residue
  by_cases h0 : i<32768
  · have idx : 0+(i-0)=i := by omega
    have pr : (candidate 35 (0+(i-0))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-0) b35_0 (by change i-0<32768; omega) pr
    rwa [idx] at closed
  by_cases h1 : i<65536
  · have idx : 32768+(i-32768)=i := by omega
    have pr : (candidate 35 (32768+(i-32768))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-32768) b35_1 (by change i-32768<32768; omega) pr
    rwa [idx] at closed
  by_cases h2 : i<98304
  · have idx : 65536+(i-65536)=i := by omega
    have pr : (candidate 35 (65536+(i-65536))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-65536) b35_2 (by change i-65536<32768; omega) pr
    rwa [idx] at closed
  by_cases h3 : i<131072
  · have idx : 98304+(i-98304)=i := by omega
    have pr : (candidate 35 (98304+(i-98304))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-98304) b35_3 (by change i-98304<32768; omega) pr
    rwa [idx] at closed
  by_cases h4 : i<163840
  · have idx : 131072+(i-131072)=i := by omega
    have pr : (candidate 35 (131072+(i-131072))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-131072) b35_4 (by change i-131072<32768; omega) pr
    rwa [idx] at closed
  by_cases h5 : i<196608
  · have idx : 163840+(i-163840)=i := by omega
    have pr : (candidate 35 (163840+(i-163840))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-163840) b35_5 (by change i-163840<32768; omega) pr
    rwa [idx] at closed
  omega
end OMA.FiveTrials.Batch
#print axioms OMA.FiveTrials.Batch.covered20
#print axioms OMA.FiveTrials.Batch.covered24
#print axioms OMA.FiveTrials.Batch.covered33
#print axioms OMA.FiveTrials.Batch.covered34
#print axioms OMA.FiveTrials.Batch.covered35
