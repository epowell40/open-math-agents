import DayFiveKernelTrials
import DayTwentyLong6
import DayTwentyLong7
import DayTwentyLong8
import DayTwentyLong9
import DayTwentyLong10

/-! Exclude every candidate residue-two divisor of F20 through the next
named surviving prime of the general singleton classification. -/
namespace OMA.FiveTrials.Batch
open Finset
set_option maxRecDepth 64000
theorem up_to_next (i : ℕ) (inside : i<356460) (prime : (candidate 20 i).Prime) :
    ¬candidate 20 i∣Nat.fermatNumber 20 := by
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
  by_cases h6 : i<229376
  · have idx : 196608+(i-196608)=i := by omega
    have pr : (candidate 20 (196608+(i-196608))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-196608) beyond20_6 (by change i-196608<32768; omega) pr
    rwa [idx] at closed
  by_cases h7 : i<262144
  · have idx : 229376+(i-229376)=i := by omega
    have pr : (candidate 20 (229376+(i-229376))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-229376) beyond20_7 (by change i-229376<32768; omega) pr
    rwa [idx] at closed
  by_cases h8 : i<294912
  · have idx : 262144+(i-262144)=i := by omega
    have pr : (candidate 20 (262144+(i-262144))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-262144) beyond20_8 (by change i-262144<32768; omega) pr
    rwa [idx] at closed
  by_cases h9 : i<327680
  · have idx : 294912+(i-294912)=i := by omega
    have pr : (candidate 20 (294912+(i-294912))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-294912) beyond20_9 (by change i-294912<32768; omega) pr
    rwa [idx] at closed
  by_cases h10 : i<360448
  · have idx : 327680+(i-327680)=i := by omega
    have pr : (candidate 20 (327680+(i-327680))).Prime := by rwa [idx]
    have closed := run_sound (i:=i-327680) beyond20_10 (by change i-327680<32768; omega) pr
    rwa [idx] at closed
  omega

theorem f20_large {q : ℕ} (qp : q.Prime) (res : q%3=2) (f : q∣Nat.fermatNumber 20) :
    4485296422913<q := by
  by_contra! small
  obtain ⟨i,hi,eq⟩ := represented (t:=20) (bits:=43) (by decide) qp res (by omega) f
  have low : i<356460 := by
    change 4194304*(3*i+1)+1=q at eq
    omega
  exact up_to_next i low (by rwa [eq]) (by rwa [eq])
end OMA.FiveTrials.Batch
#print axioms OMA.FiveTrials.Batch.f20_large
