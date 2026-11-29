import DayFermatLevels

namespace OMA.FermatBudgetScreen.DayFermatBound51From30
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem screen30b0 : Clear 30 17179869185 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b1 : Clear 30 79182017069057 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b2 : Clear 30 158346854268929 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b3 : Clear 30 237511691468801 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b4 : Clear 30 316676528668673 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b5 : Clear 30 395841365868545 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b6 : Clear 30 475006203068417 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b7 : Clear 30 554171040268289 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b8 : Clear 30 633335877468161 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b9 : Clear 30 712500714668033 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b10 : Clear 30 791665551867905 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b11 : Clear 30 870830389067777 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b12 : Clear 30 949995226267649 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b13 : Clear 30 1029160063467521 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b14 : Clear 30 1108324900667393 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b15 : Clear 30 1187489737867265 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b16 : Clear 30 1266654575067137 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b17 : Clear 30 1345819412267009 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b18 : Clear 30 1424984249466881 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b19 : Clear 30 1504149086666753 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b20 : Clear 30 1583313923866625 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b21 : Clear 30 1662478761066497 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b22 : Clear 30 1741643598266369 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b23 : Clear 30 1820808435466241 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b24 : Clear 30 1899973272666113 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b25 : Clear 30 1979138109865985 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b26 : Clear 30 2058302947065857 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b27 : Clear 30 2137467784265729 38654705664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen30b28 : Clear 30 2216632621465601 38654705664 910 :=
  scan_sound (by decide +kernel)

private theorem group30_2048_4096 : Clear 30 79182017069057 38654705664 4096 :=
  @combine 30 79182017069057 38654705664 2048 2048 screen30b1 screen30b2

private theorem group30_0_6144 : Clear 30 17179869185 38654705664 6144 :=
  @combine 30 17179869185 38654705664 2048 4096 screen30b0 group30_2048_4096

private theorem group30_6144_4096 : Clear 30 237511691468801 38654705664 4096 :=
  @combine 30 237511691468801 38654705664 2048 2048 screen30b3 screen30b4

private theorem group30_10240_4096 : Clear 30 395841365868545 38654705664 4096 :=
  @combine 30 395841365868545 38654705664 2048 2048 screen30b5 screen30b6

private theorem group30_6144_8192 : Clear 30 237511691468801 38654705664 8192 :=
  @combine 30 237511691468801 38654705664 4096 4096 group30_6144_4096 group30_10240_4096

private theorem group30_0_14336 : Clear 30 17179869185 38654705664 14336 :=
  @combine 30 17179869185 38654705664 6144 8192 group30_0_6144 group30_6144_8192

private theorem group30_16384_4096 : Clear 30 633335877468161 38654705664 4096 :=
  @combine 30 633335877468161 38654705664 2048 2048 screen30b8 screen30b9

private theorem group30_14336_6144 : Clear 30 554171040268289 38654705664 6144 :=
  @combine 30 554171040268289 38654705664 2048 4096 screen30b7 group30_16384_4096

private theorem group30_20480_4096 : Clear 30 791665551867905 38654705664 4096 :=
  @combine 30 791665551867905 38654705664 2048 2048 screen30b10 screen30b11

private theorem group30_24576_4096 : Clear 30 949995226267649 38654705664 4096 :=
  @combine 30 949995226267649 38654705664 2048 2048 screen30b12 screen30b13

private theorem group30_20480_8192 : Clear 30 791665551867905 38654705664 8192 :=
  @combine 30 791665551867905 38654705664 4096 4096 group30_20480_4096 group30_24576_4096

private theorem group30_14336_14336 : Clear 30 554171040268289 38654705664 14336 :=
  @combine 30 554171040268289 38654705664 6144 8192 group30_14336_6144 group30_20480_8192

private theorem group30_0_28672 : Clear 30 17179869185 38654705664 28672 :=
  @combine 30 17179869185 38654705664 14336 14336 group30_0_14336 group30_14336_14336

private theorem group30_30720_4096 : Clear 30 1187489737867265 38654705664 4096 :=
  @combine 30 1187489737867265 38654705664 2048 2048 screen30b15 screen30b16

private theorem group30_28672_6144 : Clear 30 1108324900667393 38654705664 6144 :=
  @combine 30 1108324900667393 38654705664 2048 4096 screen30b14 group30_30720_4096

private theorem group30_34816_4096 : Clear 30 1345819412267009 38654705664 4096 :=
  @combine 30 1345819412267009 38654705664 2048 2048 screen30b17 screen30b18

private theorem group30_38912_4096 : Clear 30 1504149086666753 38654705664 4096 :=
  @combine 30 1504149086666753 38654705664 2048 2048 screen30b19 screen30b20

private theorem group30_34816_8192 : Clear 30 1345819412267009 38654705664 8192 :=
  @combine 30 1345819412267009 38654705664 4096 4096 group30_34816_4096 group30_38912_4096

private theorem group30_28672_14336 : Clear 30 1108324900667393 38654705664 14336 :=
  @combine 30 1108324900667393 38654705664 6144 8192 group30_28672_6144 group30_34816_8192

private theorem group30_43008_4096 : Clear 30 1662478761066497 38654705664 4096 :=
  @combine 30 1662478761066497 38654705664 2048 2048 screen30b21 screen30b22

private theorem group30_47104_4096 : Clear 30 1820808435466241 38654705664 4096 :=
  @combine 30 1820808435466241 38654705664 2048 2048 screen30b23 screen30b24

private theorem group30_43008_8192 : Clear 30 1662478761066497 38654705664 8192 :=
  @combine 30 1662478761066497 38654705664 4096 4096 group30_43008_4096 group30_47104_4096

private theorem group30_51200_4096 : Clear 30 1979138109865985 38654705664 4096 :=
  @combine 30 1979138109865985 38654705664 2048 2048 screen30b25 screen30b26

private theorem group30_55296_2958 : Clear 30 2137467784265729 38654705664 2958 :=
  @combine 30 2137467784265729 38654705664 2048 910 screen30b27 screen30b28

private theorem group30_51200_7054 : Clear 30 1979138109865985 38654705664 7054 :=
  @combine 30 1979138109865985 38654705664 4096 2958 group30_51200_4096 group30_55296_2958

private theorem group30_43008_15246 : Clear 30 1662478761066497 38654705664 15246 :=
  @combine 30 1662478761066497 38654705664 8192 7054 group30_43008_8192 group30_51200_7054

private theorem group30_28672_29582 : Clear 30 1108324900667393 38654705664 29582 :=
  @combine 30 1108324900667393 38654705664 14336 15246 group30_28672_14336 group30_43008_15246

private theorem group30_0_58254 : Clear 30 17179869185 38654705664 58254 :=
  @combine 30 17179869185 38654705664 28672 29582 group30_0_28672 group30_28672_29582

private theorem level30 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(30+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^30)+1 :=
  @level_sound 30 (2^51) 9 4 58254 (by decide) (by decide +kernel) (by decide) group30_0_58254 k q size form pr shift

private theorem screen31b0 : Clear 31 17179869185 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b1 : Clear 31 158346854268929 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b2 : Clear 31 316676528668673 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b3 : Clear 31 475006203068417 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b4 : Clear 31 633335877468161 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b5 : Clear 31 791665551867905 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b6 : Clear 31 949995226267649 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b7 : Clear 31 1108324900667393 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b8 : Clear 31 1266654575067137 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b9 : Clear 31 1424984249466881 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b10 : Clear 31 1583313923866625 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b11 : Clear 31 1741643598266369 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b12 : Clear 31 1899973272666113 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b13 : Clear 31 2058302947065857 77309411328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen31b14 : Clear 31 2216632621465601 77309411328 455 :=
  scan_sound (by decide +kernel)

private theorem group31_2048_4096 : Clear 31 158346854268929 77309411328 4096 :=
  @combine 31 158346854268929 77309411328 2048 2048 screen31b1 screen31b2

private theorem group31_0_6144 : Clear 31 17179869185 77309411328 6144 :=
  @combine 31 17179869185 77309411328 2048 4096 screen31b0 group31_2048_4096

private theorem group31_6144_4096 : Clear 31 475006203068417 77309411328 4096 :=
  @combine 31 475006203068417 77309411328 2048 2048 screen31b3 screen31b4

private theorem group31_10240_4096 : Clear 31 791665551867905 77309411328 4096 :=
  @combine 31 791665551867905 77309411328 2048 2048 screen31b5 screen31b6

private theorem group31_6144_8192 : Clear 31 475006203068417 77309411328 8192 :=
  @combine 31 475006203068417 77309411328 4096 4096 group31_6144_4096 group31_10240_4096

private theorem group31_0_14336 : Clear 31 17179869185 77309411328 14336 :=
  @combine 31 17179869185 77309411328 6144 8192 group31_0_6144 group31_6144_8192

private theorem group31_14336_4096 : Clear 31 1108324900667393 77309411328 4096 :=
  @combine 31 1108324900667393 77309411328 2048 2048 screen31b7 screen31b8

private theorem group31_18432_4096 : Clear 31 1424984249466881 77309411328 4096 :=
  @combine 31 1424984249466881 77309411328 2048 2048 screen31b9 screen31b10

private theorem group31_14336_8192 : Clear 31 1108324900667393 77309411328 8192 :=
  @combine 31 1108324900667393 77309411328 4096 4096 group31_14336_4096 group31_18432_4096

private theorem group31_22528_4096 : Clear 31 1741643598266369 77309411328 4096 :=
  @combine 31 1741643598266369 77309411328 2048 2048 screen31b11 screen31b12

private theorem group31_26624_2503 : Clear 31 2058302947065857 77309411328 2503 :=
  @combine 31 2058302947065857 77309411328 2048 455 screen31b13 screen31b14

private theorem group31_22528_6599 : Clear 31 1741643598266369 77309411328 6599 :=
  @combine 31 1741643598266369 77309411328 4096 2503 group31_22528_4096 group31_26624_2503

private theorem group31_14336_14791 : Clear 31 1108324900667393 77309411328 14791 :=
  @combine 31 1108324900667393 77309411328 8192 6599 group31_14336_8192 group31_22528_6599

private theorem group31_0_29127 : Clear 31 17179869185 77309411328 29127 :=
  @combine 31 17179869185 77309411328 14336 14791 group31_0_14336 group31_14336_14791

private theorem level31 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(31+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^31)+1 :=
  @level_sound 31 (2^51) 9 2 29127 (by decide) (by decide +kernel) (by decide) group31_0_29127 k q size form pr shift

private theorem screen32b0 : Clear 32 17179869185 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b1 : Clear 32 316676528668673 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b2 : Clear 32 633335877468161 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b3 : Clear 32 949995226267649 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b4 : Clear 32 1266654575067137 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b5 : Clear 32 1583313923866625 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b6 : Clear 32 1899973272666113 154618822656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen32b7 : Clear 32 2216632621465601 154618822656 228 :=
  scan_sound (by decide +kernel)

private theorem group32_0_4096 : Clear 32 17179869185 154618822656 4096 :=
  @combine 32 17179869185 154618822656 2048 2048 screen32b0 screen32b1

private theorem group32_4096_4096 : Clear 32 633335877468161 154618822656 4096 :=
  @combine 32 633335877468161 154618822656 2048 2048 screen32b2 screen32b3

private theorem group32_0_8192 : Clear 32 17179869185 154618822656 8192 :=
  @combine 32 17179869185 154618822656 4096 4096 group32_0_4096 group32_4096_4096

private theorem group32_8192_4096 : Clear 32 1266654575067137 154618822656 4096 :=
  @combine 32 1266654575067137 154618822656 2048 2048 screen32b4 screen32b5

private theorem group32_12288_2276 : Clear 32 1899973272666113 154618822656 2276 :=
  @combine 32 1899973272666113 154618822656 2048 228 screen32b6 screen32b7

private theorem group32_8192_6372 : Clear 32 1266654575067137 154618822656 6372 :=
  @combine 32 1266654575067137 154618822656 4096 2276 group32_8192_4096 group32_12288_2276

private theorem group32_0_14564 : Clear 32 17179869185 154618822656 14564 :=
  @combine 32 17179869185 154618822656 8192 6372 group32_0_8192 group32_8192_6372

private theorem level32 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(32+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^32)+1 :=
  @level_sound 32 (2^51) 9 1 14564 (by decide) (by decide +kernel) (by decide) group32_0_14564 k q size form pr shift

private theorem screen33b0 : Clear 33 171798691841 309237645312 2048 :=
  scan_sound (by decide +kernel)

private theorem screen33b1 : Clear 33 633490496290817 309237645312 2048 :=
  scan_sound (by decide +kernel)

private theorem screen33b2 : Clear 33 1266809193889793 309237645312 2048 :=
  scan_sound (by decide +kernel)

private theorem screen33b3 : Clear 33 1900127891488769 309237645312 1138 :=
  scan_sound (by decide +kernel)

private theorem group33_0_4096 : Clear 33 171798691841 309237645312 4096 :=
  @combine 33 171798691841 309237645312 2048 2048 screen33b0 screen33b1

private theorem group33_4096_3186 : Clear 33 1266809193889793 309237645312 3186 :=
  @combine 33 1266809193889793 309237645312 2048 1138 screen33b2 screen33b3

private theorem group33_0_7282 : Clear 33 171798691841 309237645312 7282 :=
  @combine 33 171798691841 309237645312 4096 3186 group33_0_4096 group33_4096_3186

private theorem level33 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(33+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^33)+1 :=
  @level_sound 33 (2^51) 9 5 7282 (by decide) (by decide +kernel) (by decide) group33_0_7282 k q size form pr shift

private theorem screen34b0 : Clear 34 481036337153 618475290624 2048 :=
  scan_sound (by decide +kernel)

private theorem screen34b1 : Clear 34 1267118431535105 618475290624 1593 :=
  scan_sound (by decide +kernel)

private theorem group34_0_3641 : Clear 34 481036337153 618475290624 3641 :=
  @combine 34 481036337153 618475290624 2048 1593 screen34b0 screen34b1

private theorem level34 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(34+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^34)+1 :=
  @level_sound 34 (2^51) 9 7 3641 (by decide) (by decide +kernel) (by decide) group34_0_3641 k q size form pr shift

private theorem screen35b0 : Clear 35 1099511627777 1236950581248 1820 :=
  scan_sound (by decide +kernel)

private theorem level35 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(35+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^35)+1 :=
  @level_sound 35 (2^51) 9 8 1820 (by decide) (by decide +kernel) (by decide) screen35b0 k q size form pr shift

private theorem screen36b0 : Clear 36 1099511627777 2473901162496 910 :=
  scan_sound (by decide +kernel)

private theorem level36 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(36+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^36)+1 :=
  @level_sound 36 (2^51) 9 4 910 (by decide) (by decide +kernel) (by decide) screen36b0 k q size form pr shift

private theorem screen37b0 : Clear 37 1099511627777 4947802324992 455 :=
  scan_sound (by decide +kernel)

private theorem level37 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(37+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^37)+1 :=
  @level_sound 37 (2^51) 9 2 455 (by decide) (by decide +kernel) (by decide) screen37b0 k q size form pr shift

private theorem screen38b0 : Clear 38 1099511627777 9895604649984 228 :=
  scan_sound (by decide +kernel)

private theorem level38 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(38+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^38)+1 :=
  @level_sound 38 (2^51) 9 1 228 (by decide) (by decide +kernel) (by decide) screen38b0 k q size form pr shift

private theorem screen39b0 : Clear 39 10995116277761 19791209299968 114 :=
  scan_sound (by decide +kernel)

private theorem level39 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(39+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^39)+1 :=
  @level_sound 39 (2^51) 9 5 114 (by decide) (by decide +kernel) (by decide) screen39b0 k q size form pr shift

private theorem screen40b0 : Clear 40 30786325577729 39582418599936 57 :=
  scan_sound (by decide +kernel)

private theorem level40 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(40+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^40)+1 :=
  @level_sound 40 (2^51) 9 7 57 (by decide) (by decide +kernel) (by decide) screen40b0 k q size form pr shift

private theorem screen41b0 : Clear 41 70368744177665 79164837199872 28 :=
  scan_sound (by decide +kernel)

private theorem level41 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(41+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^41)+1 :=
  @level_sound 41 (2^51) 9 8 28 (by decide) (by decide +kernel) (by decide) screen41b0 k q size form pr shift

private theorem screen42b0 : Clear 42 70368744177665 158329674399744 14 :=
  scan_sound (by decide +kernel)

private theorem level42 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(42+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^42)+1 :=
  @level_sound 42 (2^51) 9 4 14 (by decide) (by decide +kernel) (by decide) screen42b0 k q size form pr shift

private theorem screen43b0 : Clear 43 70368744177665 316659348799488 7 :=
  scan_sound (by decide +kernel)

private theorem level43 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(43+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^43)+1 :=
  @level_sound 43 (2^51) 9 2 7 (by decide) (by decide +kernel) (by decide) screen43b0 k q size form pr shift

private theorem screen44b0 : Clear 44 70368744177665 633318697598976 4 :=
  scan_sound (by decide +kernel)

private theorem level44 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(44+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^44)+1 :=
  @level_sound 44 (2^51) 9 1 4 (by decide) (by decide +kernel) (by decide) screen44b0 k q size form pr shift

private theorem screen45b0 : Clear 45 703687441776641 1266637395197952 2 :=
  scan_sound (by decide +kernel)

private theorem level45 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(45+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^45)+1 :=
  @level_sound 45 (2^51) 9 5 2 (by decide) (by decide +kernel) (by decide) screen45b0 k q size form pr shift

private theorem screen46b0 : Clear 46 1970324836974593 2533274790395904 1 :=
  scan_sound (by decide +kernel)

private theorem level46 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(46+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^46)+1 :=
  @level_sound 46 (2^51) 9 7 1 (by decide) (by decide +kernel) (by decide) screen46b0 k q size form pr shift

private theorem level47 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(47+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^47)+1 :=
  @level_sound 47 (2^51) 9 8 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

private theorem level48 {q k : ℕ} (size : q≤2^51) (form : q=k*2^(48+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^48)+1 :=
  @level_sound 48 (2^51) 9 4 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

theorem no_divisor {t k q : ℕ} (low : 30≤t) (size : q≤2^51)
    (form : q=k*2^(t+2)+1) (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^t)+1 := by
  have kp : 0<k := by
    by_contra! neg
    have zero : k=0 := by omega
    rw [zero,Nat.zero_mul,Nat.zero_add] at form
    exact pr.ne_one form
  have hi : t≤48 := by
    by_contra! above
    have lowerPower := Nat.pow_le_pow_right (n:=2) (by decide) (show 51≤t+2 by omega)
    have large := Nat.le_mul_of_pos_left (2^(t+2)) kp
    omega
  interval_cases t
  · exact level30 size form pr shift
  · exact level31 size form pr shift
  · exact level32 size form pr shift
  · exact level33 size form pr shift
  · exact level34 size form pr shift
  · exact level35 size form pr shift
  · exact level36 size form pr shift
  · exact level37 size form pr shift
  · exact level38 size form pr shift
  · exact level39 size form pr shift
  · exact level40 size form pr shift
  · exact level41 size form pr shift
  · exact level42 size form pr shift
  · exact level43 size form pr shift
  · exact level44 size form pr shift
  · exact level45 size form pr shift
  · exact level46 size form pr shift
  · exact level47 size form pr shift
  · exact level48 size form pr shift
end OMA.FermatBudgetScreen.DayFermatBound51From30
#print axioms OMA.FermatBudgetScreen.DayFermatBound51From30.no_divisor
