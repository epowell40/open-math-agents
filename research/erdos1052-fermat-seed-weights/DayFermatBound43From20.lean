import DayFermatLevels

namespace OMA.FermatBudgetScreen.DayFermatBound43From20
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem screen20b0 : Clear 20 41943041 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b1 : Clear 20 231970177025 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b2 : Clear 20 463898411009 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b3 : Clear 20 695826644993 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b4 : Clear 20 927754878977 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b5 : Clear 20 1159683112961 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b6 : Clear 20 1391611346945 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b7 : Clear 20 1623539580929 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b8 : Clear 20 1855467814913 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b9 : Clear 20 2087396048897 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b10 : Clear 20 2319324282881 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b11 : Clear 20 2551252516865 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b12 : Clear 20 2783180750849 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b13 : Clear 20 3015108984833 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b14 : Clear 20 3247037218817 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b15 : Clear 20 3478965452801 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b16 : Clear 20 3710893686785 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b17 : Clear 20 3942821920769 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b18 : Clear 20 4174750154753 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b19 : Clear 20 4406678388737 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b20 : Clear 20 4638606622721 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b21 : Clear 20 4870534856705 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b22 : Clear 20 5102463090689 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b23 : Clear 20 5334391324673 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b24 : Clear 20 5566319558657 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b25 : Clear 20 5798247792641 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b26 : Clear 20 6030176026625 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b27 : Clear 20 6262104260609 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b28 : Clear 20 6494032494593 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b29 : Clear 20 6725960728577 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b30 : Clear 20 6957888962561 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b31 : Clear 20 7189817196545 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b32 : Clear 20 7421745430529 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b33 : Clear 20 7653673664513 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b34 : Clear 20 7885601898497 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b35 : Clear 20 8117530132481 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b36 : Clear 20 8349458366465 113246208 2048 :=
  scan_sound (by decide +kernel)

private theorem screen20b37 : Clear 20 8581386600449 113246208 1896 :=
  scan_sound (by decide +kernel)

private theorem group20_0_4096 : Clear 20 41943041 113246208 4096 :=
  @combine 20 41943041 113246208 2048 2048 screen20b0 screen20b1

private theorem group20_4096_4096 : Clear 20 463898411009 113246208 4096 :=
  @combine 20 463898411009 113246208 2048 2048 screen20b2 screen20b3

private theorem group20_0_8192 : Clear 20 41943041 113246208 8192 :=
  @combine 20 41943041 113246208 4096 4096 group20_0_4096 group20_4096_4096

private theorem group20_8192_4096 : Clear 20 927754878977 113246208 4096 :=
  @combine 20 927754878977 113246208 2048 2048 screen20b4 screen20b5

private theorem group20_14336_4096 : Clear 20 1623539580929 113246208 4096 :=
  @combine 20 1623539580929 113246208 2048 2048 screen20b7 screen20b8

private theorem group20_12288_6144 : Clear 20 1391611346945 113246208 6144 :=
  @combine 20 1391611346945 113246208 2048 4096 screen20b6 group20_14336_4096

private theorem group20_8192_10240 : Clear 20 927754878977 113246208 10240 :=
  @combine 20 927754878977 113246208 4096 6144 group20_8192_4096 group20_12288_6144

private theorem group20_0_18432 : Clear 20 41943041 113246208 18432 :=
  @combine 20 41943041 113246208 8192 10240 group20_0_8192 group20_8192_10240

private theorem group20_18432_4096 : Clear 20 2087396048897 113246208 4096 :=
  @combine 20 2087396048897 113246208 2048 2048 screen20b9 screen20b10

private theorem group20_24576_4096 : Clear 20 2783180750849 113246208 4096 :=
  @combine 20 2783180750849 113246208 2048 2048 screen20b12 screen20b13

private theorem group20_22528_6144 : Clear 20 2551252516865 113246208 6144 :=
  @combine 20 2551252516865 113246208 2048 4096 screen20b11 group20_24576_4096

private theorem group20_18432_10240 : Clear 20 2087396048897 113246208 10240 :=
  @combine 20 2087396048897 113246208 4096 6144 group20_18432_4096 group20_22528_6144

private theorem group20_28672_4096 : Clear 20 3247037218817 113246208 4096 :=
  @combine 20 3247037218817 113246208 2048 2048 screen20b14 screen20b15

private theorem group20_34816_4096 : Clear 20 3942821920769 113246208 4096 :=
  @combine 20 3942821920769 113246208 2048 2048 screen20b17 screen20b18

private theorem group20_32768_6144 : Clear 20 3710893686785 113246208 6144 :=
  @combine 20 3710893686785 113246208 2048 4096 screen20b16 group20_34816_4096

private theorem group20_28672_10240 : Clear 20 3247037218817 113246208 10240 :=
  @combine 20 3247037218817 113246208 4096 6144 group20_28672_4096 group20_32768_6144

private theorem group20_18432_20480 : Clear 20 2087396048897 113246208 20480 :=
  @combine 20 2087396048897 113246208 10240 10240 group20_18432_10240 group20_28672_10240

private theorem group20_0_38912 : Clear 20 41943041 113246208 38912 :=
  @combine 20 41943041 113246208 18432 20480 group20_0_18432 group20_18432_20480

private theorem group20_38912_4096 : Clear 20 4406678388737 113246208 4096 :=
  @combine 20 4406678388737 113246208 2048 2048 screen20b19 screen20b20

private theorem group20_43008_4096 : Clear 20 4870534856705 113246208 4096 :=
  @combine 20 4870534856705 113246208 2048 2048 screen20b21 screen20b22

private theorem group20_38912_8192 : Clear 20 4406678388737 113246208 8192 :=
  @combine 20 4406678388737 113246208 4096 4096 group20_38912_4096 group20_43008_4096

private theorem group20_47104_4096 : Clear 20 5334391324673 113246208 4096 :=
  @combine 20 5334391324673 113246208 2048 2048 screen20b23 screen20b24

private theorem group20_53248_4096 : Clear 20 6030176026625 113246208 4096 :=
  @combine 20 6030176026625 113246208 2048 2048 screen20b26 screen20b27

private theorem group20_51200_6144 : Clear 20 5798247792641 113246208 6144 :=
  @combine 20 5798247792641 113246208 2048 4096 screen20b25 group20_53248_4096

private theorem group20_47104_10240 : Clear 20 5334391324673 113246208 10240 :=
  @combine 20 5334391324673 113246208 4096 6144 group20_47104_4096 group20_51200_6144

private theorem group20_38912_18432 : Clear 20 4406678388737 113246208 18432 :=
  @combine 20 4406678388737 113246208 8192 10240 group20_38912_8192 group20_47104_10240

private theorem group20_57344_4096 : Clear 20 6494032494593 113246208 4096 :=
  @combine 20 6494032494593 113246208 2048 2048 screen20b28 screen20b29

private theorem group20_63488_4096 : Clear 20 7189817196545 113246208 4096 :=
  @combine 20 7189817196545 113246208 2048 2048 screen20b31 screen20b32

private theorem group20_61440_6144 : Clear 20 6957888962561 113246208 6144 :=
  @combine 20 6957888962561 113246208 2048 4096 screen20b30 group20_63488_4096

private theorem group20_57344_10240 : Clear 20 6494032494593 113246208 10240 :=
  @combine 20 6494032494593 113246208 4096 6144 group20_57344_4096 group20_61440_6144

private theorem group20_67584_4096 : Clear 20 7653673664513 113246208 4096 :=
  @combine 20 7653673664513 113246208 2048 2048 screen20b33 screen20b34

private theorem group20_73728_3944 : Clear 20 8349458366465 113246208 3944 :=
  @combine 20 8349458366465 113246208 2048 1896 screen20b36 screen20b37

private theorem group20_71680_5992 : Clear 20 8117530132481 113246208 5992 :=
  @combine 20 8117530132481 113246208 2048 3944 screen20b35 group20_73728_3944

private theorem group20_67584_10088 : Clear 20 7653673664513 113246208 10088 :=
  @combine 20 7653673664513 113246208 4096 5992 group20_67584_4096 group20_71680_5992

private theorem group20_57344_20328 : Clear 20 6494032494593 113246208 20328 :=
  @combine 20 6494032494593 113246208 10240 10088 group20_57344_10240 group20_67584_10088

private theorem group20_38912_38760 : Clear 20 4406678388737 113246208 38760 :=
  @combine 20 4406678388737 113246208 18432 20328 group20_38912_18432 group20_57344_20328

private theorem group20_0_77672 : Clear 20 41943041 113246208 77672 :=
  @combine 20 41943041 113246208 38912 38760 group20_0_38912 group20_38912_38760

private theorem level20 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(20+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^20)+1 :=
  @level_sound 20 (2^43) 27 10 77672 (by decide) (by decide +kernel) (by decide) group20_0_77672 k q size form pr shift

private theorem screen21b0 : Clear 21 41943041 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b1 : Clear 21 463898411009 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b2 : Clear 21 927754878977 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b3 : Clear 21 1391611346945 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b4 : Clear 21 1855467814913 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b5 : Clear 21 2319324282881 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b6 : Clear 21 2783180750849 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b7 : Clear 21 3247037218817 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b8 : Clear 21 3710893686785 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b9 : Clear 21 4174750154753 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b10 : Clear 21 4638606622721 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b11 : Clear 21 5102463090689 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b12 : Clear 21 5566319558657 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b13 : Clear 21 6030176026625 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b14 : Clear 21 6494032494593 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b15 : Clear 21 6957888962561 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b16 : Clear 21 7421745430529 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b17 : Clear 21 7885601898497 226492416 2048 :=
  scan_sound (by decide +kernel)

private theorem screen21b18 : Clear 21 8349458366465 226492416 1972 :=
  scan_sound (by decide +kernel)

private theorem group21_0_4096 : Clear 21 41943041 226492416 4096 :=
  @combine 21 41943041 226492416 2048 2048 screen21b0 screen21b1

private theorem group21_4096_4096 : Clear 21 927754878977 226492416 4096 :=
  @combine 21 927754878977 226492416 2048 2048 screen21b2 screen21b3

private theorem group21_0_8192 : Clear 21 41943041 226492416 8192 :=
  @combine 21 41943041 226492416 4096 4096 group21_0_4096 group21_4096_4096

private theorem group21_8192_4096 : Clear 21 1855467814913 226492416 4096 :=
  @combine 21 1855467814913 226492416 2048 2048 screen21b4 screen21b5

private theorem group21_14336_4096 : Clear 21 3247037218817 226492416 4096 :=
  @combine 21 3247037218817 226492416 2048 2048 screen21b7 screen21b8

private theorem group21_12288_6144 : Clear 21 2783180750849 226492416 6144 :=
  @combine 21 2783180750849 226492416 2048 4096 screen21b6 group21_14336_4096

private theorem group21_8192_10240 : Clear 21 1855467814913 226492416 10240 :=
  @combine 21 1855467814913 226492416 4096 6144 group21_8192_4096 group21_12288_6144

private theorem group21_0_18432 : Clear 21 41943041 226492416 18432 :=
  @combine 21 41943041 226492416 8192 10240 group21_0_8192 group21_8192_10240

private theorem group21_18432_4096 : Clear 21 4174750154753 226492416 4096 :=
  @combine 21 4174750154753 226492416 2048 2048 screen21b9 screen21b10

private theorem group21_24576_4096 : Clear 21 5566319558657 226492416 4096 :=
  @combine 21 5566319558657 226492416 2048 2048 screen21b12 screen21b13

private theorem group21_22528_6144 : Clear 21 5102463090689 226492416 6144 :=
  @combine 21 5102463090689 226492416 2048 4096 screen21b11 group21_24576_4096

private theorem group21_18432_10240 : Clear 21 4174750154753 226492416 10240 :=
  @combine 21 4174750154753 226492416 4096 6144 group21_18432_4096 group21_22528_6144

private theorem group21_28672_4096 : Clear 21 6494032494593 226492416 4096 :=
  @combine 21 6494032494593 226492416 2048 2048 screen21b14 screen21b15

private theorem group21_34816_4020 : Clear 21 7885601898497 226492416 4020 :=
  @combine 21 7885601898497 226492416 2048 1972 screen21b17 screen21b18

private theorem group21_32768_6068 : Clear 21 7421745430529 226492416 6068 :=
  @combine 21 7421745430529 226492416 2048 4020 screen21b16 group21_34816_4020

private theorem group21_28672_10164 : Clear 21 6494032494593 226492416 10164 :=
  @combine 21 6494032494593 226492416 4096 6068 group21_28672_4096 group21_32768_6068

private theorem group21_18432_20404 : Clear 21 4174750154753 226492416 20404 :=
  @combine 21 4174750154753 226492416 10240 10164 group21_18432_10240 group21_28672_10164

private theorem group21_0_38836 : Clear 21 41943041 226492416 38836 :=
  @combine 21 41943041 226492416 18432 20404 group21_0_18432 group21_18432_20404

private theorem level21 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(21+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^21)+1 :=
  @level_sound 21 (2^43) 27 5 38836 (by decide) (by decide +kernel) (by decide) group21_0_38836 k q size form pr shift

private theorem screen22b0 : Clear 22 268435457 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b1 : Clear 22 927981371393 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b2 : Clear 22 1855694307329 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b3 : Clear 22 2783407243265 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b4 : Clear 22 3711120179201 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b5 : Clear 22 4638833115137 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b6 : Clear 22 5566546051073 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b7 : Clear 22 6494258987009 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b8 : Clear 22 7421971922945 452984832 2048 :=
  scan_sound (by decide +kernel)

private theorem screen22b9 : Clear 22 8349684858881 452984832 986 :=
  scan_sound (by decide +kernel)

private theorem group22_0_4096 : Clear 22 268435457 452984832 4096 :=
  @combine 22 268435457 452984832 2048 2048 screen22b0 screen22b1

private theorem group22_6144_4096 : Clear 22 2783407243265 452984832 4096 :=
  @combine 22 2783407243265 452984832 2048 2048 screen22b3 screen22b4

private theorem group22_4096_6144 : Clear 22 1855694307329 452984832 6144 :=
  @combine 22 1855694307329 452984832 2048 4096 screen22b2 group22_6144_4096

private theorem group22_0_10240 : Clear 22 268435457 452984832 10240 :=
  @combine 22 268435457 452984832 4096 6144 group22_0_4096 group22_4096_6144

private theorem group22_10240_4096 : Clear 22 4638833115137 452984832 4096 :=
  @combine 22 4638833115137 452984832 2048 2048 screen22b5 screen22b6

private theorem group22_16384_3034 : Clear 22 7421971922945 452984832 3034 :=
  @combine 22 7421971922945 452984832 2048 986 screen22b8 screen22b9

private theorem group22_14336_5082 : Clear 22 6494258987009 452984832 5082 :=
  @combine 22 6494258987009 452984832 2048 3034 screen22b7 group22_16384_3034

private theorem group22_10240_9178 : Clear 22 4638833115137 452984832 9178 :=
  @combine 22 4638833115137 452984832 4096 5082 group22_10240_4096 group22_14336_5082

private theorem group22_0_19418 : Clear 22 268435457 452984832 19418 :=
  @combine 22 268435457 452984832 10240 9178 group22_0_10240 group22_10240_9178

private theorem level22 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(22+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^22)+1 :=
  @level_sound 22 (2^43) 27 16 19418 (by decide) (by decide +kernel) (by decide) group22_0_19418 k q size form pr shift

private theorem screen23b0 : Clear 23 268435457 905969664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen23b1 : Clear 23 1855694307329 905969664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen23b2 : Clear 23 3711120179201 905969664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen23b3 : Clear 23 5566546051073 905969664 2048 :=
  scan_sound (by decide +kernel)

private theorem screen23b4 : Clear 23 7421971922945 905969664 1517 :=
  scan_sound (by decide +kernel)

private theorem group23_0_4096 : Clear 23 268435457 905969664 4096 :=
  @combine 23 268435457 905969664 2048 2048 screen23b0 screen23b1

private theorem group23_6144_3565 : Clear 23 5566546051073 905969664 3565 :=
  @combine 23 5566546051073 905969664 2048 1517 screen23b3 screen23b4

private theorem group23_4096_5613 : Clear 23 3711120179201 905969664 5613 :=
  @combine 23 3711120179201 905969664 2048 3565 screen23b2 group23_6144_3565

private theorem group23_0_9709 : Clear 23 268435457 905969664 9709 :=
  @combine 23 268435457 905969664 4096 5613 group23_0_4096 group23_4096_5613

private theorem level23 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(23+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^23)+1 :=
  @level_sound 23 (2^43) 27 8 9709 (by decide) (by decide +kernel) (by decide) group23_0_9709 k q size form pr shift

private theorem screen24b0 : Clear 24 268435457 1811939328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen24b1 : Clear 24 3711120179201 1811939328 2048 :=
  scan_sound (by decide +kernel)

private theorem screen24b2 : Clear 24 7421971922945 1811939328 759 :=
  scan_sound (by decide +kernel)

private theorem group24_2048_2807 : Clear 24 3711120179201 1811939328 2807 :=
  @combine 24 3711120179201 1811939328 2048 759 screen24b1 screen24b2

private theorem group24_0_4855 : Clear 24 268435457 1811939328 4855 :=
  @combine 24 268435457 1811939328 2048 2807 screen24b0 group24_2048_2807

private theorem level24 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(24+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^24)+1 :=
  @level_sound 24 (2^43) 27 4 4855 (by decide) (by decide +kernel) (by decide) group24_0_4855 k q size form pr shift

private theorem screen25b0 : Clear 25 268435457 3623878656 2048 :=
  scan_sound (by decide +kernel)

private theorem screen25b1 : Clear 25 7421971922945 3623878656 380 :=
  scan_sound (by decide +kernel)

private theorem group25_0_2428 : Clear 25 268435457 3623878656 2428 :=
  @combine 25 268435457 3623878656 2048 380 screen25b0 screen25b1

private theorem level25 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(25+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^25)+1 :=
  @level_sound 25 (2^43) 27 2 2428 (by decide) (by decide +kernel) (by decide) group25_0_2428 k q size form pr shift

private theorem screen26b0 : Clear 26 268435457 7247757312 1214 :=
  scan_sound (by decide +kernel)

private theorem level26 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(26+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^26)+1 :=
  @level_sound 26 (2^43) 27 1 1214 (by decide) (by decide +kernel) (by decide) screen26b0 k q size form pr shift

private theorem screen27b0 : Clear 27 7516192769 14495514624 607 :=
  scan_sound (by decide +kernel)

private theorem level27 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(27+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^27)+1 :=
  @level_sound 27 (2^43) 27 14 607 (by decide) (by decide +kernel) (by decide) screen27b0 k q size form pr shift

private theorem screen28b0 : Clear 28 7516192769 28991029248 304 :=
  scan_sound (by decide +kernel)

private theorem level28 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(28+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^28)+1 :=
  @level_sound 28 (2^43) 27 7 304 (by decide) (by decide +kernel) (by decide) screen28b0 k q size form pr shift

private theorem screen29b0 : Clear 29 36507222017 57982058496 152 :=
  scan_sound (by decide +kernel)

private theorem level29 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(29+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^29)+1 :=
  @level_sound 29 (2^43) 27 17 152 (by decide) (by decide +kernel) (by decide) screen29b0 k q size form pr shift

private theorem screen30b0 : Clear 30 94489280513 115964116992 76 :=
  scan_sound (by decide +kernel)

private theorem level30 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(30+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^30)+1 :=
  @level_sound 30 (2^43) 27 22 76 (by decide) (by decide +kernel) (by decide) screen30b0 k q size form pr shift

private theorem screen31b0 : Clear 31 94489280513 231928233984 38 :=
  scan_sound (by decide +kernel)

private theorem level31 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(31+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^31)+1 :=
  @level_sound 31 (2^43) 27 11 38 (by decide) (by decide +kernel) (by decide) screen31b0 k q size form pr shift

private theorem screen32b0 : Clear 32 326417514497 463856467968 19 :=
  scan_sound (by decide +kernel)

private theorem level32 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(32+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^32)+1 :=
  @level_sound 32 (2^43) 27 19 19 (by decide) (by decide +kernel) (by decide) screen32b0 k q size form pr shift

private theorem screen33b0 : Clear 33 790273982465 927712935936 9 :=
  scan_sound (by decide +kernel)

private theorem level33 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(33+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^33)+1 :=
  @level_sound 33 (2^43) 27 23 9 (by decide) (by decide +kernel) (by decide) screen33b0 k q size form pr shift

private theorem screen34b0 : Clear 34 1717986918401 1855425871872 4 :=
  scan_sound (by decide +kernel)

private theorem level34 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(34+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^34)+1 :=
  @level_sound 34 (2^43) 27 25 4 (by decide) (by decide +kernel) (by decide) screen34b0 k q size form pr shift

private theorem screen35b0 : Clear 35 3573412790273 3710851743744 2 :=
  scan_sound (by decide +kernel)

private theorem level35 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(35+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^35)+1 :=
  @level_sound 35 (2^43) 27 26 2 (by decide) (by decide +kernel) (by decide) screen35b0 k q size form pr shift

private theorem screen36b0 : Clear 36 3573412790273 7421703487488 1 :=
  scan_sound (by decide +kernel)

private theorem level36 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(36+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^36)+1 :=
  @level_sound 36 (2^43) 27 13 1 (by decide) (by decide +kernel) (by decide) screen36b0 k q size form pr shift

private theorem level37 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(37+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^37)+1 :=
  @level_sound 37 (2^43) 27 20 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

private theorem level38 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(38+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^38)+1 :=
  @level_sound 38 (2^43) 27 10 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

private theorem level39 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(39+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^39)+1 :=
  @level_sound 39 (2^43) 27 5 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

private theorem level40 {q k : ℕ} (size : q≤2^43) (form : q=k*2^(40+2)+1)
    (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^40)+1 :=
  @level_sound 40 (2^43) 27 16 0 (by decide) (by decide +kernel) (by decide) (scan_sound (by decide +kernel)) k q size form pr shift

theorem no_divisor {t k q : ℕ} (low : 20≤t) (size : q≤2^43)
    (form : q=k*2^(t+2)+1) (pr : q.Prime) (shift : 27∣q+1) : ¬q∣2^(2^t)+1 := by
  have kp : 0<k := by
    by_contra! neg
    have zero : k=0 := by omega
    rw [zero,Nat.zero_mul,Nat.zero_add] at form
    exact pr.ne_one form
  have hi : t≤40 := by
    by_contra! above
    have lowerPower := Nat.pow_le_pow_right (n:=2) (by decide) (show 43≤t+2 by omega)
    have large := Nat.le_mul_of_pos_left (2^(t+2)) kp
    omega
  interval_cases t
  · exact level20 size form pr shift
  · exact level21 size form pr shift
  · exact level22 size form pr shift
  · exact level23 size form pr shift
  · exact level24 size form pr shift
  · exact level25 size form pr shift
  · exact level26 size form pr shift
  · exact level27 size form pr shift
  · exact level28 size form pr shift
  · exact level29 size form pr shift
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
end OMA.FermatBudgetScreen.DayFermatBound43From20
#print axioms OMA.FermatBudgetScreen.DayFermatBound43From20.no_divisor
