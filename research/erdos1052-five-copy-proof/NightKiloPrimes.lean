import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Lucas certificates for the large primes in the 801–1000 divisor paths. -/
namespace OMA.KiloCounts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
theorem pr_2037209 : Nat.Prime 2037209 := by
  refine lucas_primality 2037209 (3 : ZMod 2037209) ?_ (fun q hq hd => ?_)
  · rw [show 2037209-1=2037208 by norm_num]
    reduce_mod_char
  · have e : 2037209-1 = [2^3, 41^1, 6211^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2037209-1)/2=1018604 by norm_num]
      have value : (3:ZMod 2037209)^1018604=((2037208:ℕ):ZMod 2037209) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2037209-1)/41=49688 by norm_num]
      have value : (3:ZMod 2037209)^49688=((1550548:ℕ):ZMod 2037209) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2037209-1)/6211=328 by norm_num]
      have value : (3:ZMod 2037209)^328=((318838:ℕ):ZMod 2037209) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2484731 : Nat.Prime 2484731 := by
  refine lucas_primality 2484731 (6 : ZMod 2484731) ?_ (fun q hq hd => ?_)
  · rw [show 2484731-1=2484730 by norm_num]
    reduce_mod_char
  · have e : 2484731-1 = [2^1, 5^1, 248473^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/2=1242365 by norm_num]
      have value : (6:ZMod 2484731)^1242365=((2484730:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/5=496946 by norm_num]
      have value : (6:ZMod 2484731)^496946=((1478931:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/248473=10 by norm_num]
      have value : (6:ZMod 2484731)^10=((832632:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2701847 : Nat.Prime 2701847 := by
  refine lucas_primality 2701847 (7 : ZMod 2701847) ?_ (fun q hq hd => ?_)
  · rw [show 2701847-1=2701846 by norm_num]
    reduce_mod_char
  · have e : 2701847-1 = [2^1, 7^1, 59^1, 3271^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/2=1350923 by norm_num]
      have value : (7:ZMod 2701847)^1350923=((2701846:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/7=385978 by norm_num]
      have value : (7:ZMod 2701847)^385978=((2313397:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/59=45794 by norm_num]
      have value : (7:ZMod 2701847)^45794=((1118838:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/3271=826 by norm_num]
      have value : (7:ZMod 2701847)^826=((593533:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2916611 : Nat.Prime 2916611 := by
  refine lucas_primality 2916611 (2 : ZMod 2916611) ?_ (fun q hq hd => ?_)
  · rw [show 2916611-1=2916610 by norm_num]
    reduce_mod_char
  · have e : 2916611-1 = [2^1, 5^1, 291661^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/2=1458305 by norm_num]
      have value : (2:ZMod 2916611)^1458305=((2916610:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/5=583322 by norm_num]
      have value : (2:ZMod 2916611)^583322=((356823:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/291661=10 by norm_num]
      have value : (2:ZMod 2916611)^10=((1024:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4126301 : Nat.Prime 4126301 := by
  refine lucas_primality 4126301 (2 : ZMod 4126301) ?_ (fun q hq hd => ?_)
  · rw [show 4126301-1=4126300 by norm_num]
    reduce_mod_char
  · have e : 4126301-1 = [2^2, 5^2, 41263^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4126301-1)/2=2063150 by norm_num]
      have value : (2:ZMod 4126301)^2063150=((4126300:ℕ):ZMod 4126301) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4126301-1)/5=825260 by norm_num]
      have value : (2:ZMod 4126301)^825260=((1985164:ℕ):ZMod 4126301) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4126301-1)/41263=100 by norm_num]
      have value : (2:ZMod 4126301)^100=((1504721:ℕ):ZMod 4126301) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4969463 : Nat.Prime 4969463 := by
  refine lucas_primality 4969463 (5 : ZMod 4969463) ?_ (fun q hq hd => ?_)
  · rw [show 4969463-1=4969462 by norm_num]
    reduce_mod_char
  · have e : 4969463-1 = [2^1, 2484731^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4969463-1)/2=2484731 by norm_num]
      have value : (5:ZMod 4969463)^2484731=((4969462:ℕ):ZMod 4969463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2484731).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4969463-1)/2484731=2 by norm_num]
      have value : (5:ZMod 4969463)^2=((25:ℕ):ZMod 4969463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6256741 : Nat.Prime 6256741 := by
  refine lucas_primality 6256741 (2 : ZMod 6256741) ?_ (fun q hq hd => ?_)
  · rw [show 6256741-1=6256740 by norm_num]
    reduce_mod_char
  · have e : 6256741-1 = [2^2, 3^1, 5^1, 7^1, 14897^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/2=3128370 by norm_num]
      have value : (2:ZMod 6256741)^3128370=((6256740:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/3=2085580 by norm_num]
      have value : (2:ZMod 6256741)^2085580=((3100209:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/5=1251348 by norm_num]
      have value : (2:ZMod 6256741)^1251348=((4391733:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/7=893820 by norm_num]
      have value : (2:ZMod 6256741)^893820=((3908256:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/14897=420 by norm_num]
      have value : (2:ZMod 6256741)^420=((883705:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6677261 : Nat.Prime 6677261 := by
  refine lucas_primality 6677261 (2 : ZMod 6677261) ?_ (fun q hq hd => ?_)
  · rw [show 6677261-1=6677260 by norm_num]
    reduce_mod_char
  · have e : 6677261-1 = [2^2, 5^1, 17^1, 41^1, 479^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6677261-1)/2=3338630 by norm_num]
      have value : (2:ZMod 6677261)^3338630=((6677260:ℕ):ZMod 6677261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6677261-1)/5=1335452 by norm_num]
      have value : (2:ZMod 6677261)^1335452=((981753:ℕ):ZMod 6677261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6677261-1)/17=392780 by norm_num]
      have value : (2:ZMod 6677261)^392780=((4541587:ℕ):ZMod 6677261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6677261-1)/41=162860 by norm_num]
      have value : (2:ZMod 6677261)^162860=((4924278:ℕ):ZMod 6677261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6677261-1)/479=13940 by norm_num]
      have value : (2:ZMod 6677261)^13940=((3945629:ℕ):ZMod 6677261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8110103 : Nat.Prime 8110103 := by
  refine lucas_primality 8110103 (5 : ZMod 8110103) ?_ (fun q hq hd => ?_)
  · rw [show 8110103-1=8110102 by norm_num]
    reduce_mod_char
  · have e : 8110103-1 = [2^1, 7^1, 11^1, 13^1, 4051^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/2=4055051 by norm_num]
      have value : (5:ZMod 8110103)^4055051=((8110102:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/7=1158586 by norm_num]
      have value : (5:ZMod 8110103)^1158586=((3616610:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/11=737282 by norm_num]
      have value : (5:ZMod 8110103)^737282=((5242689:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/13=623854 by norm_num]
      have value : (5:ZMod 8110103)^623854=((3323432:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/4051=2002 by norm_num]
      have value : (5:ZMod 8110103)^2002=((91406:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8919979 : Nat.Prime 8919979 := by
  refine lucas_primality 8919979 (2 : ZMod 8919979) ?_ (fun q hq hd => ?_)
  · rw [show 8919979-1=8919978 by norm_num]
    reduce_mod_char
  · have e : 8919979-1 = [2^1, 3^1, 67^1, 22189^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8919979-1)/2=4459989 by norm_num]
      have value : (2:ZMod 8919979)^4459989=((8919978:ℕ):ZMod 8919979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8919979-1)/3=2973326 by norm_num]
      have value : (2:ZMod 8919979)^2973326=((2535120:ℕ):ZMod 8919979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8919979-1)/67=133134 by norm_num]
      have value : (2:ZMod 8919979)^133134=((7353475:ℕ):ZMod 8919979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8919979-1)/22189=402 by norm_num]
      have value : (2:ZMod 8919979)^402=((3922518:ℕ):ZMod 8919979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9938927 : Nat.Prime 9938927 := by
  refine lucas_primality 9938927 (5 : ZMod 9938927) ?_ (fun q hq hd => ?_)
  · rw [show 9938927-1=9938926 by norm_num]
    reduce_mod_char
  · have e : 9938927-1 = [2^1, 4969463^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9938927-1)/2=4969463 by norm_num]
      have value : (5:ZMod 9938927)^4969463=((9938926:ℕ):ZMod 9938927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4969463).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9938927-1)/4969463=2 by norm_num]
      have value : (5:ZMod 9938927)^2=((25:ℕ):ZMod 9938927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13902169 : Nat.Prime 13902169 := by
  refine lucas_primality 13902169 (11 : ZMod 13902169) ?_ (fun q hq hd => ?_)
  · rw [show 13902169-1=13902168 by norm_num]
    reduce_mod_char
  · have e : 13902169-1 = [2^3, 3^1, 7^1, 83^1, 997^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/2=6951084 by norm_num]
      have value : (11:ZMod 13902169)^6951084=((13902168:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/3=4634056 by norm_num]
      have value : (11:ZMod 13902169)^4634056=((1119481:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/7=1986024 by norm_num]
      have value : (11:ZMod 13902169)^1986024=((3939975:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/83=167496 by norm_num]
      have value : (11:ZMod 13902169)^167496=((13156003:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/997=13944 by norm_num]
      have value : (11:ZMod 13902169)^13944=((12061926:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14258753 : Nat.Prime 14258753 := by
  refine lucas_primality 14258753 (3 : ZMod 14258753) ?_ (fun q hq hd => ?_)
  · rw [show 14258753-1=14258752 by norm_num]
    reduce_mod_char
  · have e : 14258753-1 = [2^6, 222793^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14258753-1)/2=7129376 by norm_num]
      have value : (3:ZMod 14258753)^7129376=((14258752:ℕ):ZMod 14258753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14258753-1)/222793=64 by norm_num]
      have value : (3:ZMod 14258753)^64=((1131789:ℕ):ZMod 14258753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14497913 : Nat.Prime 14497913 := by
  refine lucas_primality 14497913 (3 : ZMod 14497913) ?_ (fun q hq hd => ?_)
  · rw [show 14497913-1=14497912 by norm_num]
    reduce_mod_char
  · have e : 14497913-1 = [2^3, 11^1, 13^1, 19^1, 23^1, 29^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/2=7248956 by norm_num]
      have value : (3:ZMod 14497913)^7248956=((14497912:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/11=1317992 by norm_num]
      have value : (3:ZMod 14497913)^1317992=((11276782:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/13=1115224 by norm_num]
      have value : (3:ZMod 14497913)^1115224=((4465577:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/19=763048 by norm_num]
      have value : (3:ZMod 14497913)^763048=((7237639:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/23=630344 by norm_num]
      have value : (3:ZMod 14497913)^630344=((6391307:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/29=499928 by norm_num]
      have value : (3:ZMod 14497913)^499928=((13918889:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_18595979 : Nat.Prime 18595979 := by
  refine lucas_primality 18595979 (2 : ZMod 18595979) ?_ (fun q hq hd => ?_)
  · rw [show 18595979-1=18595978 by norm_num]
    reduce_mod_char
  · have e : 18595979-1 = [2^1, 37^1, 251297^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/2=9297989 by norm_num]
      have value : (2:ZMod 18595979)^9297989=((18595978:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/37=502594 by norm_num]
      have value : (2:ZMod 18595979)^502594=((17887723:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/251297=74 by norm_num]
      have value : (2:ZMod 18595979)^74=((16300225:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_20323049 : Nat.Prime 20323049 := by
  refine lucas_primality 20323049 (6 : ZMod 20323049) ?_ (fun q hq hd => ?_)
  · rw [show 20323049-1=20323048 by norm_num]
    reduce_mod_char
  · have e : 20323049-1 = [2^3, 83^1, 127^1, 241^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/2=10161524 by norm_num]
      have value : (6:ZMod 20323049)^10161524=((20323048:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/83=244856 by norm_num]
      have value : (6:ZMod 20323049)^244856=((779779:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/127=160024 by norm_num]
      have value : (6:ZMod 20323049)^160024=((11464136:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/241=84328 by norm_num]
      have value : (6:ZMod 20323049)^84328=((296014:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_23038079 : Nat.Prime 23038079 := by
  refine lucas_primality 23038079 (7 : ZMod 23038079) ?_ (fun q hq hd => ?_)
  · rw [show 23038079-1=23038078 by norm_num]
    reduce_mod_char
  · have e : 23038079-1 = [2^1, 7^1, 607^1, 2711^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/2=11519039 by norm_num]
      have value : (7:ZMod 23038079)^11519039=((23038078:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/7=3291154 by norm_num]
      have value : (7:ZMod 23038079)^3291154=((3716994:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/607=37954 by norm_num]
      have value : (7:ZMod 23038079)^37954=((15740770:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/2711=8498 by norm_num]
      have value : (7:ZMod 23038079)^8498=((17576812:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_24300113 : Nat.Prime 24300113 := by
  refine lucas_primality 24300113 (3 : ZMod 24300113) ?_ (fun q hq hd => ?_)
  · rw [show 24300113-1=24300112 by norm_num]
    reduce_mod_char
  · have e : 24300113-1 = [2^4, 149^1, 10193^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/2=12150056 by norm_num]
      have value : (3:ZMod 24300113)^12150056=((24300112:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/149=163088 by norm_num]
      have value : (3:ZMod 24300113)^163088=((7388494:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/10193=2384 by norm_num]
      have value : (3:ZMod 24300113)^2384=((7167160:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_25094423 : Nat.Prime 25094423 := by
  refine lucas_primality 25094423 (5 : ZMod 25094423) ?_ (fun q hq hd => ?_)
  · rw [show 25094423-1=25094422 by norm_num]
    reduce_mod_char
  · have e : 25094423-1 = [2^1, 167^1, 75133^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/2=12547211 by norm_num]
      have value : (5:ZMod 25094423)^12547211=((25094422:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/167=150266 by norm_num]
      have value : (5:ZMod 25094423)^150266=((3860697:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/75133=334 by norm_num]
      have value : (5:ZMod 25094423)^334=((672909:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_68757487 : Nat.Prime 68757487 := by
  refine lucas_primality 68757487 (5 : ZMod 68757487) ?_ (fun q hq hd => ?_)
  · rw [show 68757487-1=68757486 by norm_num]
    reduce_mod_char
  · have e : 68757487-1 = [2^1, 3^1, 7^2, 17^1, 13757^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/2=34378743 by norm_num]
      have value : (5:ZMod 68757487)^34378743=((68757486:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/3=22919162 by norm_num]
      have value : (5:ZMod 68757487)^22919162=((19938992:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/7=9822498 by norm_num]
      have value : (5:ZMod 68757487)^9822498=((45543273:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/17=4044558 by norm_num]
      have value : (5:ZMod 68757487)^4044558=((9500550:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/13757=4998 by norm_num]
      have value : (5:ZMod 68757487)^4998=((52082184:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_70248023 : Nat.Prime 70248023 := by
  refine lucas_primality 70248023 (10 : ZMod 70248023) ?_ (fun q hq hd => ?_)
  · rw [show 70248023-1=70248022 by norm_num]
    reduce_mod_char
  · have e : 70248023-1 = [2^1, 13^1, 2701847^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/2=35124011 by norm_num]
      have value : (10:ZMod 70248023)^35124011=((70248022:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/13=5403694 by norm_num]
      have value : (10:ZMod 70248023)^5403694=((54272349:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2701847).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/2701847=26 by norm_num]
      have value : (10:ZMod 70248023)^26=((28210156:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_72729463 : Nat.Prime 72729463 := by
  refine lucas_primality 72729463 (5 : ZMod 72729463) ?_ (fun q hq hd => ?_)
  · rw [show 72729463-1=72729462 by norm_num]
    reduce_mod_char
  · have e : 72729463-1 = [2^1, 3^1, 13^1, 53^1, 73^1, 241^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/2=36364731 by norm_num]
      have value : (5:ZMod 72729463)^36364731=((72729462:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/3=24243154 by norm_num]
      have value : (5:ZMod 72729463)^24243154=((7859986:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/13=5594574 by norm_num]
      have value : (5:ZMod 72729463)^5594574=((21731216:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/53=1372254 by norm_num]
      have value : (5:ZMod 72729463)^1372254=((57514033:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/73=996294 by norm_num]
      have value : (5:ZMod 72729463)^996294=((39009131:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/241=301782 by norm_num]
      have value : (5:ZMod 72729463)^301782=((34830550:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_75006769 : Nat.Prime 75006769 := by
  refine lucas_primality 75006769 (7 : ZMod 75006769) ?_ (fun q hq hd => ?_)
  · rw [show 75006769-1=75006768 by norm_num]
    reduce_mod_char
  · have e : 75006769-1 = [2^4, 3^1, 67^1, 83^1, 281^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/2=37503384 by norm_num]
      have value : (7:ZMod 75006769)^37503384=((75006768:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/3=25002256 by norm_num]
      have value : (7:ZMod 75006769)^25002256=((69790191:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/67=1119504 by norm_num]
      have value : (7:ZMod 75006769)^1119504=((20177642:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/83=903696 by norm_num]
      have value : (7:ZMod 75006769)^903696=((66754640:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/281=266928 by norm_num]
      have value : (7:ZMod 75006769)^266928=((3765866:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_89199791 : Nat.Prime 89199791 := by
  refine lucas_primality 89199791 (7 : ZMod 89199791) ?_ (fun q hq hd => ?_)
  · rw [show 89199791-1=89199790 by norm_num]
    reduce_mod_char
  · have e : 89199791-1 = [2^1, 5^1, 8919979^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (89199791-1)/2=44599895 by norm_num]
      have value : (7:ZMod 89199791)^44599895=((89199790:ℕ):ZMod 89199791) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (89199791-1)/5=17839958 by norm_num]
      have value : (7:ZMod 89199791)^17839958=((637843:ℕ):ZMod 89199791) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8919979).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (89199791-1)/8919979=10 by norm_num]
      have value : (7:ZMod 89199791)^10=((14875876:ℕ):ZMod 89199791) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_100377691 : Nat.Prime 100377691 := by
  refine lucas_primality 100377691 (13 : ZMod 100377691) ?_ (fun q hq hd => ?_)
  · rw [show 100377691-1=100377690 by norm_num]
    reduce_mod_char
  · have e : 100377691-1 = [2^1, 3^1, 5^1, 7^1, 17^1, 31^1, 907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/2=50188845 by norm_num]
      have value : (13:ZMod 100377691)^50188845=((100377690:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/3=33459230 by norm_num]
      have value : (13:ZMod 100377691)^33459230=((4620544:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/5=20075538 by norm_num]
      have value : (13:ZMod 100377691)^20075538=((78450084:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/7=14339670 by norm_num]
      have value : (13:ZMod 100377691)^14339670=((44032920:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/17=5904570 by norm_num]
      have value : (13:ZMod 100377691)^5904570=((14893370:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/31=3237990 by norm_num]
      have value : (13:ZMod 100377691)^3237990=((59453606:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/907=110670 by norm_num]
      have value : (13:ZMod 100377691)^110670=((71317838:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_123789031 : Nat.Prime 123789031 := by
  refine lucas_primality 123789031 (6 : ZMod 123789031) ?_ (fun q hq hd => ?_)
  · rw [show 123789031-1=123789030 by norm_num]
    reduce_mod_char
  · have e : 123789031-1 = [2^1, 3^1, 5^1, 4126301^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (123789031-1)/2=61894515 by norm_num]
      have value : (6:ZMod 123789031)^61894515=((123789030:ℕ):ZMod 123789031) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (123789031-1)/3=41263010 by norm_num]
      have value : (6:ZMod 123789031)^41263010=((31418073:ℕ):ZMod 123789031) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (123789031-1)/5=24757806 by norm_num]
      have value : (6:ZMod 123789031)^24757806=((29043020:ℕ):ZMod 123789031) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4126301).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (123789031-1)/4126301=30 by norm_num]
      have value : (6:ZMod 123789031)^30=((105286387:ℕ):ZMod 123789031) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_140496047 : Nat.Prime 140496047 := by
  refine lucas_primality 140496047 (5 : ZMod 140496047) ?_ (fun q hq hd => ?_)
  · rw [show 140496047-1=140496046 by norm_num]
    reduce_mod_char
  · have e : 140496047-1 = [2^1, 70248023^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (140496047-1)/2=70248023 by norm_num]
      have value : (5:ZMod 140496047)^70248023=((140496046:ℕ):ZMod 140496047) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_70248023).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (140496047-1)/70248023=2 by norm_num]
      have value : (5:ZMod 140496047)^2=((25:ℕ):ZMod 140496047) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_254267437 : Nat.Prime 254267437 := by
  refine lucas_primality 254267437 (2 : ZMod 254267437) ?_ (fun q hq hd => ?_)
  · rw [show 254267437-1=254267436 by norm_num]
    reduce_mod_char
  · have e : 254267437-1 = [2^2, 3^1, 17^1, 859^1, 1451^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/2=127133718 by norm_num]
      have value : (2:ZMod 254267437)^127133718=((254267436:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/3=84755812 by norm_num]
      have value : (2:ZMod 254267437)^84755812=((211222053:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/17=14956908 by norm_num]
      have value : (2:ZMod 254267437)^14956908=((168221308:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/859=296004 by norm_num]
      have value : (2:ZMod 254267437)^296004=((120439187:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/1451=175236 by norm_num]
      have value : (2:ZMod 254267437)^175236=((103614918:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_359718251 : Nat.Prime 359718251 := by
  refine lucas_primality 359718251 (2 : ZMod 359718251) ?_ (fun q hq hd => ?_)
  · rw [show 359718251-1=359718250 by norm_num]
    reduce_mod_char
  · have e : 359718251-1 = [2^1, 5^3, 263^1, 5471^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/2=179859125 by norm_num]
      have value : (2:ZMod 359718251)^179859125=((359718250:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/5=71943650 by norm_num]
      have value : (2:ZMod 359718251)^71943650=((137803037:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/263=1367750 by norm_num]
      have value : (2:ZMod 359718251)^1367750=((116972522:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/5471=65750 by norm_num]
      have value : (2:ZMod 359718251)^65750=((359704808:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_512582017 : Nat.Prime 512582017 := by
  refine lucas_primality 512582017 (5 : ZMod 512582017) ?_ (fun q hq hd => ?_)
  · rw [show 512582017-1=512582016 by norm_num]
    reduce_mod_char
  · have e : 512582017-1 = [2^7, 3^1, 37^1, 43^1, 839^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/2=256291008 by norm_num]
      have value : (5:ZMod 512582017)^256291008=((512582016:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/3=170860672 by norm_num]
      have value : (5:ZMod 512582017)^170860672=((437402522:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/37=13853568 by norm_num]
      have value : (5:ZMod 512582017)^13853568=((479277399:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/43=11920512 by norm_num]
      have value : (5:ZMod 512582017)^11920512=((125810628:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/839=610944 by norm_num]
      have value : (5:ZMod 512582017)^610944=((113556572:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_649320461 : Nat.Prime 649320461 := by
  refine lucas_primality 649320461 (2 : ZMod 649320461) ?_ (fun q hq hd => ?_)
  · rw [show 649320461-1=649320460 by norm_num]
    reduce_mod_char
  · have e : 649320461-1 = [2^2, 5^1, 463^1, 70121^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (649320461-1)/2=324660230 by norm_num]
      have value : (2:ZMod 649320461)^324660230=((649320460:ℕ):ZMod 649320461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (649320461-1)/5=129864092 by norm_num]
      have value : (2:ZMod 649320461)^129864092=((116923530:ℕ):ZMod 649320461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (649320461-1)/463=1402420 by norm_num]
      have value : (2:ZMod 649320461)^1402420=((128923357:ℕ):ZMod 649320461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (649320461-1)/70121=9260 by norm_num]
      have value : (2:ZMod 649320461)^9260=((181524799:ℕ):ZMod 649320461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1787694661 : Nat.Prime 1787694661 := by
  refine lucas_primality 1787694661 (2 : ZMod 1787694661) ?_ (fun q hq hd => ?_)
  · rw [show 1787694661-1=1787694660 by norm_num]
    reduce_mod_char
  · have e : 1787694661-1 = [2^2, 3^2, 5^1, 821^1, 12097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/2=893847330 by norm_num]
      have value : (2:ZMod 1787694661)^893847330=((1787694660:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/3=595898220 by norm_num]
      have value : (2:ZMod 1787694661)^595898220=((235030009:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/5=357538932 by norm_num]
      have value : (2:ZMod 1787694661)^357538932=((589279442:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/821=2177460 by norm_num]
      have value : (2:ZMod 1787694661)^2177460=((707938839:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/12097=147780 by norm_num]
      have value : (2:ZMod 1787694661)^147780=((1015194004:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2029707821 : Nat.Prime 2029707821 := by
  refine lucas_primality 2029707821 (2 : ZMod 2029707821) ?_ (fun q hq hd => ?_)
  · rw [show 2029707821-1=2029707820 by norm_num]
    reduce_mod_char
  · have e : 2029707821-1 = [2^2, 5^1, 7^1, 14497913^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/2=1014853910 by norm_num]
      have value : (2:ZMod 2029707821)^1014853910=((2029707820:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/5=405941564 by norm_num]
      have value : (2:ZMod 2029707821)^405941564=((975232997:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/7=289958260 by norm_num]
      have value : (2:ZMod 2029707821)^289958260=((1950990034:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14497913).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/14497913=140 by norm_num]
      have value : (2:ZMod 2029707821)^140=((803881339:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2178358967 : Nat.Prime 2178358967 := by
  refine lucas_primality 2178358967 (5 : ZMod 2178358967) ?_ (fun q hq hd => ?_)
  · rw [show 2178358967-1=2178358966 by norm_num]
    reduce_mod_char
  · have e : 2178358967-1 = [2^1, 7^1, 967^1, 160907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2178358967-1)/2=1089179483 by norm_num]
      have value : (5:ZMod 2178358967)^1089179483=((2178358966:ℕ):ZMod 2178358967) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2178358967-1)/7=311194138 by norm_num]
      have value : (5:ZMod 2178358967)^311194138=((791029987:ℕ):ZMod 2178358967) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2178358967-1)/967=2252698 by norm_num]
      have value : (5:ZMod 2178358967)^2252698=((898471770:ℕ):ZMod 2178358967) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2178358967-1)/160907=13538 by norm_num]
      have value : (5:ZMod 2178358967)^13538=((1736230886:ℕ):ZMod 2178358967) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4455371213 : Nat.Prime 4455371213 := by
  refine lucas_primality 4455371213 (2 : ZMod 4455371213) ?_ (fun q hq hd => ?_)
  · rw [show 4455371213-1=4455371212 by norm_num]
    reduce_mod_char
  · have e : 4455371213-1 = [2^2, 31^1, 43^1, 835591^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/2=2227685606 by norm_num]
      have value : (2:ZMod 4455371213)^2227685606=((4455371212:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/31=143721652 by norm_num]
      have value : (2:ZMod 4455371213)^143721652=((219435022:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/43=103613284 by norm_num]
      have value : (2:ZMod 4455371213)^103613284=((545498021:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/835591=5332 by norm_num]
      have value : (2:ZMod 4455371213)^5332=((273367685:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5990268049 : Nat.Prime 5990268049 := by
  refine lucas_primality 5990268049 (7 : ZMod 5990268049) ?_ (fun q hq hd => ?_)
  · rw [show 5990268049-1=5990268048 by norm_num]
    reduce_mod_char
  · have e : 5990268049-1 = [2^4, 3^1, 823^1, 151637^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/2=2995134024 by norm_num]
      have value : (7:ZMod 5990268049)^2995134024=((5990268048:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/3=1996756016 by norm_num]
      have value : (7:ZMod 5990268049)^1996756016=((786091013:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/823=7278576 by norm_num]
      have value : (7:ZMod 5990268049)^7278576=((4127813601:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/151637=39504 by norm_num]
      have value : (7:ZMod 5990268049)^39504=((5513629847:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8910742427 : Nat.Prime 8910742427 := by
  refine lucas_primality 8910742427 (2 : ZMod 8910742427) ?_ (fun q hq hd => ?_)
  · rw [show 8910742427-1=8910742426 by norm_num]
    reduce_mod_char
  · have e : 8910742427-1 = [2^1, 4455371213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8910742427-1)/2=4455371213 by norm_num]
      have value : (2:ZMod 8910742427)^4455371213=((8910742426:ℕ):ZMod 8910742427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4455371213).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8910742427-1)/4455371213=2 by norm_num]
      have value : (2:ZMod 8910742427)^2=((4:ℕ):ZMod 8910742427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10875319561 : Nat.Prime 10875319561 := by
  refine lucas_primality 10875319561 (11 : ZMod 10875319561) ?_ (fun q hq hd => ?_)
  · rw [show 10875319561-1=10875319560 by norm_num]
    reduce_mod_char
  · have e : 10875319561-1 = [2^3, 3^2, 5^1, 7^1, 17^1, 19^1, 31^1, 431^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/2=5437659780 by norm_num]
      have value : (11:ZMod 10875319561)^5437659780=((10875319560:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/3=3625106520 by norm_num]
      have value : (11:ZMod 10875319561)^3625106520=((9332917973:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/5=2175063912 by norm_num]
      have value : (11:ZMod 10875319561)^2175063912=((3658097468:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/7=1553617080 by norm_num]
      have value : (11:ZMod 10875319561)^1553617080=((1652139505:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/17=639724680 by norm_num]
      have value : (11:ZMod 10875319561)^639724680=((7586150049:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/19=572385240 by norm_num]
      have value : (11:ZMod 10875319561)^572385240=((8231861171:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/31=350816760 by norm_num]
      have value : (11:ZMod 10875319561)^350816760=((5893413375:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10875319561-1)/431=25232760 by norm_num]
      have value : (11:ZMod 10875319561)^25232760=((1880160269:ℕ):ZMod 10875319561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11334734869 : Nat.Prime 11334734869 := by
  refine lucas_primality 11334734869 (6 : ZMod 11334734869) ?_ (fun q hq hd => ?_)
  · rw [show 11334734869-1=11334734868 by norm_num]
    reduce_mod_char
  · have e : 11334734869-1 = [2^2, 3^1, 41^1, 23038079^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/2=5667367434 by norm_num]
      have value : (6:ZMod 11334734869)^5667367434=((11334734868:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/3=3778244956 by norm_num]
      have value : (6:ZMod 11334734869)^3778244956=((920704667:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/41=276456948 by norm_num]
      have value : (6:ZMod 11334734869)^276456948=((4411710662:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_23038079).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/23038079=492 by norm_num]
      have value : (6:ZMod 11334734869)^492=((1297916240:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_15860855377 : Nat.Prime 15860855377 := by
  refine lucas_primality 15860855377 (5 : ZMod 15860855377) ?_ (fun q hq hd => ?_)
  · rw [show 15860855377-1=15860855376 by norm_num]
    reduce_mod_char
  · have e : 15860855377-1 = [2^4, 3^3, 31^1, 47^1, 113^1, 223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/2=7930427688 by norm_num]
      have value : (5:ZMod 15860855377)^7930427688=((15860855376:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/3=5286951792 by norm_num]
      have value : (5:ZMod 15860855377)^5286951792=((2117428624:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/31=511640496 by norm_num]
      have value : (5:ZMod 15860855377)^511640496=((3971044906:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/47=337465008 by norm_num]
      have value : (5:ZMod 15860855377)^337465008=((8173191953:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/113=140361552 by norm_num]
      have value : (5:ZMod 15860855377)^140361552=((7581321688:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/223=71124912 by norm_num]
      have value : (5:ZMod 15860855377)^71124912=((14371368230:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_16082236297 : Nat.Prime 16082236297 := by
  refine lucas_primality 16082236297 (5 : ZMod 16082236297) ?_ (fun q hq hd => ?_)
  · rw [show 16082236297-1=16082236296 by norm_num]
    reduce_mod_char
  · have e : 16082236297-1 = [2^3, 3^2, 7^2, 31^1, 147047^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (16082236297-1)/2=8041118148 by norm_num]
      have value : (5:ZMod 16082236297)^8041118148=((16082236296:ℕ):ZMod 16082236297) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (16082236297-1)/3=5360745432 by norm_num]
      have value : (5:ZMod 16082236297)^5360745432=((9598842775:ℕ):ZMod 16082236297) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (16082236297-1)/7=2297462328 by norm_num]
      have value : (5:ZMod 16082236297)^2297462328=((11540714424:ℕ):ZMod 16082236297) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (16082236297-1)/31=518781816 by norm_num]
      have value : (5:ZMod 16082236297)^518781816=((7518753934:ℕ):ZMod 16082236297) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (16082236297-1)/147047=109368 by norm_num]
      have value : (5:ZMod 16082236297)^109368=((12309523146:ℕ):ZMod 16082236297) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_17486154857 : Nat.Prime 17486154857 := by
  refine lucas_primality 17486154857 (3 : ZMod 17486154857) ?_ (fun q hq hd => ?_)
  · rw [show 17486154857-1=17486154856 by norm_num]
    reduce_mod_char
  · have e : 17486154857-1 = [2^3, 47^1, 107^1, 149^1, 2917^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/2=8743077428 by norm_num]
      have value : (3:ZMod 17486154857)^8743077428=((17486154856:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/47=372045848 by norm_num]
      have value : (3:ZMod 17486154857)^372045848=((6416204430:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/107=163422008 by norm_num]
      have value : (3:ZMod 17486154857)^163422008=((6791717397:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/149=117356744 by norm_num]
      have value : (3:ZMod 17486154857)^117356744=((4451138984:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/2917=5994568 by norm_num]
      have value : (3:ZMod 17486154857)^5994568=((3321656614:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_18665304907 : Nat.Prime 18665304907 := by
  refine lucas_primality 18665304907 (7 : ZMod 18665304907) ?_ (fun q hq hd => ?_)
  · rw [show 18665304907-1=18665304906 by norm_num]
    reduce_mod_char
  · have e : 18665304907-1 = [2^1, 3^1, 313^1, 9938927^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/2=9332652453 by norm_num]
      have value : (7:ZMod 18665304907)^9332652453=((18665304906:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/3=6221768302 by norm_num]
      have value : (7:ZMod 18665304907)^6221768302=((6543925514:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/313=59633562 by norm_num]
      have value : (7:ZMod 18665304907)^59633562=((5119078097:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_9938927).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/9938927=1878 by norm_num]
      have value : (7:ZMod 18665304907)^1878=((14205126448:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_31721710753 : Nat.Prime 31721710753 := by
  refine lucas_primality 31721710753 (5 : ZMod 31721710753) ?_ (fun q hq hd => ?_)
  · rw [show 31721710753-1=31721710752 by norm_num]
    reduce_mod_char
  · have e : 31721710753-1 = [2^5, 3^3, 31^1, 47^1, 113^1, 223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/2=15860855376 by norm_num]
      have value : (5:ZMod 31721710753)^15860855376=((31721710752:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/3=10573903584 by norm_num]
      have value : (5:ZMod 31721710753)^10573903584=((8778378275:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/31=1023280992 by norm_num]
      have value : (5:ZMod 31721710753)^1023280992=((24733124263:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/47=674930016 by norm_num]
      have value : (5:ZMod 31721710753)^674930016=((30704902850:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/113=280723104 by norm_num]
      have value : (5:ZMod 31721710753)^280723104=((30972486433:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/223=142249824 by norm_num]
      have value : (5:ZMod 31721710753)^142249824=((25449439885:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_125789584859 : Nat.Prime 125789584859 := by
  refine lucas_primality 125789584859 (2 : ZMod 125789584859) ?_ (fun q hq hd => ?_)
  · rw [show 125789584859-1=125789584858 by norm_num]
    reduce_mod_char
  · have e : 125789584859-1 = [2^1, 7^1, 59^1, 89^1, 1711097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/2=62894792429 by norm_num]
      have value : (2:ZMod 125789584859)^62894792429=((125789584858:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/7=17969940694 by norm_num]
      have value : (2:ZMod 125789584859)^17969940694=((100522761488:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/59=2132026862 by norm_num]
      have value : (2:ZMod 125789584859)^2132026862=((112558085153:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/89=1413366122 by norm_num]
      have value : (2:ZMod 125789584859)^1413366122=((13262115331:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/1711097=73514 by norm_num]
      have value : (2:ZMod 125789584859)^73514=((5544433284:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_225491573521 : Nat.Prime 225491573521 := by
  refine lucas_primality 225491573521 (13 : ZMod 225491573521) ?_ (fun q hq hd => ?_)
  · rw [show 225491573521-1=225491573520 by norm_num]
    reduce_mod_char
  · have e : 225491573521-1 = [2^4, 3^3, 5^1, 2441^1, 42767^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/2=112745786760 by norm_num]
      have value : (13:ZMod 225491573521)^112745786760=((225491573520:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/3=75163857840 by norm_num]
      have value : (13:ZMod 225491573521)^75163857840=((36269478009:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/5=45098314704 by norm_num]
      have value : (13:ZMod 225491573521)^45098314704=((153025726398:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/2441=92376720 by norm_num]
      have value : (13:ZMod 225491573521)^92376720=((61076763625:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/42767=5272560 by norm_num]
      have value : (13:ZMod 225491573521)^5272560=((139337709991:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_251579169719 : Nat.Prime 251579169719 := by
  refine lucas_primality 251579169719 (11 : ZMod 251579169719) ?_ (fun q hq hd => ?_)
  · rw [show 251579169719-1=251579169718 by norm_num]
    reduce_mod_char
  · have e : 251579169719-1 = [2^1, 125789584859^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (251579169719-1)/2=125789584859 by norm_num]
      have value : (11:ZMod 251579169719)^125789584859=((251579169718:ℕ):ZMod 251579169719) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_125789584859).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (251579169719-1)/125789584859=2 by norm_num]
      have value : (11:ZMod 251579169719)^2=((121:ℕ):ZMod 251579169719) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_988430505497 : Nat.Prime 988430505497 := by
  refine lucas_primality 988430505497 (5 : ZMod 988430505497) ?_ (fun q hq hd => ?_)
  · rw [show 988430505497-1=988430505496 by norm_num]
    reduce_mod_char
  · have e : 988430505497-1 = [2^3, 7^1, 19^1, 31^1, 137^1, 218737^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/2=494215252748 by norm_num]
      have value : (5:ZMod 988430505497)^494215252748=((988430505496:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/7=141204357928 by norm_num]
      have value : (5:ZMod 988430505497)^141204357928=((607050816939:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/19=52022658184 by norm_num]
      have value : (5:ZMod 988430505497)^52022658184=((701556133552:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/31=31884855016 by norm_num]
      have value : (5:ZMod 988430505497)^31884855016=((949880990925:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/137=7214821208 by norm_num]
      have value : (5:ZMod 988430505497)^7214821208=((168404418794:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/218737=4518808 by norm_num]
      have value : (5:ZMod 988430505497)^4518808=((5803697866:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1651196096987 : Nat.Prime 1651196096987 := by
  refine lucas_primality 1651196096987 (2 : ZMod 1651196096987) ?_ (fun q hq hd => ?_)
  · rw [show 1651196096987-1=1651196096986 by norm_num]
    reduce_mod_char
  · have e : 1651196096987-1 = [2^1, 379^1, 2178358967^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1651196096987-1)/2=825598048493 by norm_num]
      have value : (2:ZMod 1651196096987)^825598048493=((1651196096986:ℕ):ZMod 1651196096987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1651196096987-1)/379=4356717934 by norm_num]
      have value : (2:ZMod 1651196096987)^4356717934=((656993301490:ℕ):ZMod 1651196096987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2178358967).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1651196096987-1)/2178358967=758 by norm_num]
      have value : (2:ZMod 1651196096987)^758=((911772963310:ℕ):ZMod 1651196096987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1726856982451 : Nat.Prime 1726856982451 := by
  refine lucas_primality 1726856982451 (2 : ZMod 1726856982451) ?_ (fun q hq hd => ?_)
  · rw [show 1726856982451-1=1726856982450 by norm_num]
    reduce_mod_char
  · have e : 1726856982451-1 = [2^1, 3^2, 5^2, 31^1, 123789031^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1726856982451-1)/2=863428491225 by norm_num]
      have value : (2:ZMod 1726856982451)^863428491225=((1726856982450:ℕ):ZMod 1726856982451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1726856982451-1)/3=575618994150 by norm_num]
      have value : (2:ZMod 1726856982451)^575618994150=((686964344815:ℕ):ZMod 1726856982451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1726856982451-1)/5=345371396490 by norm_num]
      have value : (2:ZMod 1726856982451)^345371396490=((1708334007067:ℕ):ZMod 1726856982451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1726856982451-1)/31=55705063950 by norm_num]
      have value : (2:ZMod 1726856982451)^55705063950=((520190944607:ℕ):ZMod 1726856982451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_123789031).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1726856982451-1)/123789031=13950 by norm_num]
      have value : (2:ZMod 1726856982451)^13950=((220023151621:ℕ):ZMod 1726856982451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2502717238097 : Nat.Prime 2502717238097 := by
  refine lucas_primality 2502717238097 (3 : ZMod 2502717238097) ?_ (fun q hq hd => ?_)
  · rw [show 2502717238097-1=2502717238096 by norm_num]
    reduce_mod_char
  · have e : 2502717238097-1 = [2^4, 41^1, 157^1, 24300113^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/2=1251358619048 by norm_num]
      have value : (3:ZMod 2502717238097)^1251358619048=((2502717238096:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/41=61041883856 by norm_num]
      have value : (3:ZMod 2502717238097)^61041883856=((80522713214:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/157=15940874128 by norm_num]
      have value : (3:ZMod 2502717238097)^15940874128=((1294690095836:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_24300113).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/24300113=102992 by norm_num]
      have value : (3:ZMod 2502717238097)^102992=((2054253513511:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7518505459159 : Nat.Prime 7518505459159 := by
  refine lucas_primality 7518505459159 (6 : ZMod 7518505459159) ?_ (fun q hq hd => ?_)
  · rw [show 7518505459159-1=7518505459158 by norm_num]
    reduce_mod_char
  · have e : 7518505459159-1 = [2^1, 3^3, 991^1, 140496047^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/2=3759252729579 by norm_num]
      have value : (6:ZMod 7518505459159)^3759252729579=((7518505459158:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/3=2506168486386 by norm_num]
      have value : (6:ZMod 7518505459159)^2506168486386=((5862764589637:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/991=7586786538 by norm_num]
      have value : (6:ZMod 7518505459159)^7586786538=((6102395780132:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_140496047).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/140496047=53514 by norm_num]
      have value : (6:ZMod 7518505459159)^53514=((5169363441868:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10867807799213 : Nat.Prime 10867807799213 := by
  refine lucas_primality 10867807799213 (2 : ZMod 10867807799213) ?_ (fun q hq hd => ?_)
  · rw [show 10867807799213-1=10867807799212 by norm_num]
    reduce_mod_char
  · have e : 10867807799213-1 = [2^2, 7^1, 13^1, 83^1, 359718251^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/2=5433903899606 by norm_num]
      have value : (2:ZMod 10867807799213)^5433903899606=((10867807799212:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/7=1552543971316 by norm_num]
      have value : (2:ZMod 10867807799213)^1552543971316=((1923865733676:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/13=835985215324 by norm_num]
      have value : (2:ZMod 10867807799213)^835985215324=((205934722877:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/83=130937443364 by norm_num]
      have value : (2:ZMod 10867807799213)^130937443364=((3074037913363:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_359718251).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/359718251=30212 by norm_num]
      have value : (2:ZMod 10867807799213)^30212=((1012557671239:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11833795394797 : Nat.Prime 11833795394797 := by
  refine lucas_primality 11833795394797 (2 : ZMod 11833795394797) ?_ (fun q hq hd => ?_)
  · rw [show 11833795394797-1=11833795394796 by norm_num]
    reduce_mod_char
  · have e : 11833795394797-1 = [2^2, 3^1, 23^1, 31^1, 97^1, 14258753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/2=5916897697398 by norm_num]
      have value : (2:ZMod 11833795394797)^5916897697398=((11833795394796:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/3=3944598464932 by norm_num]
      have value : (2:ZMod 11833795394797)^3944598464932=((10682752129026:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/23=514512843252 by norm_num]
      have value : (2:ZMod 11833795394797)^514512843252=((8562951035788:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/31=381735335316 by norm_num]
      have value : (2:ZMod 11833795394797)^381735335316=((11321895605408:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/97=121997890668 by norm_num]
      have value : (2:ZMod 11833795394797)^121997890668=((8973366816926:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14258753).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/14258753=829932 by norm_num]
      have value : (2:ZMod 11833795394797)^829932=((6456088428052:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_24175997754313 : Nat.Prime 24175997754313 := by
  refine lucas_primality 24175997754313 (7 : ZMod 24175997754313) ?_ (fun q hq hd => ?_)
  · rw [show 24175997754313-1=24175997754312 by norm_num]
    reduce_mod_char
  · have e : 24175997754313-1 = [2^3, 3^1, 23^1, 491^1, 89199791^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24175997754313-1)/2=12087998877156 by norm_num]
      have value : (7:ZMod 24175997754313)^12087998877156=((24175997754312:ℕ):ZMod 24175997754313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24175997754313-1)/3=8058665918104 by norm_num]
      have value : (7:ZMod 24175997754313)^8058665918104=((23901514270329:ℕ):ZMod 24175997754313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24175997754313-1)/23=1051130337144 by norm_num]
      have value : (7:ZMod 24175997754313)^1051130337144=((1420065583928:ℕ):ZMod 24175997754313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24175997754313-1)/491=49238284632 by norm_num]
      have value : (7:ZMod 24175997754313)^49238284632=((5140441847688:ℕ):ZMod 24175997754313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_89199791).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24175997754313-1)/89199791=271032 by norm_num]
      have value : (7:ZMod 24175997754313)^271032=((23948314577475:ℕ):ZMod 24175997754313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_71002772368783 : Nat.Prime 71002772368783 := by
  refine lucas_primality 71002772368783 (3 : ZMod 71002772368783) ?_ (fun q hq hd => ?_)
  · rw [show 71002772368783-1=71002772368782 by norm_num]
    reduce_mod_char
  · have e : 71002772368783-1 = [2^1, 3^1, 11833795394797^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/2=35501386184391 by norm_num]
      have value : (3:ZMod 71002772368783)^35501386184391=((71002772368782:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/3=23667590789594 by norm_num]
      have value : (3:ZMod 71002772368783)^23667590789594=((38069556520403:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11833795394797).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/11833795394797=6 by norm_num]
      have value : (3:ZMod 71002772368783)^6=((729:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_101261676940429 : Nat.Prime 101261676940429 := by
  refine lucas_primality 101261676940429 (7 : ZMod 101261676940429) ?_ (fun q hq hd => ?_)
  · rw [show 101261676940429-1=101261676940428 by norm_num]
    reduce_mod_char
  · have e : 101261676940429-1 = [2^2, 3^1, 947^1, 8910742427^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/2=50630838470214 by norm_num]
      have value : (7:ZMod 101261676940429)^50630838470214=((101261676940428:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/3=33753892313476 by norm_num]
      have value : (7:ZMod 101261676940429)^33753892313476=((53781058953362:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/947=106928909124 by norm_num]
      have value : (7:ZMod 101261676940429)^106928909124=((11923305193456:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8910742427).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/8910742427=11364 by norm_num]
      have value : (7:ZMod 101261676940429)^11364=((90613725557919:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_282563002779539 : Nat.Prime 282563002779539 := by
  refine lucas_primality 282563002779539 (2 : ZMod 282563002779539) ?_ (fun q hq hd => ?_)
  · rw [show 282563002779539-1=282563002779538 by norm_num]
    reduce_mod_char
  · have e : 282563002779539-1 = [2^1, 13^1, 10867807799213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/2=141281501389769 by norm_num]
      have value : (2:ZMod 282563002779539)^141281501389769=((282563002779538:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/13=21735615598426 by norm_num]
      have value : (2:ZMod 282563002779539)^21735615598426=((260593270709779:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_10867807799213).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/10867807799213=26 by norm_num]
      have value : (2:ZMod 282563002779539)^26=((67108864:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_710027723687831 : Nat.Prime 710027723687831 := by
  refine lucas_primality 710027723687831 (19 : ZMod 710027723687831) ?_ (fun q hq hd => ?_)
  · rw [show 710027723687831-1=710027723687830 by norm_num]
    reduce_mod_char
  · have e : 710027723687831-1 = [2^1, 5^1, 71002772368783^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/2=355013861843915 by norm_num]
      have value : (19:ZMod 710027723687831)^355013861843915=((710027723687830:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/5=142005544737566 by norm_num]
      have value : (19:ZMod 710027723687831)^142005544737566=((112595482395476:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_71002772368783).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/71002772368783=10 by norm_num]
      have value : (19:ZMod 710027723687831)^10=((6131066257801:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1885986534852911 : Nat.Prime 1885986534852911 := by
  refine lucas_primality 1885986534852911 (17 : ZMod 1885986534852911) ?_ (fun q hq hd => ?_)
  · rw [show 1885986534852911-1=1885986534852910 by norm_num]
    reduce_mod_char
  · have e : 1885986534852911-1 = [2^1, 5^1, 7^1, 2377^1, 11334734869^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/2=942993267426455 by norm_num]
      have value : (17:ZMod 1885986534852911)^942993267426455=((1885986534852910:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/5=377197306970582 by norm_num]
      have value : (17:ZMod 1885986534852911)^377197306970582=((837593386184058:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/7=269426647836130 by norm_num]
      have value : (17:ZMod 1885986534852911)^269426647836130=((857592160233207:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/2377=793431440830 by norm_num]
      have value : (17:ZMod 1885986534852911)^793431440830=((842333690571662:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11334734869).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/11334734869=166390 by norm_num]
      have value : (17:ZMod 1885986534852911)^166390=((909402582766190:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3153423720002221 : Nat.Prime 3153423720002221 := by
  refine lucas_primality 3153423720002221 (6 : ZMod 3153423720002221) ?_ (fun q hq hd => ?_)
  · rw [show 3153423720002221-1=3153423720002220 by norm_num]
    reduce_mod_char
  · have e : 3153423720002221-1 = [2^2, 3^2, 5^1, 7^1, 2502717238097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/2=1576711860001110 by norm_num]
      have value : (6:ZMod 3153423720002221)^1576711860001110=((3153423720002220:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/3=1051141240000740 by norm_num]
      have value : (6:ZMod 3153423720002221)^1051141240000740=((1325441081555847:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/5=630684744000444 by norm_num]
      have value : (6:ZMod 3153423720002221)^630684744000444=((1073715408987095:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/7=450489102857460 by norm_num]
      have value : (6:ZMod 3153423720002221)^450489102857460=((2473996788778043:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2502717238097).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/2502717238097=1260 by norm_num]
      have value : (6:ZMod 3153423720002221)^1260=((215108999460189:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6922967260500989 : Nat.Prime 6922967260500989 := by
  refine lucas_primality 6922967260500989 (2 : ZMod 6922967260500989) ?_ (fun q hq hd => ?_)
  · rw [show 6922967260500989-1=6922967260500988 by norm_num]
    reduce_mod_char
  · have e : 6922967260500989-1 = [2^2, 17^1, 103^1, 988430505497^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/2=3461483630250494 by norm_num]
      have value : (2:ZMod 6922967260500989)^3461483630250494=((6922967260500988:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/17=407233368264764 by norm_num]
      have value : (2:ZMod 6922967260500989)^407233368264764=((4660507149117380:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/103=67213274373796 by norm_num]
      have value : (2:ZMod 6922967260500989)^67213274373796=((6549880617294348:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_988430505497).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/988430505497=7004 by norm_num]
      have value : (2:ZMod 6922967260500989)^7004=((6824435197586322:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13265451714546481 : Nat.Prime 13265451714546481 := by
  refine lucas_primality 13265451714546481 (11 : ZMod 13265451714546481) ?_ (fun q hq hd => ?_)
  · rw [show 13265451714546481-1=13265451714546480 by norm_num]
    reduce_mod_char
  · have e : 13265451714546481-1 = [2^4, 3^1, 5^1, 29^1, 673^1, 971^1, 2916611^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/2=6632725857273240 by norm_num]
      have value : (11:ZMod 13265451714546481)^6632725857273240=((13265451714546480:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/3=4421817238182160 by norm_num]
      have value : (11:ZMod 13265451714546481)^4421817238182160=((4575877242515310:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/5=2653090342909296 by norm_num]
      have value : (11:ZMod 13265451714546481)^2653090342909296=((1074909687008723:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/29=457429369467120 by norm_num]
      have value : (11:ZMod 13265451714546481)^457429369467120=((671476915401165:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/673=19710923795760 by norm_num]
      have value : (11:ZMod 13265451714546481)^19710923795760=((8917453569349750:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/971=13661639252880 by norm_num]
      have value : (11:ZMod 13265451714546481)^13661639252880=((12320343175013818:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2916611).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/2916611=4548241680 by norm_num]
      have value : (11:ZMod 13265451714546481)^4548241680=((111697407125944:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_152623520554541809 : Nat.Prime 152623520554541809 := by
  refine lucas_primality 152623520554541809 (14 : ZMod 152623520554541809) ?_ (fun q hq hd => ?_)
  · rw [show 152623520554541809-1=152623520554541808 by norm_num]
    reduce_mod_char
  · have e : 152623520554541809-1 = [2^4, 3^1, 59^1, 239^1, 225491573521^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/2=76311760277270904 by norm_num]
      have value : (14:ZMod 152623520554541809)^76311760277270904=((152623520554541808:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/3=50874506851513936 by norm_num]
      have value : (14:ZMod 152623520554541809)^50874506851513936=((96225575029225174:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/59=2586839331432912 by norm_num]
      have value : (14:ZMod 152623520554541809)^2586839331432912=((46189486992703355:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/239=638592136211472 by norm_num]
      have value : (14:ZMod 152623520554541809)^638592136211472=((92507599636366726:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_225491573521).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/225491573521=676848 by norm_num]
      have value : (14:ZMod 152623520554541809)^676848=((144618011145632265:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_162811001027713798229 : Nat.Prime 162811001027713798229 := by
  refine lucas_primality 162811001027713798229 (10 : ZMod 162811001027713798229) ?_ (fun q hq hd => ?_)
  · rw [show 162811001027713798229-1=162811001027713798228 by norm_num]
    reduce_mod_char
  · have e : 162811001027713798229-1 = [2^2, 7^1, 131^1, 439^1, 6287^1, 16082236297^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/2=81405500513856899114 by norm_num]
      have value : (10:ZMod 162811001027713798229)^81405500513856899114=((162811001027713798228:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/7=23258714432530542604 by norm_num]
      have value : (10:ZMod 162811001027713798229)^23258714432530542604=((129773736210554834285:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/131=1242832068913845788 by norm_num]
      have value : (10:ZMod 162811001027713798229)^1242832068913845788=((103814963419597023376:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/439=370867883890008652 by norm_num]
      have value : (10:ZMod 162811001027713798229)^370867883890008652=((64769599722567817283:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/6287=25896453161716844 by norm_num]
      have value : (10:ZMod 162811001027713798229)^25896453161716844=((151025731428492105882:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_16082236297).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (162811001027713798229-1)/16082236297=10123654324 by norm_num]
      have value : (10:ZMod 162811001027713798229)^10123654324=((94189389719558064976:ℕ):ZMod 162811001027713798229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_206733369457461525175307 : Nat.Prime 206733369457461525175307 := by
  refine lucas_primality 206733369457461525175307 (2 : ZMod 206733369457461525175307) ?_ (fun q hq hd => ?_)
  · rw [show 206733369457461525175307-1=206733369457461525175306 by norm_num]
    reduce_mod_char
  · have e : 206733369457461525175307-1 = [2^1, 29^1, 1130317^1, 3153423720002221^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/2=103366684728730762587653 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^103366684728730762587653=((206733369457461525175306:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/29=7128736877843500868114 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^7128736877843500868114=((13350612645916037715185:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/1130317=182898575760128818 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^182898575760128818=((174729992805192543460792:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3153423720002221).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/3153423720002221=65558386 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^65558386=((168885580668345049359279:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_336875865289745114351203 : Nat.Prime 336875865289745114351203 := by
  refine lucas_primality 336875865289745114351203 (2 : ZMod 336875865289745114351203) ?_ (fun q hq hd => ?_)
  · rw [show 336875865289745114351203-1=336875865289745114351202 by norm_num]
    reduce_mod_char
  · have e : 336875865289745114351203-1 = [2^1, 3^1, 8110103^1, 6922967260500989^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/2=168437932644872557175601 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^168437932644872557175601=((336875865289745114351202:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/3=112291955096581704783734 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^112291955096581704783734=((124050017090147731245679:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8110103).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/8110103=41537803563005934 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^41537803563005934=((223559944699325037354633:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6922967260500989).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/6922967260500989=48660618 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^48660618=((243850013614055342409762:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4042510383476941372214437 : Nat.Prime 4042510383476941372214437 := by
  refine lucas_primality 4042510383476941372214437 (2 : ZMod 4042510383476941372214437) ?_ (fun q hq hd => ?_)
  · rw [show 4042510383476941372214437-1=4042510383476941372214436 by norm_num]
    reduce_mod_char
  · have e : 4042510383476941372214437-1 = [2^2, 3^1, 336875865289745114351203^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/2=2021255191738470686107218 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^2021255191738470686107218=((4042510383476941372214436:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/3=1347503461158980457404812 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^1347503461158980457404812=((161657069419683251093169:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_336875865289745114351203).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/336875865289745114351203=12 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^12=((4096:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_457175426804029621848027407 : Nat.Prime 457175426804029621848027407 := by
  refine lucas_primality 457175426804029621848027407 (5 : ZMod 457175426804029621848027407) ?_ (fun q hq hd => ?_)
  · rw [show 457175426804029621848027407-1=457175426804029621848027406 by norm_num]
    reduce_mod_char
  · have e : 457175426804029621848027407-1 = [2^1, 7^2, 11^2, 253243^1, 75006769^1, 2029707821^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/2=228587713402014810924013703 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^228587713402014810924013703=((457175426804029621848027406:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/7=65310775257718517406861058 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^65310775257718517406861058=((363700737122978555431805653:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/11=41561402436729965622547946 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^41561402436729965622547946=((377279129512084438179886262:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/253243=1805283568762136058442 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^1805283568762136058442=((393338311512991354158094064:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_75006769).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/75006769=6095122252286718574 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^6095122252286718574=((406112213960302704045531984:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2029707821).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/2029707821=225241989055738886 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^225241989055738886=((143327113832850753657754946:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_710869656325839108215795411 : Nat.Prime 710869656325839108215795411 := by
  refine lucas_primality 710869656325839108215795411 (2 : ZMod 710869656325839108215795411) ?_ (fun q hq hd => ?_)
  · rw [show 710869656325839108215795411-1=710869656325839108215795410 by norm_num]
    reduce_mod_char
  · have e : 710869656325839108215795411-1 = [2^1, 5^1, 251579169719^1, 282563002779539^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/2=355434828162919554107897705 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^355434828162919554107897705=((710869656325839108215795410:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/5=142173931265167821643159082 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^142173931265167821643159082=((178961051441835757229872402:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_251579169719).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/251579169719=2825630027795390 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^2825630027795390=((528320970316282994373552606:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_282563002779539).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/282563002779539=2515791697190 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^2515791697190=((618528684897409241328485550:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3724547819498004810820371983 : Nat.Prime 3724547819498004810820371983 := by
  refine lucas_primality 3724547819498004810820371983 (5 : ZMod 3724547819498004810820371983) ?_ (fun q hq hd => ?_)
  · rw [show 3724547819498004810820371983-1=3724547819498004810820371982 by norm_num]
    reduce_mod_char
  · have e : 3724547819498004810820371983-1 = [2^1, 7^2, 107077^1, 188197^1, 1885986534852911^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/2=1862273909749002405410185991 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^1862273909749002405410185991=((3724547819498004810820371982:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/7=532078259928286401545767426 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^532078259928286401545767426=((3313360362954011907244615754:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/107077=34783826774171902563766 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^34783826774171902563766=((1364848441314307017925450030:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/188197=19790686458859624812406 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^19790686458859624812406=((3379684074660070703483992108:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1885986534852911).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/1885986534852911=1974853876562 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^1974853876562=((3199612736320507742047880933:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_112511331655039793882136856493 : Nat.Prime 112511331655039793882136856493 := by
  refine lucas_primality 112511331655039793882136856493 (2 : ZMod 112511331655039793882136856493) ?_ (fun q hq hd => ?_)
  · rw [show 112511331655039793882136856493-1=112511331655039793882136856492 by norm_num]
    reduce_mod_char
  · have e : 112511331655039793882136856493-1 = [2^2, 271^1, 421^1, 73291^1, 2037209^1, 1651196096987^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/2=56255665827519896941068428246 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^56255665827519896941068428246=((112511331655039793882136856492:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/271=415170965516752006945154452 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^415170965516752006945154452=((45886130201223529688210782385:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/421=267247818658051766940942652 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^267247818658051766940942652=((48363482216082109992115088831:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/73291=1535131621277370944347012 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^1535131621277370944347012=((52138532889787089136695769449:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2037209).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/2037209=55228173277773558766988 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^55228173277773558766988=((8221493959509084280359546996:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1651196096987).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (112511331655039793882136856493-1)/1651196096987=68139291184338116 by norm_num]
      have value : (2:ZMod 112511331655039793882136856493)^68139291184338116=((17492305730075230221563090538:ℕ):ZMod 112511331655039793882136856493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_46057758335912327490604719941779 : Nat.Prime 46057758335912327490604719941779 := by
  refine lucas_primality 46057758335912327490604719941779 (3 : ZMod 46057758335912327490604719941779) ?_ (fun q hq hd => ?_)
  · rw [show 46057758335912327490604719941779-1=46057758335912327490604719941778 by norm_num]
    reduce_mod_char
  · have e : 46057758335912327490604719941779-1 = [2^1, 3^3, 229^1, 3724547819498004810820371983^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/2=23028879167956163745302359970889 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^23028879167956163745302359970889=((46057758335912327490604719941778:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/3=15352586111970775830201573313926 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^15352586111970775830201573313926=((4320425685036115624921016336145:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/229=201125582252892259784300087082 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^201125582252892259784300087082=((14525769344447398208132941968318:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3724547819498004810820371983).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/3724547819498004810820371983=12366 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^12366=((41566848374408139241766418501803:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7465501948118706854066491869052409 : Nat.Prime 7465501948118706854066491869052409 := by
  refine lucas_primality 7465501948118706854066491869052409 (6 : ZMod 7465501948118706854066491869052409) ?_ (fun q hq hd => ?_)
  · rw [show 7465501948118706854066491869052409-1=7465501948118706854066491869052408 by norm_num]
    reduce_mod_char
  · have e : 7465501948118706854066491869052409-1 = [2^3, 227^1, 5783^1, 710869656325839108215795411^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/2=3732750974059353427033245934526204 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^3732750974059353427033245934526204=((7465501948118706854066491869052408:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/227=32887673780258620502495558894504 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^32887673780258620502495558894504=((356150298698545228672887053042738:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/5783=1290939295887723820519884466376 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^1290939295887723820519884466376=((5466041416490651183340624717972845:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710869656325839108215795411).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/710869656325839108215795411=10501928 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^10501928=((2599103023470383342417736305729481:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2137413706128446325775080043858046917 : Nat.Prime 2137413706128446325775080043858046917 := by
  refine lucas_primality 2137413706128446325775080043858046917 (2 : ZMod 2137413706128446325775080043858046917) ?_ (fun q hq hd => ?_)
  · rw [show 2137413706128446325775080043858046917-1=2137413706128446325775080043858046916 by norm_num]
    reduce_mod_char
  · have e : 2137413706128446325775080043858046917-1 = [2^2, 3^1, 47^1, 929^1, 8923^1, 457175426804029621848027407^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/2=1068706853064223162887540021929023458 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^1068706853064223162887540021929023458=((2137413706128446325775080043858046916:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/3=712471235376148775258360014619348972 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^712471235376148775258360014619348972=((1367909082827794555231355706466643988:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/47=45476887364435028207980426465064828 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^45476887364435028207980426465064828=((1115964714352740438894554494530375700:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/929=2300768252022008962082970983700804 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^2300768252022008962082970983700804=((1564322634426538729333597289835811776:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/8923=239539807926532144545005048062092 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^239539807926532144545005048062092=((513763373770218527282341377561303725:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_457175426804029621848027407).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/457175426804029621848027407=4675259388 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^4675259388=((750504109521660964793888346860088749:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4900604634342047267464308107215863823 : Nat.Prime 4900604634342047267464308107215863823 := by
  refine lucas_primality 4900604634342047267464308107215863823 (3 : ZMod 4900604634342047267464308107215863823) ?_ (fun q hq hd => ?_)
  · rw [show 4900604634342047267464308107215863823-1=4900604634342047267464308107215863822 by norm_num]
    reduce_mod_char
  · have e : 4900604634342047267464308107215863823-1 = [2^1, 3^1, 653^1, 967^1, 6256741^1, 206733369457461525175307^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/2=2450302317171023633732154053607931911 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^2450302317171023633732154053607931911=((4900604634342047267464308107215863822:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/3=1633534878114015755821436035738621274 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^1633534878114015755821436035738621274=((4310813022047157877252379718741483098:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/653=7504754417062859521384851619013574 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^7504754417062859521384851619013574=((297310177897265128478072639248226594:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/967=5067843468812872044947578187400066 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^5067843468812872044947578187400066=((2034123712278514036580494702210487707:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6256741).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/6256741=783251957263701225200836682742 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^783251957263701225200836682742=((2599464575626974632965351401039702573:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_206733369457461525175307).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/206733369457461525175307=23704952167146 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^23704952167146=((2675621732362337921298385002575504578:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11910917294481528189013988185708193473 : Nat.Prime 11910917294481528189013988185708193473 := by
  refine lucas_primality 11910917294481528189013988185708193473 (5 : ZMod 11910917294481528189013988185708193473) ?_ (fun q hq hd => ?_)
  · rw [show 11910917294481528189013988185708193473-1=11910917294481528189013988185708193472 by norm_num]
    reduce_mod_char
  · have e : 11910917294481528189013988185708193473-1 = [2^6, 3^1, 211^1, 72729463^1, 4042510383476941372214437^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/2=5955458647240764094506994092854096736 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^5955458647240764094506994092854096736=((11910917294481528189013988185708193472:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/3=3970305764827176063004662728569397824 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^3970305764827176063004662728569397824=((578856783609304613415478176831703251:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/211=56449844997542787625658711780607552 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^56449844997542787625658711780607552=((22528399544939174411840147874772641:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_72729463).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/72729463=163770180655417848871151271744 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^163770180655417848871151271744=((5449872460441825604480034157804838713:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4042510383476941372214437).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/4042510383476941372214437=2946416005056 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^2946416005056=((3968999287801382616903833020174744913:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_49969234936079246177255016618516623377 : Nat.Prime 49969234936079246177255016618516623377 := by
  refine lucas_primality 49969234936079246177255016618516623377 (5 : ZMod 49969234936079246177255016618516623377) ?_ (fun q hq hd => ?_)
  · rw [show 49969234936079246177255016618516623377-1=49969234936079246177255016618516623376 by norm_num]
    reduce_mod_char
  · have e : 49969234936079246177255016618516623377-1 = [2^4, 3^2, 11^1, 241^1, 853^1, 11579^1, 18665304907^1, 710027723687831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/2=24984617468039623088627508309258311688 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^24984617468039623088627508309258311688=((49969234936079246177255016618516623376:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/3=16656411645359748725751672206172207792 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^16656411645359748725751672206172207792=((23316267552897982390909124361930257615:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/11=4542657721461749652477728783501511216 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^4542657721461749652477728783501511216=((376575587104228429054734709278925781:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/241=207341223801158697830933678915006736 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^207341223801158697830933678915006736=((36226777605928897675994866050699894407:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/853=58580580229870159645082082788413392 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^58580580229870159645082082788413392=((15980212288586132115229844831426270101:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/11579=4315505219455846461460835704164144 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^4315505219455846461460835704164144=((34970971668453259434645313955051820307:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18665304907).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/18665304907=2677118599725601909625157168 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^2677118599725601909625157168=((33756491451518291071830132848873512932:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710027723687831).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/710027723687831=70376456114337014403696 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^70376456114337014403696=((20007473657407968694036611938605959884:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_99938469872158492354510033237033246753 : Nat.Prime 99938469872158492354510033237033246753 := by
  refine lucas_primality 99938469872158492354510033237033246753 (5 : ZMod 99938469872158492354510033237033246753) ?_ (fun q hq hd => ?_)
  · rw [show 99938469872158492354510033237033246753-1=99938469872158492354510033237033246752 by norm_num]
    reduce_mod_char
  · have e : 99938469872158492354510033237033246753-1 = [2^5, 3^2, 11^1, 241^1, 853^1, 11579^1, 18665304907^1, 710027723687831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/2=49969234936079246177255016618516623376 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^49969234936079246177255016618516623376=((99938469872158492354510033237033246752:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/3=33312823290719497451503344412344415584 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^33312823290719497451503344412344415584=((20337159277082239858507588771198217526:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/11=9085315442923499304955457567003022432 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^9085315442923499304955457567003022432=((90938140610432195616650133696760053538:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/241=414682447602317395661867357830013472 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^414682447602317395661867357830013472=((12062353422797558920484197667772390557:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/853=117161160459740319290164165576826784 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^117161160459740319290164165576826784=((10795150963044653592892444703676043046:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/11579=8631010438911692922921671408328288 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^8631010438911692922921671408328288=((59879045111901909196974516555126021403:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18665304907).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/18665304907=5354237199451203819250314336 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^5354237199451203819250314336=((54577294813153958591067884131619517683:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710027723687831).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/710027723687831=140752912228674028807392 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^140752912228674028807392=((61270986538712160863909408874706953259:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14160592749608169310105968617929382962471 : Nat.Prime 14160592749608169310105968617929382962471 := by
  refine lucas_primality 14160592749608169310105968617929382962471 (6 : ZMod 14160592749608169310105968617929382962471) ?_ (fun q hq hd => ?_)
  · rw [show 14160592749608169310105968617929382962471-1=14160592749608169310105968617929382962470 by norm_num]
    reduce_mod_char
  · have e : 14160592749608169310105968617929382962471-1 = [2^1, 3^1, 5^1, 941^1, 10891^1, 46057758335912327490604719941779^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/2=7080296374804084655052984308964691481235 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^7080296374804084655052984308964691481235=((14160592749608169310105968617929382962470:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/3=4720197583202723103368656205976460987490 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^4720197583202723103368656205976460987490=((13755157359208888286697549856118164782200:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/5=2832118549921633862021193723585876592494 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^2832118549921633862021193723585876592494=((7081805718086075023801662636068244742633:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/941=15048451381092634761005280146577452670 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^15048451381092634761005280146577452670=((1120382018579228842151579677040195310175:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/10891=1300210517822805005059771243956421170 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^1300210517822805005059771243956421170=((10094716885316441233530419491728943491905:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_46057758335912327490604719941779).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/46057758335912327490604719941779=307452930 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^307452930=((9859012987467034786036676903113318047419:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_60549436120120813277979267511260922275246059793707 : Nat.Prime 60549436120120813277979267511260922275246059793707 := by
  refine lucas_primality 60549436120120813277979267511260922275246059793707 (2 : ZMod 60549436120120813277979267511260922275246059793707) ?_ (fun q hq hd => ?_)
  · rw [show 60549436120120813277979267511260922275246059793707-1=60549436120120813277979267511260922275246059793706 by norm_num]
    reduce_mod_char
  · have e : 60549436120120813277979267511260922275246059793707-1 = [2^1, 71^1, 4679^1, 18595979^1, 4900604634342047267464308107215863823^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/2=30274718060060406638989633755630461137623029896853 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^30274718060060406638989633755630461137623029896853=((60549436120120813277979267511260922275246059793706:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/71=852808959438321313774355880440294679933043095686 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^852808959438321313774355880440294679933043095686=((11321614705251536754389107876202307405879737921329:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/4679=12940678803188889351993859267206865200950215814 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^12940678803188889351993859267206865200950215814=((1449351448148403109329958129819585919472625727423:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18595979).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/18595979=3256049929940274361354100663980149809550014 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^3256049929940274361354100663980149809550014=((2770708205564652234587526682626856511415161978110:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4900604634342047267464308107215863823).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/4900604634342047267464308107215863823=12355503175222 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^12355503175222=((16663446121566579069786199425707295457248336119307:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_77864943890864034301254882369931862721764026866840598708249 : Nat.Prime 77864943890864034301254882369931862721764026866840598708249 := by
  refine lucas_primality 77864943890864034301254882369931862721764026866840598708249 (7 : ZMod 77864943890864034301254882369931862721764026866840598708249) ?_ (fun q hq hd => ?_)
  · rw [show 77864943890864034301254882369931862721764026866840598708249-1=77864943890864034301254882369931862721764026866840598708248 by norm_num]
    reduce_mod_char
  · have e : 77864943890864034301254882369931862721764026866840598708249-1 = [2^3, 3^3, 857^1, 6947^1, 60549436120120813277979267511260922275246059793707^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/2=38932471945432017150627441184965931360882013433420299354124 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^38932471945432017150627441184965931360882013433420299354124=((77864943890864034301254882369931862721764026866840598708248:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/3=25954981296954678100418294123310620907254675622280199569416 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^25954981296954678100418294123310620907254675622280199569416=((5549202725406367868847571368746807127135640277446677123602:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/857=90857577468919526605898345822557599441965025515566626264 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^90857577468919526605898345822557599441965025515566626264=((31755519320037926731683931725969052225603975851517385926924:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/6947=11208427219067803987513298167544531844215348620532690184 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^11208427219067803987513298167544531844215348620532690184=((40431049043866339230350755986459196097380576340251548196744:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_60549436120120813277979267511260922275246059793707).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/60549436120120813277979267511260922275246059793707=1285973064 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^1285973064=((29433572209811358933096888745049147828116614065056691603857:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
end OMA.KiloCounts
#print axioms OMA.KiloCounts.pr_77864943890864034301254882369931862721764026866840598708249
