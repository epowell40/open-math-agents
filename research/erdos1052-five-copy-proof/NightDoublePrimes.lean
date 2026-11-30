import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Lucas proofs for the divisor paths from 1001 through 2000. -/
namespace OMA.DoubleCounts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem pr_2065379 : Nat.Prime 2065379 := by
  refine lucas_primality 2065379 (2 : ZMod 2065379) ?_ (fun q hq hd => ?_)
  · rw [show 2065379-1=2065378 by norm_num]
    reduce_mod_char
  · have e : 2065379-1 = [2^1, 7^1, 151^1, 977^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2065379-1)/2=1032689 by norm_num]
      have value : (2:ZMod 2065379)^1032689=((2065378:ℕ):ZMod 2065379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2065379-1)/7=295054 by norm_num]
      have value : (2:ZMod 2065379)^295054=((596575:ℕ):ZMod 2065379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2065379-1)/151=13678 by norm_num]
      have value : (2:ZMod 2065379)^13678=((1167063:ℕ):ZMod 2065379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2065379-1)/977=2114 by norm_num]
      have value : (2:ZMod 2065379)^2114=((903257:ℕ):ZMod 2065379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2091281 : Nat.Prime 2091281 := by
  refine lucas_primality 2091281 (3 : ZMod 2091281) ?_ (fun q hq hd => ?_)
  · rw [show 2091281-1=2091280 by norm_num]
    reduce_mod_char
  · have e : 2091281-1 = [2^4, 5^1, 26141^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2091281-1)/2=1045640 by norm_num]
      have value : (3:ZMod 2091281)^1045640=((2091280:ℕ):ZMod 2091281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2091281-1)/5=418256 by norm_num]
      have value : (3:ZMod 2091281)^418256=((1802727:ℕ):ZMod 2091281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2091281-1)/26141=80 by norm_num]
      have value : (3:ZMod 2091281)^80=((936388:ℕ):ZMod 2091281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2143073 : Nat.Prime 2143073 := by
  refine lucas_primality 2143073 (3 : ZMod 2143073) ?_ (fun q hq hd => ?_)
  · rw [show 2143073-1=2143072 by norm_num]
    reduce_mod_char
  · have e : 2143073-1 = [2^5, 193^1, 347^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2143073-1)/2=1071536 by norm_num]
      have value : (3:ZMod 2143073)^1071536=((2143072:ℕ):ZMod 2143073) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2143073-1)/193=11104 by norm_num]
      have value : (3:ZMod 2143073)^11104=((1171813:ℕ):ZMod 2143073) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2143073-1)/347=6176 by norm_num]
      have value : (3:ZMod 2143073)^6176=((624234:ℕ):ZMod 2143073) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2286797 : Nat.Prime 2286797 := by
  refine lucas_primality 2286797 (2 : ZMod 2286797) ?_ (fun q hq hd => ?_)
  · rw [show 2286797-1=2286796 by norm_num]
    reduce_mod_char
  · have e : 2286797-1 = [2^2, 571699^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2286797-1)/2=1143398 by norm_num]
      have value : (2:ZMod 2286797)^1143398=((2286796:ℕ):ZMod 2286797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2286797-1)/571699=4 by norm_num]
      have value : (2:ZMod 2286797)^4=((16:ℕ):ZMod 2286797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2352937 : Nat.Prime 2352937 := by
  refine lucas_primality 2352937 (5 : ZMod 2352937) ?_ (fun q hq hd => ?_)
  · rw [show 2352937-1=2352936 by norm_num]
    reduce_mod_char
  · have e : 2352937-1 = [2^3, 3^1, 17^1, 73^1, 79^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2352937-1)/2=1176468 by norm_num]
      have value : (5:ZMod 2352937)^1176468=((2352936:ℕ):ZMod 2352937) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2352937-1)/3=784312 by norm_num]
      have value : (5:ZMod 2352937)^784312=((787891:ℕ):ZMod 2352937) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2352937-1)/17=138408 by norm_num]
      have value : (5:ZMod 2352937)^138408=((1202172:ℕ):ZMod 2352937) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2352937-1)/73=32232 by norm_num]
      have value : (5:ZMod 2352937)^32232=((2134199:ℕ):ZMod 2352937) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2352937-1)/79=29784 by norm_num]
      have value : (5:ZMod 2352937)^29784=((700116:ℕ):ZMod 2352937) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2387291 : Nat.Prime 2387291 := by
  refine lucas_primality 2387291 (2 : ZMod 2387291) ?_ (fun q hq hd => ?_)
  · rw [show 2387291-1=2387290 by norm_num]
    reduce_mod_char
  · have e : 2387291-1 = [2^1, 5^1, 238729^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2387291-1)/2=1193645 by norm_num]
      have value : (2:ZMod 2387291)^1193645=((2387290:ℕ):ZMod 2387291) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2387291-1)/5=477458 by norm_num]
      have value : (2:ZMod 2387291)^477458=((2158578:ℕ):ZMod 2387291) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2387291-1)/238729=10 by norm_num]
      have value : (2:ZMod 2387291)^10=((1024:ℕ):ZMod 2387291) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2433139 : Nat.Prime 2433139 := by
  refine lucas_primality 2433139 (2 : ZMod 2433139) ?_ (fun q hq hd => ?_)
  · rw [show 2433139-1=2433138 by norm_num]
    reduce_mod_char
  · have e : 2433139-1 = [2^1, 3^1, 599^1, 677^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2433139-1)/2=1216569 by norm_num]
      have value : (2:ZMod 2433139)^1216569=((2433138:ℕ):ZMod 2433139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2433139-1)/3=811046 by norm_num]
      have value : (2:ZMod 2433139)^811046=((2228334:ℕ):ZMod 2433139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2433139-1)/599=4062 by norm_num]
      have value : (2:ZMod 2433139)^4062=((1928162:ℕ):ZMod 2433139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2433139-1)/677=3594 by norm_num]
      have value : (2:ZMod 2433139)^3594=((211360:ℕ):ZMod 2433139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2668097 : Nat.Prime 2668097 := by
  refine lucas_primality 2668097 (3 : ZMod 2668097) ?_ (fun q hq hd => ?_)
  · rw [show 2668097-1=2668096 by norm_num]
    reduce_mod_char
  · have e : 2668097-1 = [2^6, 47^1, 887^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2668097-1)/2=1334048 by norm_num]
      have value : (3:ZMod 2668097)^1334048=((2668096:ℕ):ZMod 2668097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2668097-1)/47=56768 by norm_num]
      have value : (3:ZMod 2668097)^56768=((1103173:ℕ):ZMod 2668097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2668097-1)/887=3008 by norm_num]
      have value : (3:ZMod 2668097)^3008=((276329:ℕ):ZMod 2668097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2825299 : Nat.Prime 2825299 := by
  refine lucas_primality 2825299 (7 : ZMod 2825299) ?_ (fun q hq hd => ?_)
  · rw [show 2825299-1=2825298 by norm_num]
    reduce_mod_char
  · have e : 2825299-1 = [2^1, 3^2, 7^1, 17^1, 1319^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2825299-1)/2=1412649 by norm_num]
      have value : (7:ZMod 2825299)^1412649=((2825298:ℕ):ZMod 2825299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2825299-1)/3=941766 by norm_num]
      have value : (7:ZMod 2825299)^941766=((574198:ℕ):ZMod 2825299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2825299-1)/7=403614 by norm_num]
      have value : (7:ZMod 2825299)^403614=((80646:ℕ):ZMod 2825299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2825299-1)/17=166194 by norm_num]
      have value : (7:ZMod 2825299)^166194=((33759:ℕ):ZMod 2825299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2825299-1)/1319=2142 by norm_num]
      have value : (7:ZMod 2825299)^2142=((950988:ℕ):ZMod 2825299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2940059 : Nat.Prime 2940059 := by
  refine lucas_primality 2940059 (2 : ZMod 2940059) ?_ (fun q hq hd => ?_)
  · rw [show 2940059-1=2940058 by norm_num]
    reduce_mod_char
  · have e : 2940059-1 = [2^1, 11^2, 12149^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2940059-1)/2=1470029 by norm_num]
      have value : (2:ZMod 2940059)^1470029=((2940058:ℕ):ZMod 2940059) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2940059-1)/11=267278 by norm_num]
      have value : (2:ZMod 2940059)^267278=((2864447:ℕ):ZMod 2940059) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2940059-1)/12149=242 by norm_num]
      have value : (2:ZMod 2940059)^242=((1528171:ℕ):ZMod 2940059) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2955629 : Nat.Prime 2955629 := by
  refine lucas_primality 2955629 (2 : ZMod 2955629) ?_ (fun q hq hd => ?_)
  · rw [show 2955629-1=2955628 by norm_num]
    reduce_mod_char
  · have e : 2955629-1 = [2^2, 13^1, 113^1, 503^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2955629-1)/2=1477814 by norm_num]
      have value : (2:ZMod 2955629)^1477814=((2955628:ℕ):ZMod 2955629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2955629-1)/13=227356 by norm_num]
      have value : (2:ZMod 2955629)^227356=((2690723:ℕ):ZMod 2955629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2955629-1)/113=26156 by norm_num]
      have value : (2:ZMod 2955629)^26156=((874950:ℕ):ZMod 2955629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2955629-1)/503=5876 by norm_num]
      have value : (2:ZMod 2955629)^5876=((237993:ℕ):ZMod 2955629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3012461 : Nat.Prime 3012461 := by
  refine lucas_primality 3012461 (2 : ZMod 3012461) ?_ (fun q hq hd => ?_)
  · rw [show 3012461-1=3012460 by norm_num]
    reduce_mod_char
  · have e : 3012461-1 = [2^2, 5^1, 11^1, 13693^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3012461-1)/2=1506230 by norm_num]
      have value : (2:ZMod 3012461)^1506230=((3012460:ℕ):ZMod 3012461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3012461-1)/5=602492 by norm_num]
      have value : (2:ZMod 3012461)^602492=((1341061:ℕ):ZMod 3012461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3012461-1)/11=273860 by norm_num]
      have value : (2:ZMod 3012461)^273860=((2919682:ℕ):ZMod 3012461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3012461-1)/13693=220 by norm_num]
      have value : (2:ZMod 3012461)^220=((2499089:ℕ):ZMod 3012461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3144829 : Nat.Prime 3144829 := by
  refine lucas_primality 3144829 (6 : ZMod 3144829) ?_ (fun q hq hd => ?_)
  · rw [show 3144829-1=3144828 by norm_num]
    reduce_mod_char
  · have e : 3144829-1 = [2^2, 3^1, 262069^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3144829-1)/2=1572414 by norm_num]
      have value : (6:ZMod 3144829)^1572414=((3144828:ℕ):ZMod 3144829) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3144829-1)/3=1048276 by norm_num]
      have value : (6:ZMod 3144829)^1048276=((1993045:ℕ):ZMod 3144829) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3144829-1)/262069=12 by norm_num]
      have value : (6:ZMod 3144829)^12=((560668:ℕ):ZMod 3144829) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3199249 : Nat.Prime 3199249 := by
  refine lucas_primality 3199249 (19 : ZMod 3199249) ?_ (fun q hq hd => ?_)
  · rw [show 3199249-1=3199248 by norm_num]
    reduce_mod_char
  · have e : 3199249-1 = [2^4, 3^2, 13^1, 1709^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3199249-1)/2=1599624 by norm_num]
      have value : (19:ZMod 3199249)^1599624=((3199248:ℕ):ZMod 3199249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3199249-1)/3=1066416 by norm_num]
      have value : (19:ZMod 3199249)^1066416=((2565687:ℕ):ZMod 3199249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3199249-1)/13=246096 by norm_num]
      have value : (19:ZMod 3199249)^246096=((2978531:ℕ):ZMod 3199249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3199249-1)/1709=1872 by norm_num]
      have value : (19:ZMod 3199249)^1872=((1026248:ℕ):ZMod 3199249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3352627 : Nat.Prime 3352627 := by
  refine lucas_primality 3352627 (2 : ZMod 3352627) ?_ (fun q hq hd => ?_)
  · rw [show 3352627-1=3352626 by norm_num]
    reduce_mod_char
  · have e : 3352627-1 = [2^1, 3^2, 19^1, 9803^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3352627-1)/2=1676313 by norm_num]
      have value : (2:ZMod 3352627)^1676313=((3352626:ℕ):ZMod 3352627) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3352627-1)/3=1117542 by norm_num]
      have value : (2:ZMod 3352627)^1117542=((511837:ℕ):ZMod 3352627) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3352627-1)/19=176454 by norm_num]
      have value : (2:ZMod 3352627)^176454=((2775441:ℕ):ZMod 3352627) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3352627-1)/9803=342 by norm_num]
      have value : (2:ZMod 3352627)^342=((2855954:ℕ):ZMod 3352627) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3384959 : Nat.Prime 3384959 := by
  refine lucas_primality 3384959 (7 : ZMod 3384959) ?_ (fun q hq hd => ?_)
  · rw [show 3384959-1=3384958 by norm_num]
    reduce_mod_char
  · have e : 3384959-1 = [2^1, 1692479^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3384959-1)/2=1692479 by norm_num]
      have value : (7:ZMod 3384959)^1692479=((3384958:ℕ):ZMod 3384959) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3384959-1)/1692479=2 by norm_num]
      have value : (7:ZMod 3384959)^2=((49:ℕ):ZMod 3384959) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3469783 : Nat.Prime 3469783 := by
  refine lucas_primality 3469783 (3 : ZMod 3469783) ?_ (fun q hq hd => ?_)
  · rw [show 3469783-1=3469782 by norm_num]
    reduce_mod_char
  · have e : 3469783-1 = [2^1, 3^1, 578297^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3469783-1)/2=1734891 by norm_num]
      have value : (3:ZMod 3469783)^1734891=((3469782:ℕ):ZMod 3469783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3469783-1)/3=1156594 by norm_num]
      have value : (3:ZMod 3469783)^1156594=((657946:ℕ):ZMod 3469783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3469783-1)/578297=6 by norm_num]
      have value : (3:ZMod 3469783)^6=((729:ℕ):ZMod 3469783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3611833 : Nat.Prime 3611833 := by
  refine lucas_primality 3611833 (5 : ZMod 3611833) ?_ (fun q hq hd => ?_)
  · rw [show 3611833-1=3611832 by norm_num]
    reduce_mod_char
  · have e : 3611833-1 = [2^3, 3^1, 7^1, 21499^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3611833-1)/2=1805916 by norm_num]
      have value : (5:ZMod 3611833)^1805916=((3611832:ℕ):ZMod 3611833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3611833-1)/3=1203944 by norm_num]
      have value : (5:ZMod 3611833)^1203944=((1908889:ℕ):ZMod 3611833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3611833-1)/7=515976 by norm_num]
      have value : (5:ZMod 3611833)^515976=((2679416:ℕ):ZMod 3611833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3611833-1)/21499=168 by norm_num]
      have value : (5:ZMod 3611833)^168=((1334496:ℕ):ZMod 3611833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3804233 : Nat.Prime 3804233 := by
  refine lucas_primality 3804233 (3 : ZMod 3804233) ?_ (fun q hq hd => ?_)
  · rw [show 3804233-1=3804232 by norm_num]
    reduce_mod_char
  · have e : 3804233-1 = [2^3, 475529^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3804233-1)/2=1902116 by norm_num]
      have value : (3:ZMod 3804233)^1902116=((3804232:ℕ):ZMod 3804233) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3804233-1)/475529=8 by norm_num]
      have value : (3:ZMod 3804233)^8=((6561:ℕ):ZMod 3804233) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3896239 : Nat.Prime 3896239 := by
  refine lucas_primality 3896239 (6 : ZMod 3896239) ?_ (fun q hq hd => ?_)
  · rw [show 3896239-1=3896238 by norm_num]
    reduce_mod_char
  · have e : 3896239-1 = [2^1, 3^1, 503^1, 1291^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3896239-1)/2=1948119 by norm_num]
      have value : (6:ZMod 3896239)^1948119=((3896238:ℕ):ZMod 3896239) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3896239-1)/3=1298746 by norm_num]
      have value : (6:ZMod 3896239)^1298746=((3087876:ℕ):ZMod 3896239) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3896239-1)/503=7746 by norm_num]
      have value : (6:ZMod 3896239)^7746=((1248599:ℕ):ZMod 3896239) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3896239-1)/1291=3018 by norm_num]
      have value : (6:ZMod 3896239)^3018=((708227:ℕ):ZMod 3896239) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3899299 : Nat.Prime 3899299 := by
  refine lucas_primality 3899299 (2 : ZMod 3899299) ?_ (fun q hq hd => ?_)
  · rw [show 3899299-1=3899298 by norm_num]
    reduce_mod_char
  · have e : 3899299-1 = [2^1, 3^1, 13^1, 49991^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3899299-1)/2=1949649 by norm_num]
      have value : (2:ZMod 3899299)^1949649=((3899298:ℕ):ZMod 3899299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3899299-1)/3=1299766 by norm_num]
      have value : (2:ZMod 3899299)^1299766=((861820:ℕ):ZMod 3899299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3899299-1)/13=299946 by norm_num]
      have value : (2:ZMod 3899299)^299946=((1493390:ℕ):ZMod 3899299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3899299-1)/49991=78 by norm_num]
      have value : (2:ZMod 3899299)^78=((3061857:ℕ):ZMod 3899299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3958543 : Nat.Prime 3958543 := by
  refine lucas_primality 3958543 (3 : ZMod 3958543) ?_ (fun q hq hd => ?_)
  · rw [show 3958543-1=3958542 by norm_num]
    reduce_mod_char
  · have e : 3958543-1 = [2^1, 3^2, 7^1, 89^1, 353^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3958543-1)/2=1979271 by norm_num]
      have value : (3:ZMod 3958543)^1979271=((3958542:ℕ):ZMod 3958543) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3958543-1)/3=1319514 by norm_num]
      have value : (3:ZMod 3958543)^1319514=((3519668:ℕ):ZMod 3958543) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3958543-1)/7=565506 by norm_num]
      have value : (3:ZMod 3958543)^565506=((3198011:ℕ):ZMod 3958543) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3958543-1)/89=44478 by norm_num]
      have value : (3:ZMod 3958543)^44478=((1189752:ℕ):ZMod 3958543) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3958543-1)/353=11214 by norm_num]
      have value : (3:ZMod 3958543)^11214=((1388290:ℕ):ZMod 3958543) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4215229 : Nat.Prime 4215229 := by
  refine lucas_primality 4215229 (6 : ZMod 4215229) ?_ (fun q hq hd => ?_)
  · rw [show 4215229-1=4215228 by norm_num]
    reduce_mod_char
  · have e : 4215229-1 = [2^2, 3^1, 351269^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4215229-1)/2=2107614 by norm_num]
      have value : (6:ZMod 4215229)^2107614=((4215228:ℕ):ZMod 4215229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4215229-1)/3=1405076 by norm_num]
      have value : (6:ZMod 4215229)^1405076=((2703639:ℕ):ZMod 4215229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4215229-1)/351269=12 by norm_num]
      have value : (6:ZMod 4215229)^12=((1724172:ℕ):ZMod 4215229) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4286147 : Nat.Prime 4286147 := by
  refine lucas_primality 4286147 (2 : ZMod 4286147) ?_ (fun q hq hd => ?_)
  · rw [show 4286147-1=4286146 by norm_num]
    reduce_mod_char
  · have e : 4286147-1 = [2^1, 2143073^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4286147-1)/2=2143073 by norm_num]
      have value : (2:ZMod 4286147)^2143073=((4286146:ℕ):ZMod 4286147) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2143073).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4286147-1)/2143073=2 by norm_num]
      have value : (2:ZMod 4286147)^2=((4:ℕ):ZMod 4286147) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4381591 : Nat.Prime 4381591 := by
  refine lucas_primality 4381591 (6 : ZMod 4381591) ?_ (fun q hq hd => ?_)
  · rw [show 4381591-1=4381590 by norm_num]
    reduce_mod_char
  · have e : 4381591-1 = [2^1, 3^1, 5^1, 19^1, 7687^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4381591-1)/2=2190795 by norm_num]
      have value : (6:ZMod 4381591)^2190795=((4381590:ℕ):ZMod 4381591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4381591-1)/3=1460530 by norm_num]
      have value : (6:ZMod 4381591)^1460530=((2663091:ℕ):ZMod 4381591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4381591-1)/5=876318 by norm_num]
      have value : (6:ZMod 4381591)^876318=((3925394:ℕ):ZMod 4381591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4381591-1)/19=230610 by norm_num]
      have value : (6:ZMod 4381591)^230610=((1242587:ℕ):ZMod 4381591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4381591-1)/7687=570 by norm_num]
      have value : (6:ZMod 4381591)^570=((543441:ℕ):ZMod 4381591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4411013 : Nat.Prime 4411013 := by
  refine lucas_primality 4411013 (2 : ZMod 4411013) ?_ (fun q hq hd => ?_)
  · rw [show 4411013-1=4411012 by norm_num]
    reduce_mod_char
  · have e : 4411013-1 = [2^2, 67^1, 109^1, 151^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4411013-1)/2=2205506 by norm_num]
      have value : (2:ZMod 4411013)^2205506=((4411012:ℕ):ZMod 4411013) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4411013-1)/67=65836 by norm_num]
      have value : (2:ZMod 4411013)^65836=((1125402:ℕ):ZMod 4411013) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4411013-1)/109=40468 by norm_num]
      have value : (2:ZMod 4411013)^40468=((3699523:ℕ):ZMod 4411013) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4411013-1)/151=29212 by norm_num]
      have value : (2:ZMod 4411013)^29212=((2520364:ℕ):ZMod 4411013) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4596677 : Nat.Prime 4596677 := by
  refine lucas_primality 4596677 (2 : ZMod 4596677) ?_ (fun q hq hd => ?_)
  · rw [show 4596677-1=4596676 by norm_num]
    reduce_mod_char
  · have e : 4596677-1 = [2^2, 7^1, 181^1, 907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4596677-1)/2=2298338 by norm_num]
      have value : (2:ZMod 4596677)^2298338=((4596676:ℕ):ZMod 4596677) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4596677-1)/7=656668 by norm_num]
      have value : (2:ZMod 4596677)^656668=((1892081:ℕ):ZMod 4596677) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4596677-1)/181=25396 by norm_num]
      have value : (2:ZMod 4596677)^25396=((2490024:ℕ):ZMod 4596677) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4596677-1)/907=5068 by norm_num]
      have value : (2:ZMod 4596677)^5068=((380702:ℕ):ZMod 4596677) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4601593 : Nat.Prime 4601593 := by
  refine lucas_primality 4601593 (5 : ZMod 4601593) ?_ (fun q hq hd => ?_)
  · rw [show 4601593-1=4601592 by norm_num]
    reduce_mod_char
  · have e : 4601593-1 = [2^3, 3^2, 79^1, 809^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4601593-1)/2=2300796 by norm_num]
      have value : (5:ZMod 4601593)^2300796=((4601592:ℕ):ZMod 4601593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4601593-1)/3=1533864 by norm_num]
      have value : (5:ZMod 4601593)^1533864=((3282507:ℕ):ZMod 4601593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4601593-1)/79=58248 by norm_num]
      have value : (5:ZMod 4601593)^58248=((1327509:ℕ):ZMod 4601593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4601593-1)/809=5688 by norm_num]
      have value : (5:ZMod 4601593)^5688=((1878998:ℕ):ZMod 4601593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4645477 : Nat.Prime 4645477 := by
  refine lucas_primality 4645477 (2 : ZMod 4645477) ?_ (fun q hq hd => ?_)
  · rw [show 4645477-1=4645476 by norm_num]
    reduce_mod_char
  · have e : 4645477-1 = [2^2, 3^2, 11^1, 11731^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4645477-1)/2=2322738 by norm_num]
      have value : (2:ZMod 4645477)^2322738=((4645476:ℕ):ZMod 4645477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4645477-1)/3=1548492 by norm_num]
      have value : (2:ZMod 4645477)^1548492=((2217110:ℕ):ZMod 4645477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4645477-1)/11=422316 by norm_num]
      have value : (2:ZMod 4645477)^422316=((340515:ℕ):ZMod 4645477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4645477-1)/11731=396 by norm_num]
      have value : (2:ZMod 4645477)^396=((3344263:ℕ):ZMod 4645477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4990547 : Nat.Prime 4990547 := by
  refine lucas_primality 4990547 (2 : ZMod 4990547) ?_ (fun q hq hd => ?_)
  · rw [show 4990547-1=4990546 by norm_num]
    reduce_mod_char
  · have e : 4990547-1 = [2^1, 11^1, 226843^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4990547-1)/2=2495273 by norm_num]
      have value : (2:ZMod 4990547)^2495273=((4990546:ℕ):ZMod 4990547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4990547-1)/11=453686 by norm_num]
      have value : (2:ZMod 4990547)^453686=((1585065:ℕ):ZMod 4990547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4990547-1)/226843=22 by norm_num]
      have value : (2:ZMod 4990547)^22=((4194304:ℕ):ZMod 4990547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5153569 : Nat.Prime 5153569 := by
  refine lucas_primality 5153569 (29 : ZMod 5153569) ?_ (fun q hq hd => ?_)
  · rw [show 5153569-1=5153568 by norm_num]
    reduce_mod_char
  · have e : 5153569-1 = [2^5, 3^1, 7^1, 7669^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5153569-1)/2=2576784 by norm_num]
      have value : (29:ZMod 5153569)^2576784=((5153568:ℕ):ZMod 5153569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5153569-1)/3=1717856 by norm_num]
      have value : (29:ZMod 5153569)^1717856=((3914565:ℕ):ZMod 5153569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5153569-1)/7=736224 by norm_num]
      have value : (29:ZMod 5153569)^736224=((2599315:ℕ):ZMod 5153569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5153569-1)/7669=672 by norm_num]
      have value : (29:ZMod 5153569)^672=((1217569:ℕ):ZMod 5153569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5277379 : Nat.Prime 5277379 := by
  refine lucas_primality 5277379 (2 : ZMod 5277379) ?_ (fun q hq hd => ?_)
  · rw [show 5277379-1=5277378 by norm_num]
    reduce_mod_char
  · have e : 5277379-1 = [2^1, 3^1, 17^1, 31^1, 1669^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5277379-1)/2=2638689 by norm_num]
      have value : (2:ZMod 5277379)^2638689=((5277378:ℕ):ZMod 5277379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5277379-1)/3=1759126 by norm_num]
      have value : (2:ZMod 5277379)^1759126=((4219900:ℕ):ZMod 5277379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5277379-1)/17=310434 by norm_num]
      have value : (2:ZMod 5277379)^310434=((3048914:ℕ):ZMod 5277379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5277379-1)/31=170238 by norm_num]
      have value : (2:ZMod 5277379)^170238=((1615284:ℕ):ZMod 5277379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5277379-1)/1669=3162 by norm_num]
      have value : (2:ZMod 5277379)^3162=((94334:ℕ):ZMod 5277379) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5350871 : Nat.Prime 5350871 := by
  refine lucas_primality 5350871 (11 : ZMod 5350871) ?_ (fun q hq hd => ?_)
  · rw [show 5350871-1=5350870 by norm_num]
    reduce_mod_char
  · have e : 5350871-1 = [2^1, 5^1, 7^1, 76441^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5350871-1)/2=2675435 by norm_num]
      have value : (11:ZMod 5350871)^2675435=((5350870:ℕ):ZMod 5350871) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5350871-1)/5=1070174 by norm_num]
      have value : (11:ZMod 5350871)^1070174=((913601:ℕ):ZMod 5350871) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5350871-1)/7=764410 by norm_num]
      have value : (11:ZMod 5350871)^764410=((2626010:ℕ):ZMod 5350871) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5350871-1)/76441=70 by norm_num]
      have value : (11:ZMod 5350871)^70=((3540834:ℕ):ZMod 5350871) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5422777 : Nat.Prime 5422777 := by
  refine lucas_primality 5422777 (5 : ZMod 5422777) ?_ (fun q hq hd => ?_)
  · rw [show 5422777-1=5422776 by norm_num]
    reduce_mod_char
  · have e : 5422777-1 = [2^3, 3^1, 225949^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5422777-1)/2=2711388 by norm_num]
      have value : (5:ZMod 5422777)^2711388=((5422776:ℕ):ZMod 5422777) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5422777-1)/3=1807592 by norm_num]
      have value : (5:ZMod 5422777)^1807592=((4011568:ℕ):ZMod 5422777) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5422777-1)/225949=24 by norm_num]
      have value : (5:ZMod 5422777)^24=((4667518:ℕ):ZMod 5422777) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6024923 : Nat.Prime 6024923 := by
  refine lucas_primality 6024923 (2 : ZMod 6024923) ?_ (fun q hq hd => ?_)
  · rw [show 6024923-1=6024922 by norm_num]
    reduce_mod_char
  · have e : 6024923-1 = [2^1, 3012461^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6024923-1)/2=3012461 by norm_num]
      have value : (2:ZMod 6024923)^3012461=((6024922:ℕ):ZMod 6024923) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3012461).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6024923-1)/3012461=2 by norm_num]
      have value : (2:ZMod 6024923)^2=((4:ℕ):ZMod 6024923) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6317569 : Nat.Prime 6317569 := by
  refine lucas_primality 6317569 (7 : ZMod 6317569) ?_ (fun q hq hd => ?_)
  · rw [show 6317569-1=6317568 by norm_num]
    reduce_mod_char
  · have e : 6317569-1 = [2^9, 3^3, 457^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6317569-1)/2=3158784 by norm_num]
      have value : (7:ZMod 6317569)^3158784=((6317568:ℕ):ZMod 6317569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6317569-1)/3=2105856 by norm_num]
      have value : (7:ZMod 6317569)^2105856=((5067440:ℕ):ZMod 6317569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6317569-1)/457=13824 by norm_num]
      have value : (7:ZMod 6317569)^13824=((5121434:ℕ):ZMod 6317569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6503477 : Nat.Prime 6503477 := by
  refine lucas_primality 6503477 (2 : ZMod 6503477) ?_ (fun q hq hd => ?_)
  · rw [show 6503477-1=6503476 by norm_num]
    reduce_mod_char
  · have e : 6503477-1 = [2^2, 7^2, 33181^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6503477-1)/2=3251738 by norm_num]
      have value : (2:ZMod 6503477)^3251738=((6503476:ℕ):ZMod 6503477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6503477-1)/7=929068 by norm_num]
      have value : (2:ZMod 6503477)^929068=((3192017:ℕ):ZMod 6503477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6503477-1)/33181=196 by norm_num]
      have value : (2:ZMod 6503477)^196=((178633:ℕ):ZMod 6503477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6842621 : Nat.Prime 6842621 := by
  refine lucas_primality 6842621 (2 : ZMod 6842621) ?_ (fun q hq hd => ?_)
  · rw [show 6842621-1=6842620 by norm_num]
    reduce_mod_char
  · have e : 6842621-1 = [2^2, 5^1, 342131^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6842621-1)/2=3421310 by norm_num]
      have value : (2:ZMod 6842621)^3421310=((6842620:ℕ):ZMod 6842621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6842621-1)/5=1368524 by norm_num]
      have value : (2:ZMod 6842621)^1368524=((1351475:ℕ):ZMod 6842621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6842621-1)/342131=20 by norm_num]
      have value : (2:ZMod 6842621)^20=((1048576:ℕ):ZMod 6842621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6868427 : Nat.Prime 6868427 := by
  refine lucas_primality 6868427 (2 : ZMod 6868427) ?_ (fun q hq hd => ?_)
  · rw [show 6868427-1=6868426 by norm_num]
    reduce_mod_char
  · have e : 6868427-1 = [2^1, 59^1, 58207^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6868427-1)/2=3434213 by norm_num]
      have value : (2:ZMod 6868427)^3434213=((6868426:ℕ):ZMod 6868427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6868427-1)/59=116414 by norm_num]
      have value : (2:ZMod 6868427)^116414=((4920097:ℕ):ZMod 6868427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6868427-1)/58207=118 by norm_num]
      have value : (2:ZMod 6868427)^118=((3729021:ℕ):ZMod 6868427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7257421 : Nat.Prime 7257421 := by
  refine lucas_primality 7257421 (6 : ZMod 7257421) ?_ (fun q hq hd => ?_)
  · rw [show 7257421-1=7257420 by norm_num]
    reduce_mod_char
  · have e : 7257421-1 = [2^2, 3^2, 5^1, 23^1, 1753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7257421-1)/2=3628710 by norm_num]
      have value : (6:ZMod 7257421)^3628710=((7257420:ℕ):ZMod 7257421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7257421-1)/3=2419140 by norm_num]
      have value : (6:ZMod 7257421)^2419140=((5716765:ℕ):ZMod 7257421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7257421-1)/5=1451484 by norm_num]
      have value : (6:ZMod 7257421)^1451484=((4569318:ℕ):ZMod 7257421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7257421-1)/23=315540 by norm_num]
      have value : (6:ZMod 7257421)^315540=((2436356:ℕ):ZMod 7257421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7257421-1)/1753=4140 by norm_num]
      have value : (6:ZMod 7257421)^4140=((3003731:ℕ):ZMod 7257421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7290769 : Nat.Prime 7290769 := by
  refine lucas_primality 7290769 (11 : ZMod 7290769) ?_ (fun q hq hd => ?_)
  · rw [show 7290769-1=7290768 by norm_num]
    reduce_mod_char
  · have e : 7290769-1 = [2^4, 3^1, 193^1, 787^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7290769-1)/2=3645384 by norm_num]
      have value : (11:ZMod 7290769)^3645384=((7290768:ℕ):ZMod 7290769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7290769-1)/3=2430256 by norm_num]
      have value : (11:ZMod 7290769)^2430256=((3123224:ℕ):ZMod 7290769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7290769-1)/193=37776 by norm_num]
      have value : (11:ZMod 7290769)^37776=((3588640:ℕ):ZMod 7290769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7290769-1)/787=9264 by norm_num]
      have value : (11:ZMod 7290769)^9264=((4288204:ℕ):ZMod 7290769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7445857 : Nat.Prime 7445857 := by
  refine lucas_primality 7445857 (7 : ZMod 7445857) ?_ (fun q hq hd => ?_)
  · rw [show 7445857-1=7445856 by norm_num]
    reduce_mod_char
  · have e : 7445857-1 = [2^5, 3^1, 11^2, 641^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7445857-1)/2=3722928 by norm_num]
      have value : (7:ZMod 7445857)^3722928=((7445856:ℕ):ZMod 7445857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7445857-1)/3=2481952 by norm_num]
      have value : (7:ZMod 7445857)^2481952=((1049113:ℕ):ZMod 7445857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7445857-1)/11=676896 by norm_num]
      have value : (7:ZMod 7445857)^676896=((3566705:ℕ):ZMod 7445857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7445857-1)/641=11616 by norm_num]
      have value : (7:ZMod 7445857)^11616=((4442005:ℕ):ZMod 7445857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7608467 : Nat.Prime 7608467 := by
  refine lucas_primality 7608467 (2 : ZMod 7608467) ?_ (fun q hq hd => ?_)
  · rw [show 7608467-1=7608466 by norm_num]
    reduce_mod_char
  · have e : 7608467-1 = [2^1, 3804233^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7608467-1)/2=3804233 by norm_num]
      have value : (2:ZMod 7608467)^3804233=((7608466:ℕ):ZMod 7608467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3804233).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7608467-1)/3804233=2 by norm_num]
      have value : (2:ZMod 7608467)^2=((4:ℕ):ZMod 7608467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7701611 : Nat.Prime 7701611 := by
  refine lucas_primality 7701611 (6 : ZMod 7701611) ?_ (fun q hq hd => ?_)
  · rw [show 7701611-1=7701610 by norm_num]
    reduce_mod_char
  · have e : 7701611-1 = [2^1, 5^1, 7^1, 110023^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7701611-1)/2=3850805 by norm_num]
      have value : (6:ZMod 7701611)^3850805=((7701610:ℕ):ZMod 7701611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7701611-1)/5=1540322 by norm_num]
      have value : (6:ZMod 7701611)^1540322=((3938379:ℕ):ZMod 7701611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7701611-1)/7=1100230 by norm_num]
      have value : (6:ZMod 7701611)^1100230=((263497:ℕ):ZMod 7701611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7701611-1)/110023=70 by norm_num]
      have value : (6:ZMod 7701611)^70=((1029212:ℕ):ZMod 7701611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8019337 : Nat.Prime 8019337 := by
  refine lucas_primality 8019337 (5 : ZMod 8019337) ?_ (fun q hq hd => ?_)
  · rw [show 8019337-1=8019336 by norm_num]
    reduce_mod_char
  · have e : 8019337-1 = [2^3, 3^1, 13^1, 25703^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8019337-1)/2=4009668 by norm_num]
      have value : (5:ZMod 8019337)^4009668=((8019336:ℕ):ZMod 8019337) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8019337-1)/3=2673112 by norm_num]
      have value : (5:ZMod 8019337)^2673112=((1869147:ℕ):ZMod 8019337) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8019337-1)/13=616872 by norm_num]
      have value : (5:ZMod 8019337)^616872=((4155557:ℕ):ZMod 8019337) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8019337-1)/25703=312 by norm_num]
      have value : (5:ZMod 8019337)^312=((2372160:ℕ):ZMod 8019337) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8352139 : Nat.Prime 8352139 := by
  refine lucas_primality 8352139 (2 : ZMod 8352139) ?_ (fun q hq hd => ?_)
  · rw [show 8352139-1=8352138 by norm_num]
    reduce_mod_char
  · have e : 8352139-1 = [2^1, 3^1, 1049^1, 1327^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8352139-1)/2=4176069 by norm_num]
      have value : (2:ZMod 8352139)^4176069=((8352138:ℕ):ZMod 8352139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8352139-1)/3=2784046 by norm_num]
      have value : (2:ZMod 8352139)^2784046=((1942241:ℕ):ZMod 8352139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8352139-1)/1049=7962 by norm_num]
      have value : (2:ZMod 8352139)^7962=((2724407:ℕ):ZMod 8352139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8352139-1)/1327=6294 by norm_num]
      have value : (2:ZMod 8352139)^6294=((6975342:ℕ):ZMod 8352139) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8719771 : Nat.Prime 8719771 := by
  refine lucas_primality 8719771 (3 : ZMod 8719771) ?_ (fun q hq hd => ?_)
  · rw [show 8719771-1=8719770 by norm_num]
    reduce_mod_char
  · have e : 8719771-1 = [2^1, 3^1, 5^1, 290659^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8719771-1)/2=4359885 by norm_num]
      have value : (3:ZMod 8719771)^4359885=((8719770:ℕ):ZMod 8719771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8719771-1)/3=2906590 by norm_num]
      have value : (3:ZMod 8719771)^2906590=((4047806:ℕ):ZMod 8719771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8719771-1)/5=1743954 by norm_num]
      have value : (3:ZMod 8719771)^1743954=((2715178:ℕ):ZMod 8719771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8719771-1)/290659=30 by norm_num]
      have value : (3:ZMod 8719771)^30=((3879901:ℕ):ZMod 8719771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8822027 : Nat.Prime 8822027 := by
  refine lucas_primality 8822027 (2 : ZMod 8822027) ?_ (fun q hq hd => ?_)
  · rw [show 8822027-1=8822026 by norm_num]
    reduce_mod_char
  · have e : 8822027-1 = [2^1, 4411013^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8822027-1)/2=4411013 by norm_num]
      have value : (2:ZMod 8822027)^4411013=((8822026:ℕ):ZMod 8822027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4411013).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8822027-1)/4411013=2 by norm_num]
      have value : (2:ZMod 8822027)^2=((4:ℕ):ZMod 8822027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9584881 : Nat.Prime 9584881 := by
  refine lucas_primality 9584881 (7 : ZMod 9584881) ?_ (fun q hq hd => ?_)
  · rw [show 9584881-1=9584880 by norm_num]
    reduce_mod_char
  · have e : 9584881-1 = [2^4, 3^1, 5^1, 39937^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9584881-1)/2=4792440 by norm_num]
      have value : (7:ZMod 9584881)^4792440=((9584880:ℕ):ZMod 9584881) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9584881-1)/3=3194960 by norm_num]
      have value : (7:ZMod 9584881)^3194960=((3633093:ℕ):ZMod 9584881) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9584881-1)/5=1916976 by norm_num]
      have value : (7:ZMod 9584881)^1916976=((54190:ℕ):ZMod 9584881) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9584881-1)/39937=240 by norm_num]
      have value : (7:ZMod 9584881)^240=((5241215:ℕ):ZMod 9584881) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10400681 : Nat.Prime 10400681 := by
  refine lucas_primality 10400681 (3 : ZMod 10400681) ?_ (fun q hq hd => ?_)
  · rw [show 10400681-1=10400680 by norm_num]
    reduce_mod_char
  · have e : 10400681-1 = [2^3, 5^1, 260017^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10400681-1)/2=5200340 by norm_num]
      have value : (3:ZMod 10400681)^5200340=((10400680:ℕ):ZMod 10400681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10400681-1)/5=2080136 by norm_num]
      have value : (3:ZMod 10400681)^2080136=((1433059:ℕ):ZMod 10400681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10400681-1)/260017=40 by norm_num]
      have value : (3:ZMod 10400681)^40=((8007481:ℕ):ZMod 10400681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10768841 : Nat.Prime 10768841 := by
  refine lucas_primality 10768841 (6 : ZMod 10768841) ?_ (fun q hq hd => ?_)
  · rw [show 10768841-1=10768840 by norm_num]
    reduce_mod_char
  · have e : 10768841-1 = [2^3, 5^1, 269221^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10768841-1)/2=5384420 by norm_num]
      have value : (6:ZMod 10768841)^5384420=((10768840:ℕ):ZMod 10768841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10768841-1)/5=2153768 by norm_num]
      have value : (6:ZMod 10768841)^2153768=((4028129:ℕ):ZMod 10768841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10768841-1)/269221=40 by norm_num]
      have value : (6:ZMod 10768841)^40=((1960803:ℕ):ZMod 10768841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10933927 : Nat.Prime 10933927 := by
  refine lucas_primality 10933927 (3 : ZMod 10933927) ?_ (fun q hq hd => ?_)
  · rw [show 10933927-1=10933926 by norm_num]
    reduce_mod_char
  · have e : 10933927-1 = [2^1, 3^1, 1822321^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10933927-1)/2=5466963 by norm_num]
      have value : (3:ZMod 10933927)^5466963=((10933926:ℕ):ZMod 10933927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10933927-1)/3=3644642 by norm_num]
      have value : (3:ZMod 10933927)^3644642=((1337493:ℕ):ZMod 10933927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10933927-1)/1822321=6 by norm_num]
      have value : (3:ZMod 10933927)^6=((729:ℕ):ZMod 10933927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11073253 : Nat.Prime 11073253 := by
  refine lucas_primality 11073253 (5 : ZMod 11073253) ?_ (fun q hq hd => ?_)
  · rw [show 11073253-1=11073252 by norm_num]
    reduce_mod_char
  · have e : 11073253-1 = [2^2, 3^1, 431^1, 2141^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11073253-1)/2=5536626 by norm_num]
      have value : (5:ZMod 11073253)^5536626=((11073252:ℕ):ZMod 11073253) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11073253-1)/3=3691084 by norm_num]
      have value : (5:ZMod 11073253)^3691084=((6797409:ℕ):ZMod 11073253) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11073253-1)/431=25692 by norm_num]
      have value : (5:ZMod 11073253)^25692=((4875949:ℕ):ZMod 11073253) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11073253-1)/2141=5172 by norm_num]
      have value : (5:ZMod 11073253)^5172=((1546196:ℕ):ZMod 11073253) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11358469 : Nat.Prime 11358469 := by
  refine lucas_primality 11358469 (6 : ZMod 11358469) ?_ (fun q hq hd => ?_)
  · rw [show 11358469-1=11358468 by norm_num]
    reduce_mod_char
  · have e : 11358469-1 = [2^2, 3^4, 11^1, 3187^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11358469-1)/2=5679234 by norm_num]
      have value : (6:ZMod 11358469)^5679234=((11358468:ℕ):ZMod 11358469) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11358469-1)/3=3786156 by norm_num]
      have value : (6:ZMod 11358469)^3786156=((1684944:ℕ):ZMod 11358469) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11358469-1)/11=1032588 by norm_num]
      have value : (6:ZMod 11358469)^1032588=((4695489:ℕ):ZMod 11358469) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11358469-1)/3187=3564 by norm_num]
      have value : (6:ZMod 11358469)^3564=((7551650:ℕ):ZMod 11358469) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11878729 : Nat.Prime 11878729 := by
  refine lucas_primality 11878729 (23 : ZMod 11878729) ?_ (fun q hq hd => ?_)
  · rw [show 11878729-1=11878728 by norm_num]
    reduce_mod_char
  · have e : 11878729-1 = [2^3, 3^1, 463^1, 1069^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11878729-1)/2=5939364 by norm_num]
      have value : (23:ZMod 11878729)^5939364=((11878728:ℕ):ZMod 11878729) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11878729-1)/3=3959576 by norm_num]
      have value : (23:ZMod 11878729)^3959576=((113422:ℕ):ZMod 11878729) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11878729-1)/463=25656 by norm_num]
      have value : (23:ZMod 11878729)^25656=((8216810:ℕ):ZMod 11878729) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11878729-1)/1069=11112 by norm_num]
      have value : (23:ZMod 11878729)^11112=((3873311:ℕ):ZMod 11878729) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_12635137 : Nat.Prime 12635137 := by
  refine lucas_primality 12635137 (13 : ZMod 12635137) ?_ (fun q hq hd => ?_)
  · rw [show 12635137-1=12635136 by norm_num]
    reduce_mod_char
  · have e : 12635137-1 = [2^10, 3^3, 457^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12635137-1)/2=6317568 by norm_num]
      have value : (13:ZMod 12635137)^6317568=((12635136:ℕ):ZMod 12635137) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12635137-1)/3=4211712 by norm_num]
      have value : (13:ZMod 12635137)^4211712=((1493187:ℕ):ZMod 12635137) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12635137-1)/457=27648 by norm_num]
      have value : (13:ZMod 12635137)^27648=((7603160:ℕ):ZMod 12635137) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_12725369 : Nat.Prime 12725369 := by
  refine lucas_primality 12725369 (3 : ZMod 12725369) ?_ (fun q hq hd => ?_)
  · rw [show 12725369-1=12725368 by norm_num]
    reduce_mod_char
  · have e : 12725369-1 = [2^3, 1590671^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12725369-1)/2=6362684 by norm_num]
      have value : (3:ZMod 12725369)^6362684=((12725368:ℕ):ZMod 12725369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12725369-1)/1590671=8 by norm_num]
      have value : (3:ZMod 12725369)^8=((6561:ℕ):ZMod 12725369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13623223 : Nat.Prime 13623223 := by
  refine lucas_primality 13623223 (5 : ZMod 13623223) ?_ (fun q hq hd => ?_)
  · rw [show 13623223-1=13623222 by norm_num]
    reduce_mod_char
  · have e : 13623223-1 = [2^1, 3^1, 17^1, 23^1, 5807^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13623223-1)/2=6811611 by norm_num]
      have value : (5:ZMod 13623223)^6811611=((13623222:ℕ):ZMod 13623223) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13623223-1)/3=4541074 by norm_num]
      have value : (5:ZMod 13623223)^4541074=((3789305:ℕ):ZMod 13623223) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13623223-1)/17=801366 by norm_num]
      have value : (5:ZMod 13623223)^801366=((12936:ℕ):ZMod 13623223) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13623223-1)/23=592314 by norm_num]
      have value : (5:ZMod 13623223)^592314=((1146195:ℕ):ZMod 13623223) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13623223-1)/5807=2346 by norm_num]
      have value : (5:ZMod 13623223)^2346=((2732240:ℕ):ZMod 13623223) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14073019 : Nat.Prime 14073019 := by
  refine lucas_primality 14073019 (7 : ZMod 14073019) ?_ (fun q hq hd => ?_)
  · rw [show 14073019-1=14073018 by norm_num]
    reduce_mod_char
  · have e : 14073019-1 = [2^1, 3^1, 1493^1, 1571^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14073019-1)/2=7036509 by norm_num]
      have value : (7:ZMod 14073019)^7036509=((14073018:ℕ):ZMod 14073019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14073019-1)/3=4691006 by norm_num]
      have value : (7:ZMod 14073019)^4691006=((6962401:ℕ):ZMod 14073019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14073019-1)/1493=9426 by norm_num]
      have value : (7:ZMod 14073019)^9426=((11773004:ℕ):ZMod 14073019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14073019-1)/1571=8958 by norm_num]
      have value : (7:ZMod 14073019)^8958=((13728309:ℕ):ZMod 14073019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14323747 : Nat.Prime 14323747 := by
  refine lucas_primality 14323747 (2 : ZMod 14323747) ?_ (fun q hq hd => ?_)
  · rw [show 14323747-1=14323746 by norm_num]
    reduce_mod_char
  · have e : 14323747-1 = [2^1, 3^1, 2387291^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14323747-1)/2=7161873 by norm_num]
      have value : (2:ZMod 14323747)^7161873=((14323746:ℕ):ZMod 14323747) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14323747-1)/3=4774582 by norm_num]
      have value : (2:ZMod 14323747)^4774582=((703287:ℕ):ZMod 14323747) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2387291).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14323747-1)/2387291=6 by norm_num]
      have value : (2:ZMod 14323747)^6=((64:ℕ):ZMod 14323747) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14627689 : Nat.Prime 14627689 := by
  refine lucas_primality 14627689 (7 : ZMod 14627689) ?_ (fun q hq hd => ?_)
  · rw [show 14627689-1=14627688 by norm_num]
    reduce_mod_char
  · have e : 14627689-1 = [2^3, 3^1, 609487^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14627689-1)/2=7313844 by norm_num]
      have value : (7:ZMod 14627689)^7313844=((14627688:ℕ):ZMod 14627689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14627689-1)/3=4875896 by norm_num]
      have value : (7:ZMod 14627689)^4875896=((14246779:ℕ):ZMod 14627689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14627689-1)/609487=24 by norm_num]
      have value : (7:ZMod 14627689)^24=((11534949:ℕ):ZMod 14627689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14652839 : Nat.Prime 14652839 := by
  refine lucas_primality 14652839 (11 : ZMod 14652839) ?_ (fun q hq hd => ?_)
  · rw [show 14652839-1=14652838 by norm_num]
    reduce_mod_char
  · have e : 14652839-1 = [2^1, 19^1, 71^1, 5431^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14652839-1)/2=7326419 by norm_num]
      have value : (11:ZMod 14652839)^7326419=((14652838:ℕ):ZMod 14652839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14652839-1)/19=771202 by norm_num]
      have value : (11:ZMod 14652839)^771202=((865490:ℕ):ZMod 14652839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14652839-1)/71=206378 by norm_num]
      have value : (11:ZMod 14652839)^206378=((12632494:ℕ):ZMod 14652839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14652839-1)/5431=2698 by norm_num]
      have value : (11:ZMod 14652839)^2698=((12600263:ℕ):ZMod 14652839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14801599 : Nat.Prime 14801599 := by
  refine lucas_primality 14801599 (7 : ZMod 14801599) ?_ (fun q hq hd => ?_)
  · rw [show 14801599-1=14801598 by norm_num]
    reduce_mod_char
  · have e : 14801599-1 = [2^1, 3^2, 7^1, 79^1, 1487^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14801599-1)/2=7400799 by norm_num]
      have value : (7:ZMod 14801599)^7400799=((14801598:ℕ):ZMod 14801599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14801599-1)/3=4933866 by norm_num]
      have value : (7:ZMod 14801599)^4933866=((7438347:ℕ):ZMod 14801599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14801599-1)/7=2114514 by norm_num]
      have value : (7:ZMod 14801599)^2114514=((12287914:ℕ):ZMod 14801599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14801599-1)/79=187362 by norm_num]
      have value : (7:ZMod 14801599)^187362=((3341363:ℕ):ZMod 14801599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14801599-1)/1487=9954 by norm_num]
      have value : (7:ZMod 14801599)^9954=((10832807:ℕ):ZMod 14801599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_15058207 : Nat.Prime 15058207 := by
  refine lucas_primality 15058207 (3 : ZMod 15058207) ?_ (fun q hq hd => ?_)
  · rw [show 15058207-1=15058206 by norm_num]
    reduce_mod_char
  · have e : 15058207-1 = [2^1, 3^2, 836567^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15058207-1)/2=7529103 by norm_num]
      have value : (3:ZMod 15058207)^7529103=((15058206:ℕ):ZMod 15058207) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15058207-1)/3=5019402 by norm_num]
      have value : (3:ZMod 15058207)^5019402=((2502242:ℕ):ZMod 15058207) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15058207-1)/836567=18 by norm_num]
      have value : (3:ZMod 15058207)^18=((10965314:ℕ):ZMod 15058207) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_15221231 : Nat.Prime 15221231 := by
  refine lucas_primality 15221231 (7 : ZMod 15221231) ?_ (fun q hq hd => ?_)
  · rw [show 15221231-1=15221230 by norm_num]
    reduce_mod_char
  · have e : 15221231-1 = [2^1, 5^1, 29^1, 73^1, 719^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15221231-1)/2=7610615 by norm_num]
      have value : (7:ZMod 15221231)^7610615=((15221230:ℕ):ZMod 15221231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15221231-1)/5=3044246 by norm_num]
      have value : (7:ZMod 15221231)^3044246=((4408092:ℕ):ZMod 15221231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15221231-1)/29=524870 by norm_num]
      have value : (7:ZMod 15221231)^524870=((13678294:ℕ):ZMod 15221231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15221231-1)/73=208510 by norm_num]
      have value : (7:ZMod 15221231)^208510=((6956663:ℕ):ZMod 15221231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15221231-1)/719=21170 by norm_num]
      have value : (7:ZMod 15221231)^21170=((7313793:ℕ):ZMod 15221231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_15362983 : Nat.Prime 15362983 := by
  refine lucas_primality 15362983 (5 : ZMod 15362983) ?_ (fun q hq hd => ?_)
  · rw [show 15362983-1=15362982 by norm_num]
    reduce_mod_char
  · have e : 15362983-1 = [2^1, 3^2, 19^1, 29^1, 1549^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15362983-1)/2=7681491 by norm_num]
      have value : (5:ZMod 15362983)^7681491=((15362982:ℕ):ZMod 15362983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15362983-1)/3=5120994 by norm_num]
      have value : (5:ZMod 15362983)^5120994=((2986355:ℕ):ZMod 15362983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15362983-1)/19=808578 by norm_num]
      have value : (5:ZMod 15362983)^808578=((4862256:ℕ):ZMod 15362983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15362983-1)/29=529758 by norm_num]
      have value : (5:ZMod 15362983)^529758=((7657452:ℕ):ZMod 15362983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15362983-1)/1549=9918 by norm_num]
      have value : (5:ZMod 15362983)^9918=((5309479:ℕ):ZMod 15362983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_17144587 : Nat.Prime 17144587 := by
  refine lucas_primality 17144587 (3 : ZMod 17144587) ?_ (fun q hq hd => ?_)
  · rw [show 17144587-1=17144586 by norm_num]
    reduce_mod_char
  · have e : 17144587-1 = [2^1, 3^2, 113^1, 8429^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17144587-1)/2=8572293 by norm_num]
      have value : (3:ZMod 17144587)^8572293=((17144586:ℕ):ZMod 17144587) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17144587-1)/3=5714862 by norm_num]
      have value : (3:ZMod 17144587)^5714862=((1569397:ℕ):ZMod 17144587) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17144587-1)/113=151722 by norm_num]
      have value : (3:ZMod 17144587)^151722=((6853771:ℕ):ZMod 17144587) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17144587-1)/8429=2034 by norm_num]
      have value : (3:ZMod 17144587)^2034=((15703322:ℕ):ZMod 17144587) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_18909773 : Nat.Prime 18909773 := by
  refine lucas_primality 18909773 (2 : ZMod 18909773) ?_ (fun q hq hd => ?_)
  · rw [show 18909773-1=18909772 by norm_num]
    reduce_mod_char
  · have e : 18909773-1 = [2^2, 7^1, 23^1, 29363^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18909773-1)/2=9454886 by norm_num]
      have value : (2:ZMod 18909773)^9454886=((18909772:ℕ):ZMod 18909773) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18909773-1)/7=2701396 by norm_num]
      have value : (2:ZMod 18909773)^2701396=((7338134:ℕ):ZMod 18909773) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18909773-1)/23=822164 by norm_num]
      have value : (2:ZMod 18909773)^822164=((11905484:ℕ):ZMod 18909773) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18909773-1)/29363=644 by norm_num]
      have value : (2:ZMod 18909773)^644=((4866775:ℕ):ZMod 18909773) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_19356973 : Nat.Prime 19356973 := by
  refine lucas_primality 19356973 (2 : ZMod 19356973) ?_ (fun q hq hd => ?_)
  · rw [show 19356973-1=19356972 by norm_num]
    reduce_mod_char
  · have e : 19356973-1 = [2^2, 3^1, 19^1, 73^1, 1163^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (19356973-1)/2=9678486 by norm_num]
      have value : (2:ZMod 19356973)^9678486=((19356972:ℕ):ZMod 19356973) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (19356973-1)/3=6452324 by norm_num]
      have value : (2:ZMod 19356973)^6452324=((10802146:ℕ):ZMod 19356973) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (19356973-1)/19=1018788 by norm_num]
      have value : (2:ZMod 19356973)^1018788=((15708294:ℕ):ZMod 19356973) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (19356973-1)/73=265164 by norm_num]
      have value : (2:ZMod 19356973)^265164=((14528780:ℕ):ZMod 19356973) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (19356973-1)/1163=16644 by norm_num]
      have value : (2:ZMod 19356973)^16644=((7131562:ℕ):ZMod 19356973) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_20489611 : Nat.Prime 20489611 := by
  refine lucas_primality 20489611 (2 : ZMod 20489611) ?_ (fun q hq hd => ?_)
  · rw [show 20489611-1=20489610 by norm_num]
    reduce_mod_char
  · have e : 20489611-1 = [2^1, 3^1, 5^1, 367^1, 1861^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20489611-1)/2=10244805 by norm_num]
      have value : (2:ZMod 20489611)^10244805=((20489610:ℕ):ZMod 20489611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20489611-1)/3=6829870 by norm_num]
      have value : (2:ZMod 20489611)^6829870=((16433773:ℕ):ZMod 20489611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20489611-1)/5=4097922 by norm_num]
      have value : (2:ZMod 20489611)^4097922=((12619575:ℕ):ZMod 20489611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20489611-1)/367=55830 by norm_num]
      have value : (2:ZMod 20489611)^55830=((13881630:ℕ):ZMod 20489611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20489611-1)/1861=11010 by norm_num]
      have value : (2:ZMod 20489611)^11010=((6569884:ℕ):ZMod 20489611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_20758979 : Nat.Prime 20758979 := by
  refine lucas_primality 20758979 (2 : ZMod 20758979) ?_ (fun q hq hd => ?_)
  · rw [show 20758979-1=20758978 by norm_num]
    reduce_mod_char
  · have e : 20758979-1 = [2^1, 149^1, 69661^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20758979-1)/2=10379489 by norm_num]
      have value : (2:ZMod 20758979)^10379489=((20758978:ℕ):ZMod 20758979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20758979-1)/149=139322 by norm_num]
      have value : (2:ZMod 20758979)^139322=((827470:ℕ):ZMod 20758979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20758979-1)/69661=298 by norm_num]
      have value : (2:ZMod 20758979)^298=((405099:ℕ):ZMod 20758979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_21145067 : Nat.Prime 21145067 := by
  refine lucas_primality 21145067 (2 : ZMod 21145067) ?_ (fun q hq hd => ?_)
  · rw [show 21145067-1=21145066 by norm_num]
    reduce_mod_char
  · have e : 21145067-1 = [2^1, 67^1, 157799^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21145067-1)/2=10572533 by norm_num]
      have value : (2:ZMod 21145067)^10572533=((21145066:ℕ):ZMod 21145067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21145067-1)/67=315598 by norm_num]
      have value : (2:ZMod 21145067)^315598=((19221758:ℕ):ZMod 21145067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21145067-1)/157799=134 by norm_num]
      have value : (2:ZMod 21145067)^134=((11489042:ℕ):ZMod 21145067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_21305983 : Nat.Prime 21305983 := by
  refine lucas_primality 21305983 (3 : ZMod 21305983) ?_ (fun q hq hd => ?_)
  · rw [show 21305983-1=21305982 by norm_num]
    reduce_mod_char
  · have e : 21305983-1 = [2^1, 3^1, 281^1, 12637^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21305983-1)/2=10652991 by norm_num]
      have value : (3:ZMod 21305983)^10652991=((21305982:ℕ):ZMod 21305983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21305983-1)/3=7101994 by norm_num]
      have value : (3:ZMod 21305983)^7101994=((14238769:ℕ):ZMod 21305983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21305983-1)/281=75822 by norm_num]
      have value : (3:ZMod 21305983)^75822=((18325241:ℕ):ZMod 21305983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21305983-1)/12637=1686 by norm_num]
      have value : (3:ZMod 21305983)^1686=((8944333:ℕ):ZMod 21305983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_21900349 : Nat.Prime 21900349 := by
  refine lucas_primality 21900349 (2 : ZMod 21900349) ?_ (fun q hq hd => ?_)
  · rw [show 21900349-1=21900348 by norm_num]
    reduce_mod_char
  · have e : 21900349-1 = [2^2, 3^3, 199^1, 1019^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21900349-1)/2=10950174 by norm_num]
      have value : (2:ZMod 21900349)^10950174=((21900348:ℕ):ZMod 21900349) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21900349-1)/3=7300116 by norm_num]
      have value : (2:ZMod 21900349)^7300116=((8918288:ℕ):ZMod 21900349) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21900349-1)/199=110052 by norm_num]
      have value : (2:ZMod 21900349)^110052=((17874377:ℕ):ZMod 21900349) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21900349-1)/1019=21492 by norm_num]
      have value : (2:ZMod 21900349)^21492=((8645534:ℕ):ZMod 21900349) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_22945723 : Nat.Prime 22945723 := by
  refine lucas_primality 22945723 (5 : ZMod 22945723) ?_ (fun q hq hd => ?_)
  · rw [show 22945723-1=22945722 by norm_num]
    reduce_mod_char
  · have e : 22945723-1 = [2^1, 3^1, 103^1, 107^1, 347^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22945723-1)/2=11472861 by norm_num]
      have value : (5:ZMod 22945723)^11472861=((22945722:ℕ):ZMod 22945723) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22945723-1)/3=7648574 by norm_num]
      have value : (5:ZMod 22945723)^7648574=((10394719:ℕ):ZMod 22945723) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22945723-1)/103=222774 by norm_num]
      have value : (5:ZMod 22945723)^222774=((12646187:ℕ):ZMod 22945723) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22945723-1)/107=214446 by norm_num]
      have value : (5:ZMod 22945723)^214446=((3033042:ℕ):ZMod 22945723) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22945723-1)/347=66126 by norm_num]
      have value : (5:ZMod 22945723)^66126=((6795544:ℕ):ZMod 22945723) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_24642521 : Nat.Prime 24642521 := by
  refine lucas_primality 24642521 (3 : ZMod 24642521) ?_ (fun q hq hd => ?_)
  · rw [show 24642521-1=24642520 by norm_num]
    reduce_mod_char
  · have e : 24642521-1 = [2^3, 5^1, 7^1, 17^1, 31^1, 167^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/2=12321260 by norm_num]
      have value : (3:ZMod 24642521)^12321260=((24642520:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/5=4928504 by norm_num]
      have value : (3:ZMod 24642521)^4928504=((17361908:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/7=3520360 by norm_num]
      have value : (3:ZMod 24642521)^3520360=((17502065:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/17=1449560 by norm_num]
      have value : (3:ZMod 24642521)^1449560=((318617:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/31=794920 by norm_num]
      have value : (3:ZMod 24642521)^794920=((17976583:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24642521-1)/167=147560 by norm_num]
      have value : (3:ZMod 24642521)^147560=((21325186:ℕ):ZMod 24642521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_26713657 : Nat.Prime 26713657 := by
  refine lucas_primality 26713657 (5 : ZMod 26713657) ?_ (fun q hq hd => ?_)
  · rw [show 26713657-1=26713656 by norm_num]
    reduce_mod_char
  · have e : 26713657-1 = [2^3, 3^2, 311^1, 1193^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (26713657-1)/2=13356828 by norm_num]
      have value : (5:ZMod 26713657)^13356828=((26713656:ℕ):ZMod 26713657) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (26713657-1)/3=8904552 by norm_num]
      have value : (5:ZMod 26713657)^8904552=((15548324:ℕ):ZMod 26713657) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (26713657-1)/311=85896 by norm_num]
      have value : (5:ZMod 26713657)^85896=((3334245:ℕ):ZMod 26713657) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (26713657-1)/1193=22392 by norm_num]
      have value : (5:ZMod 26713657)^22392=((15156532:ℕ):ZMod 26713657) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_27311743 : Nat.Prime 27311743 := by
  refine lucas_primality 27311743 (5 : ZMod 27311743) ?_ (fun q hq hd => ?_)
  · rw [show 27311743-1=27311742 by norm_num]
    reduce_mod_char
  · have e : 27311743-1 = [2^1, 3^5, 56197^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27311743-1)/2=13655871 by norm_num]
      have value : (5:ZMod 27311743)^13655871=((27311742:ℕ):ZMod 27311743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27311743-1)/3=9103914 by norm_num]
      have value : (5:ZMod 27311743)^9103914=((15751244:ℕ):ZMod 27311743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27311743-1)/56197=486 by norm_num]
      have value : (5:ZMod 27311743)^486=((7343500:ℕ):ZMod 27311743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_27547673 : Nat.Prime 27547673 := by
  refine lucas_primality 27547673 (5 : ZMod 27547673) ?_ (fun q hq hd => ?_)
  · rw [show 27547673-1=27547672 by norm_num]
    reduce_mod_char
  · have e : 27547673-1 = [2^3, 263^1, 13093^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27547673-1)/2=13773836 by norm_num]
      have value : (5:ZMod 27547673)^13773836=((27547672:ℕ):ZMod 27547673) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27547673-1)/263=104744 by norm_num]
      have value : (5:ZMod 27547673)^104744=((14986044:ℕ):ZMod 27547673) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27547673-1)/13093=2104 by norm_num]
      have value : (5:ZMod 27547673)^2104=((23156955:ℕ):ZMod 27547673) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_27965417 : Nat.Prime 27965417 := by
  refine lucas_primality 27965417 (6 : ZMod 27965417) ?_ (fun q hq hd => ?_)
  · rw [show 27965417-1=27965416 by norm_num]
    reduce_mod_char
  · have e : 27965417-1 = [2^3, 19^1, 251^1, 733^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27965417-1)/2=13982708 by norm_num]
      have value : (6:ZMod 27965417)^13982708=((27965416:ℕ):ZMod 27965417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27965417-1)/19=1471864 by norm_num]
      have value : (6:ZMod 27965417)^1471864=((10642376:ℕ):ZMod 27965417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27965417-1)/251=111416 by norm_num]
      have value : (6:ZMod 27965417)^111416=((14712532:ℕ):ZMod 27965417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (27965417-1)/733=38152 by norm_num]
      have value : (6:ZMod 27965417)^38152=((21611234:ℕ):ZMod 27965417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_29680471 : Nat.Prime 29680471 := by
  refine lucas_primality 29680471 (6 : ZMod 29680471) ?_ (fun q hq hd => ?_)
  · rw [show 29680471-1=29680470 by norm_num]
    reduce_mod_char
  · have e : 29680471-1 = [2^1, 3^2, 5^1, 17^1, 19^1, 1021^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/2=14840235 by norm_num]
      have value : (6:ZMod 29680471)^14840235=((29680470:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/3=9893490 by norm_num]
      have value : (6:ZMod 29680471)^9893490=((13632254:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/5=5936094 by norm_num]
      have value : (6:ZMod 29680471)^5936094=((1437538:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/17=1745910 by norm_num]
      have value : (6:ZMod 29680471)^1745910=((938057:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/19=1562130 by norm_num]
      have value : (6:ZMod 29680471)^1562130=((23865588:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (29680471-1)/1021=29070 by norm_num]
      have value : (6:ZMod 29680471)^29070=((15453254:ℕ):ZMod 29680471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_30118519 : Nat.Prime 30118519 := by
  refine lucas_primality 30118519 (13 : ZMod 30118519) ?_ (fun q hq hd => ?_)
  · rw [show 30118519-1=30118518 by norm_num]
    reduce_mod_char
  · have e : 30118519-1 = [2^1, 3^2, 37^1, 41^1, 1103^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30118519-1)/2=15059259 by norm_num]
      have value : (13:ZMod 30118519)^15059259=((30118518:ℕ):ZMod 30118519) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30118519-1)/3=10039506 by norm_num]
      have value : (13:ZMod 30118519)^10039506=((12209953:ℕ):ZMod 30118519) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30118519-1)/37=814014 by norm_num]
      have value : (13:ZMod 30118519)^814014=((2692337:ℕ):ZMod 30118519) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30118519-1)/41=734598 by norm_num]
      have value : (13:ZMod 30118519)^734598=((27257450:ℕ):ZMod 30118519) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30118519-1)/1103=27306 by norm_num]
      have value : (13:ZMod 30118519)^27306=((3357457:ℕ):ZMod 30118519) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_30622633 : Nat.Prime 30622633 := by
  refine lucas_primality 30622633 (5 : ZMod 30622633) ?_ (fun q hq hd => ?_)
  · rw [show 30622633-1=30622632 by norm_num]
    reduce_mod_char
  · have e : 30622633-1 = [2^3, 3^1, 499^1, 2557^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30622633-1)/2=15311316 by norm_num]
      have value : (5:ZMod 30622633)^15311316=((30622632:ℕ):ZMod 30622633) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30622633-1)/3=10207544 by norm_num]
      have value : (5:ZMod 30622633)^10207544=((17211220:ℕ):ZMod 30622633) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30622633-1)/499=61368 by norm_num]
      have value : (5:ZMod 30622633)^61368=((23055340:ℕ):ZMod 30622633) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30622633-1)/2557=11976 by norm_num]
      have value : (5:ZMod 30622633)^11976=((27200045:ℕ):ZMod 30622633) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_30867787 : Nat.Prime 30867787 := by
  refine lucas_primality 30867787 (2 : ZMod 30867787) ?_ (fun q hq hd => ?_)
  · rw [show 30867787-1=30867786 by norm_num]
    reduce_mod_char
  · have e : 30867787-1 = [2^1, 3^2, 1249^1, 1373^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30867787-1)/2=15433893 by norm_num]
      have value : (2:ZMod 30867787)^15433893=((30867786:ℕ):ZMod 30867787) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30867787-1)/3=10289262 by norm_num]
      have value : (2:ZMod 30867787)^10289262=((1682532:ℕ):ZMod 30867787) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30867787-1)/1249=24714 by norm_num]
      have value : (2:ZMod 30867787)^24714=((7968991:ℕ):ZMod 30867787) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30867787-1)/1373=22482 by norm_num]
      have value : (2:ZMod 30867787)^22482=((8153709:ℕ):ZMod 30867787) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_31194391 : Nat.Prime 31194391 := by
  refine lucas_primality 31194391 (3 : ZMod 31194391) ?_ (fun q hq hd => ?_)
  · rw [show 31194391-1=31194390 by norm_num]
    reduce_mod_char
  · have e : 31194391-1 = [2^1, 3^1, 5^1, 19^1, 54727^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31194391-1)/2=15597195 by norm_num]
      have value : (3:ZMod 31194391)^15597195=((31194390:ℕ):ZMod 31194391) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31194391-1)/3=10398130 by norm_num]
      have value : (3:ZMod 31194391)^10398130=((21967520:ℕ):ZMod 31194391) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31194391-1)/5=6238878 by norm_num]
      have value : (3:ZMod 31194391)^6238878=((30751554:ℕ):ZMod 31194391) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31194391-1)/19=1641810 by norm_num]
      have value : (3:ZMod 31194391)^1641810=((12524382:ℕ):ZMod 31194391) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31194391-1)/54727=570 by norm_num]
      have value : (3:ZMod 31194391)^570=((20647047:ℕ):ZMod 31194391) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_38435203 : Nat.Prime 38435203 := by
  refine lucas_primality 38435203 (3 : ZMod 38435203) ?_ (fun q hq hd => ?_)
  · rw [show 38435203-1=38435202 by norm_num]
    reduce_mod_char
  · have e : 38435203-1 = [2^1, 3^3, 13^1, 54751^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38435203-1)/2=19217601 by norm_num]
      have value : (3:ZMod 38435203)^19217601=((38435202:ℕ):ZMod 38435203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38435203-1)/3=12811734 by norm_num]
      have value : (3:ZMod 38435203)^12811734=((10396174:ℕ):ZMod 38435203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38435203-1)/13=2956554 by norm_num]
      have value : (3:ZMod 38435203)^2956554=((1434190:ℕ):ZMod 38435203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38435203-1)/54751=702 by norm_num]
      have value : (3:ZMod 38435203)^702=((31952779:ℕ):ZMod 38435203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_38653507 : Nat.Prime 38653507 := by
  refine lucas_primality 38653507 (2 : ZMod 38653507) ?_ (fun q hq hd => ?_)
  · rw [show 38653507-1=38653506 by norm_num]
    reduce_mod_char
  · have e : 38653507-1 = [2^1, 3^2, 67^1, 32051^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38653507-1)/2=19326753 by norm_num]
      have value : (2:ZMod 38653507)^19326753=((38653506:ℕ):ZMod 38653507) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38653507-1)/3=12884502 by norm_num]
      have value : (2:ZMod 38653507)^12884502=((7485592:ℕ):ZMod 38653507) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38653507-1)/67=576918 by norm_num]
      have value : (2:ZMod 38653507)^576918=((16552295:ℕ):ZMod 38653507) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38653507-1)/32051=1206 by norm_num]
      have value : (2:ZMod 38653507)^1206=((17583134:ℕ):ZMod 38653507) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_40979221 : Nat.Prime 40979221 := by
  refine lucas_primality 40979221 (2 : ZMod 40979221) ?_ (fun q hq hd => ?_)
  · rw [show 40979221-1=40979220 by norm_num]
    reduce_mod_char
  · have e : 40979221-1 = [2^2, 3^1, 5^1, 367^1, 1861^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40979221-1)/2=20489610 by norm_num]
      have value : (2:ZMod 40979221)^20489610=((40979220:ℕ):ZMod 40979221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40979221-1)/3=13659740 by norm_num]
      have value : (2:ZMod 40979221)^13659740=((8197124:ℕ):ZMod 40979221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40979221-1)/5=8195844 by norm_num]
      have value : (2:ZMod 40979221)^8195844=((33568213:ℕ):ZMod 40979221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40979221-1)/367=111660 by norm_num]
      have value : (2:ZMod 40979221)^111660=((24751883:ℕ):ZMod 40979221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40979221-1)/1861=22020 by norm_num]
      have value : (2:ZMod 40979221)^22020=((24007083:ℕ):ZMod 40979221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_44834653 : Nat.Prime 44834653 := by
  refine lucas_primality 44834653 (5 : ZMod 44834653) ?_ (fun q hq hd => ?_)
  · rw [show 44834653-1=44834652 by norm_num]
    reduce_mod_char
  · have e : 44834653-1 = [2^2, 3^2, 1109^1, 1123^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44834653-1)/2=22417326 by norm_num]
      have value : (5:ZMod 44834653)^22417326=((44834652:ℕ):ZMod 44834653) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44834653-1)/3=14944884 by norm_num]
      have value : (5:ZMod 44834653)^14944884=((6908601:ℕ):ZMod 44834653) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44834653-1)/1109=40428 by norm_num]
      have value : (5:ZMod 44834653)^40428=((12545837:ℕ):ZMod 44834653) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44834653-1)/1123=39924 by norm_num]
      have value : (5:ZMod 44834653)^39924=((41747105:ℕ):ZMod 44834653) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_45429001 : Nat.Prime 45429001 := by
  refine lucas_primality 45429001 (17 : ZMod 45429001) ?_ (fun q hq hd => ?_)
  · rw [show 45429001-1=45429000 by norm_num]
    reduce_mod_char
  · have e : 45429001-1 = [2^3, 3^1, 5^3, 19^1, 797^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (45429001-1)/2=22714500 by norm_num]
      have value : (17:ZMod 45429001)^22714500=((45429000:ℕ):ZMod 45429001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (45429001-1)/3=15143000 by norm_num]
      have value : (17:ZMod 45429001)^15143000=((10886536:ℕ):ZMod 45429001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (45429001-1)/5=9085800 by norm_num]
      have value : (17:ZMod 45429001)^9085800=((23459849:ℕ):ZMod 45429001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (45429001-1)/19=2391000 by norm_num]
      have value : (17:ZMod 45429001)^2391000=((42313085:ℕ):ZMod 45429001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (45429001-1)/797=57000 by norm_num]
      have value : (17:ZMod 45429001)^57000=((3483434:ℕ):ZMod 45429001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_49285043 : Nat.Prime 49285043 := by
  refine lucas_primality 49285043 (2 : ZMod 49285043) ?_ (fun q hq hd => ?_)
  · rw [show 49285043-1=49285042 by norm_num]
    reduce_mod_char
  · have e : 49285043-1 = [2^1, 24642521^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49285043-1)/2=24642521 by norm_num]
      have value : (2:ZMod 49285043)^24642521=((49285042:ℕ):ZMod 49285043) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_24642521).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49285043-1)/24642521=2 by norm_num]
      have value : (2:ZMod 49285043)^2=((4:ℕ):ZMod 49285043) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_49569097 : Nat.Prime 49569097 := by
  refine lucas_primality 49569097 (5 : ZMod 49569097) ?_ (fun q hq hd => ?_)
  · rw [show 49569097-1=49569096 by norm_num]
    reduce_mod_char
  · have e : 49569097-1 = [2^3, 3^1, 2065379^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49569097-1)/2=24784548 by norm_num]
      have value : (5:ZMod 49569097)^24784548=((49569096:ℕ):ZMod 49569097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49569097-1)/3=16523032 by norm_num]
      have value : (5:ZMod 49569097)^16523032=((20524079:ℕ):ZMod 49569097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2065379).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49569097-1)/2065379=24 by norm_num]
      have value : (5:ZMod 49569097)^24=((7245718:ℕ):ZMod 49569097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_52430569 : Nat.Prime 52430569 := by
  refine lucas_primality 52430569 (19 : ZMod 52430569) ?_ (fun q hq hd => ?_)
  · rw [show 52430569-1=52430568 by norm_num]
    reduce_mod_char
  · have e : 52430569-1 = [2^3, 3^1, 47^1, 53^1, 877^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52430569-1)/2=26215284 by norm_num]
      have value : (19:ZMod 52430569)^26215284=((52430568:ℕ):ZMod 52430569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52430569-1)/3=17476856 by norm_num]
      have value : (19:ZMod 52430569)^17476856=((37419668:ℕ):ZMod 52430569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52430569-1)/47=1115544 by norm_num]
      have value : (19:ZMod 52430569)^1115544=((30361068:ℕ):ZMod 52430569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52430569-1)/53=989256 by norm_num]
      have value : (19:ZMod 52430569)^989256=((41811398:ℕ):ZMod 52430569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52430569-1)/877=59784 by norm_num]
      have value : (19:ZMod 52430569)^59784=((49004205:ℕ):ZMod 52430569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_56885869 : Nat.Prime 56885869 := by
  refine lucas_primality 56885869 (7 : ZMod 56885869) ?_ (fun q hq hd => ?_)
  · rw [show 56885869-1=56885868 by norm_num]
    reduce_mod_char
  · have e : 56885869-1 = [2^2, 3^3, 13^1, 31^1, 1307^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56885869-1)/2=28442934 by norm_num]
      have value : (7:ZMod 56885869)^28442934=((56885868:ℕ):ZMod 56885869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56885869-1)/3=18961956 by norm_num]
      have value : (7:ZMod 56885869)^18961956=((6738491:ℕ):ZMod 56885869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56885869-1)/13=4375836 by norm_num]
      have value : (7:ZMod 56885869)^4375836=((51239568:ℕ):ZMod 56885869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56885869-1)/31=1835028 by norm_num]
      have value : (7:ZMod 56885869)^1835028=((39534514:ℕ):ZMod 56885869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56885869-1)/1307=43524 by norm_num]
      have value : (7:ZMod 56885869)^43524=((39736764:ℕ):ZMod 56885869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_62896579 : Nat.Prime 62896579 := by
  refine lucas_primality 62896579 (7 : ZMod 62896579) ?_ (fun q hq hd => ?_)
  · rw [show 62896579-1=62896578 by norm_num]
    reduce_mod_char
  · have e : 62896579-1 = [2^1, 3^1, 1979^1, 5297^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (62896579-1)/2=31448289 by norm_num]
      have value : (7:ZMod 62896579)^31448289=((62896578:ℕ):ZMod 62896579) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (62896579-1)/3=20965526 by norm_num]
      have value : (7:ZMod 62896579)^20965526=((19049336:ℕ):ZMod 62896579) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (62896579-1)/1979=31782 by norm_num]
      have value : (7:ZMod 62896579)^31782=((53086090:ℕ):ZMod 62896579) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (62896579-1)/5297=11874 by norm_num]
      have value : (7:ZMod 62896579)^11874=((37604443:ℕ):ZMod 62896579) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_70559443 : Nat.Prime 70559443 := by
  refine lucas_primality 70559443 (2 : ZMod 70559443) ?_ (fun q hq hd => ?_)
  · rw [show 70559443-1=70559442 by norm_num]
    reduce_mod_char
  · have e : 70559443-1 = [2^1, 3^2, 41^1, 67^1, 1427^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70559443-1)/2=35279721 by norm_num]
      have value : (2:ZMod 70559443)^35279721=((70559442:ℕ):ZMod 70559443) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70559443-1)/3=23519814 by norm_num]
      have value : (2:ZMod 70559443)^23519814=((57462224:ℕ):ZMod 70559443) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70559443-1)/41=1720962 by norm_num]
      have value : (2:ZMod 70559443)^1720962=((5304821:ℕ):ZMod 70559443) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70559443-1)/67=1053126 by norm_num]
      have value : (2:ZMod 70559443)^1053126=((24849214:ℕ):ZMod 70559443) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70559443-1)/1427=49446 by norm_num]
      have value : (2:ZMod 70559443)^49446=((15226965:ℕ):ZMod 70559443) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_71468743 : Nat.Prime 71468743 := by
  refine lucas_primality 71468743 (5 : ZMod 71468743) ?_ (fun q hq hd => ?_)
  · rw [show 71468743-1=71468742 by norm_num]
    reduce_mod_char
  · have e : 71468743-1 = [2^1, 3^1, 71^1, 127^1, 1321^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71468743-1)/2=35734371 by norm_num]
      have value : (5:ZMod 71468743)^35734371=((71468742:ℕ):ZMod 71468743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71468743-1)/3=23822914 by norm_num]
      have value : (5:ZMod 71468743)^23822914=((50040573:ℕ):ZMod 71468743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71468743-1)/71=1006602 by norm_num]
      have value : (5:ZMod 71468743)^1006602=((58348551:ℕ):ZMod 71468743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71468743-1)/127=562746 by norm_num]
      have value : (5:ZMod 71468743)^562746=((25064132:ℕ):ZMod 71468743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71468743-1)/1321=54102 by norm_num]
      have value : (5:ZMod 71468743)^54102=((55597526:ℕ):ZMod 71468743) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_72839617 : Nat.Prime 72839617 := by
  refine lucas_primality 72839617 (10 : ZMod 72839617) ?_ (fun q hq hd => ?_)
  · rw [show 72839617-1=72839616 by norm_num]
    reduce_mod_char
  · have e : 72839617-1 = [2^6, 3^1, 19^1, 41^1, 487^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72839617-1)/2=36419808 by norm_num]
      have value : (10:ZMod 72839617)^36419808=((72839616:ℕ):ZMod 72839617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72839617-1)/3=24279872 by norm_num]
      have value : (10:ZMod 72839617)^24279872=((64700034:ℕ):ZMod 72839617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72839617-1)/19=3833664 by norm_num]
      have value : (10:ZMod 72839617)^3833664=((18263219:ℕ):ZMod 72839617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72839617-1)/41=1776576 by norm_num]
      have value : (10:ZMod 72839617)^1776576=((55372828:ℕ):ZMod 72839617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72839617-1)/487=149568 by norm_num]
      have value : (10:ZMod 72839617)^149568=((45325516:ℕ):ZMod 72839617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_78346369 : Nat.Prime 78346369 := by
  refine lucas_primality 78346369 (7 : ZMod 78346369) ?_ (fun q hq hd => ?_)
  · rw [show 78346369-1=78346368 by norm_num]
    reduce_mod_char
  · have e : 78346369-1 = [2^7, 3^2, 47^1, 1447^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (78346369-1)/2=39173184 by norm_num]
      have value : (7:ZMod 78346369)^39173184=((78346368:ℕ):ZMod 78346369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (78346369-1)/3=26115456 by norm_num]
      have value : (7:ZMod 78346369)^26115456=((64287543:ℕ):ZMod 78346369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (78346369-1)/47=1666944 by norm_num]
      have value : (7:ZMod 78346369)^1666944=((57291877:ℕ):ZMod 78346369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (78346369-1)/1447=54144 by norm_num]
      have value : (7:ZMod 78346369)^54144=((18169929:ℕ):ZMod 78346369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_82111453 : Nat.Prime 82111453 := by
  refine lucas_primality 82111453 (2 : ZMod 82111453) ?_ (fun q hq hd => ?_)
  · rw [show 82111453-1=82111452 by norm_num]
    reduce_mod_char
  · have e : 82111453-1 = [2^2, 3^1, 6842621^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (82111453-1)/2=41055726 by norm_num]
      have value : (2:ZMod 82111453)^41055726=((82111452:ℕ):ZMod 82111453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (82111453-1)/3=27370484 by norm_num]
      have value : (2:ZMod 82111453)^27370484=((37777243:ℕ):ZMod 82111453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6842621).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (82111453-1)/6842621=12 by norm_num]
      have value : (2:ZMod 82111453)^12=((4096:ℕ):ZMod 82111453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_90631481 : Nat.Prime 90631481 := by
  refine lucas_primality 90631481 (6 : ZMod 90631481) ?_ (fun q hq hd => ?_)
  · rw [show 90631481-1=90631480 by norm_num]
    reduce_mod_char
  · have e : 90631481-1 = [2^3, 5^1, 269^1, 8423^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (90631481-1)/2=45315740 by norm_num]
      have value : (6:ZMod 90631481)^45315740=((90631480:ℕ):ZMod 90631481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (90631481-1)/5=18126296 by norm_num]
      have value : (6:ZMod 90631481)^18126296=((29275875:ℕ):ZMod 90631481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (90631481-1)/269=336920 by norm_num]
      have value : (6:ZMod 90631481)^336920=((38072955:ℕ):ZMod 90631481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (90631481-1)/8423=10760 by norm_num]
      have value : (6:ZMod 90631481)^10760=((38066851:ℕ):ZMod 90631481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_93638581 : Nat.Prime 93638581 := by
  refine lucas_primality 93638581 (10 : ZMod 93638581) ?_ (fun q hq hd => ?_)
  · rw [show 93638581-1=93638580 by norm_num]
    reduce_mod_char
  · have e : 93638581-1 = [2^2, 3^1, 5^1, 7^1, 113^1, 1973^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/2=46819290 by norm_num]
      have value : (10:ZMod 93638581)^46819290=((93638580:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/3=31212860 by norm_num]
      have value : (10:ZMod 93638581)^31212860=((5460293:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/5=18727716 by norm_num]
      have value : (10:ZMod 93638581)^18727716=((68399495:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/7=13376940 by norm_num]
      have value : (10:ZMod 93638581)^13376940=((4098447:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/113=828660 by norm_num]
      have value : (10:ZMod 93638581)^828660=((92158179:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93638581-1)/1973=47460 by norm_num]
      have value : (10:ZMod 93638581)^47460=((35364674:ℕ):ZMod 93638581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_99379601 : Nat.Prime 99379601 := by
  refine lucas_primality 99379601 (3 : ZMod 99379601) ?_ (fun q hq hd => ?_)
  · rw [show 99379601-1=99379600 by norm_num]
    reduce_mod_char
  · have e : 99379601-1 = [2^4, 5^2, 59^1, 4211^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99379601-1)/2=49689800 by norm_num]
      have value : (3:ZMod 99379601)^49689800=((99379600:ℕ):ZMod 99379601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99379601-1)/5=19875920 by norm_num]
      have value : (3:ZMod 99379601)^19875920=((42588421:ℕ):ZMod 99379601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99379601-1)/59=1684400 by norm_num]
      have value : (3:ZMod 99379601)^1684400=((11511239:ℕ):ZMod 99379601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99379601-1)/4211=23600 by norm_num]
      have value : (3:ZMod 99379601)^23600=((88870277:ℕ):ZMod 99379601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_101387687 : Nat.Prime 101387687 := by
  refine lucas_primality 101387687 (5 : ZMod 101387687) ?_ (fun q hq hd => ?_)
  · rw [show 101387687-1=101387686 by norm_num]
    reduce_mod_char
  · have e : 101387687-1 = [2^1, 19^1, 2668097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101387687-1)/2=50693843 by norm_num]
      have value : (5:ZMod 101387687)^50693843=((101387686:ℕ):ZMod 101387687) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101387687-1)/19=5336194 by norm_num]
      have value : (5:ZMod 101387687)^5336194=((1951929:ℕ):ZMod 101387687) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2668097).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101387687-1)/2668097=38 by norm_num]
      have value : (5:ZMod 101387687)^38=((45820700:ℕ):ZMod 101387687) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_102487417 : Nat.Prime 102487417 := by
  refine lucas_primality 102487417 (10 : ZMod 102487417) ?_ (fun q hq hd => ?_)
  · rw [show 102487417-1=102487416 by norm_num]
    reduce_mod_char
  · have e : 102487417-1 = [2^3, 3^1, 89^1, 47981^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (102487417-1)/2=51243708 by norm_num]
      have value : (10:ZMod 102487417)^51243708=((102487416:ℕ):ZMod 102487417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (102487417-1)/3=34162472 by norm_num]
      have value : (10:ZMod 102487417)^34162472=((79267532:ℕ):ZMod 102487417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (102487417-1)/89=1151544 by norm_num]
      have value : (10:ZMod 102487417)^1151544=((85737942:ℕ):ZMod 102487417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (102487417-1)/47981=2136 by norm_num]
      have value : (10:ZMod 102487417)^2136=((65554067:ℕ):ZMod 102487417) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_103199531 : Nat.Prime 103199531 := by
  refine lucas_primality 103199531 (2 : ZMod 103199531) ?_ (fun q hq hd => ?_)
  · rw [show 103199531-1=103199530 by norm_num]
    reduce_mod_char
  · have e : 103199531-1 = [2^1, 5^1, 7^1, 569^1, 2591^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (103199531-1)/2=51599765 by norm_num]
      have value : (2:ZMod 103199531)^51599765=((103199530:ℕ):ZMod 103199531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (103199531-1)/5=20639906 by norm_num]
      have value : (2:ZMod 103199531)^20639906=((102206248:ℕ):ZMod 103199531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (103199531-1)/7=14742790 by norm_num]
      have value : (2:ZMod 103199531)^14742790=((4079811:ℕ):ZMod 103199531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (103199531-1)/569=181370 by norm_num]
      have value : (2:ZMod 103199531)^181370=((50854831:ℕ):ZMod 103199531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (103199531-1)/2591=39830 by norm_num]
      have value : (2:ZMod 103199531)^39830=((101232837:ℕ):ZMod 103199531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_104241997 : Nat.Prime 104241997 := by
  refine lucas_primality 104241997 (5 : ZMod 104241997) ?_ (fun q hq hd => ?_)
  · rw [show 104241997-1=104241996 by norm_num]
    reduce_mod_char
  · have e : 104241997-1 = [2^2, 3^2, 1201^1, 2411^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (104241997-1)/2=52120998 by norm_num]
      have value : (5:ZMod 104241997)^52120998=((104241996:ℕ):ZMod 104241997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (104241997-1)/3=34747332 by norm_num]
      have value : (5:ZMod 104241997)^34747332=((97062464:ℕ):ZMod 104241997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (104241997-1)/1201=86796 by norm_num]
      have value : (5:ZMod 104241997)^86796=((21850657:ℕ):ZMod 104241997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (104241997-1)/2411=43236 by norm_num]
      have value : (5:ZMod 104241997)^43236=((84588582:ℕ):ZMod 104241997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_113771839 : Nat.Prime 113771839 := by
  refine lucas_primality 113771839 (6 : ZMod 113771839) ?_ (fun q hq hd => ?_)
  · rw [show 113771839-1=113771838 by norm_num]
    reduce_mod_char
  · have e : 113771839-1 = [2^1, 3^1, 1237^1, 15329^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (113771839-1)/2=56885919 by norm_num]
      have value : (6:ZMod 113771839)^56885919=((113771838:ℕ):ZMod 113771839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (113771839-1)/3=37923946 by norm_num]
      have value : (6:ZMod 113771839)^37923946=((55745301:ℕ):ZMod 113771839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (113771839-1)/1237=91974 by norm_num]
      have value : (6:ZMod 113771839)^91974=((96528291:ℕ):ZMod 113771839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (113771839-1)/15329=7422 by norm_num]
      have value : (6:ZMod 113771839)^7422=((56799355:ℕ):ZMod 113771839) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_129226093 : Nat.Prime 129226093 := by
  refine lucas_primality 129226093 (2 : ZMod 129226093) ?_ (fun q hq hd => ?_)
  · rw [show 129226093-1=129226092 by norm_num]
    reduce_mod_char
  · have e : 129226093-1 = [2^2, 3^1, 10768841^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129226093-1)/2=64613046 by norm_num]
      have value : (2:ZMod 129226093)^64613046=((129226092:ℕ):ZMod 129226093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129226093-1)/3=43075364 by norm_num]
      have value : (2:ZMod 129226093)^43075364=((123195742:ℕ):ZMod 129226093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_10768841).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129226093-1)/10768841=12 by norm_num]
      have value : (2:ZMod 129226093)^12=((4096:ℕ):ZMod 129226093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_129399547 : Nat.Prime 129399547 := by
  refine lucas_primality 129399547 (3 : ZMod 129399547) ?_ (fun q hq hd => ?_)
  · rw [show 129399547-1=129399546 by norm_num]
    reduce_mod_char
  · have e : 129399547-1 = [2^1, 3^1, 17^1, 1268623^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129399547-1)/2=64699773 by norm_num]
      have value : (3:ZMod 129399547)^64699773=((129399546:ℕ):ZMod 129399547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129399547-1)/3=43133182 by norm_num]
      have value : (3:ZMod 129399547)^43133182=((16880955:ℕ):ZMod 129399547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129399547-1)/17=7611738 by norm_num]
      have value : (3:ZMod 129399547)^7611738=((13175120:ℕ):ZMod 129399547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (129399547-1)/1268623=102 by norm_num]
      have value : (3:ZMod 129399547)^102=((73520411:ℕ):ZMod 129399547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_144348067 : Nat.Prime 144348067 := by
  refine lucas_primality 144348067 (3 : ZMod 144348067) ?_ (fun q hq hd => ?_)
  · rw [show 144348067-1=144348066 by norm_num]
    reduce_mod_char
  · have e : 144348067-1 = [2^1, 3^2, 8019337^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (144348067-1)/2=72174033 by norm_num]
      have value : (3:ZMod 144348067)^72174033=((144348066:ℕ):ZMod 144348067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (144348067-1)/3=48116022 by norm_num]
      have value : (3:ZMod 144348067)^48116022=((105943344:ℕ):ZMod 144348067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8019337).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (144348067-1)/8019337=18 by norm_num]
      have value : (3:ZMod 144348067)^18=((98724355:ℕ):ZMod 144348067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_156828593 : Nat.Prime 156828593 := by
  refine lucas_primality 156828593 (3 : ZMod 156828593) ?_ (fun q hq hd => ?_)
  · rw [show 156828593-1=156828592 by norm_num]
    reduce_mod_char
  · have e : 156828593-1 = [2^4, 311^1, 31517^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156828593-1)/2=78414296 by norm_num]
      have value : (3:ZMod 156828593)^78414296=((156828592:ℕ):ZMod 156828593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156828593-1)/311=504272 by norm_num]
      have value : (3:ZMod 156828593)^504272=((84040429:ℕ):ZMod 156828593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156828593-1)/31517=4976 by norm_num]
      have value : (3:ZMod 156828593)^4976=((76114231:ℕ):ZMod 156828593) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_160000609 : Nat.Prime 160000609 := by
  refine lucas_primality 160000609 (11 : ZMod 160000609) ?_ (fun q hq hd => ?_)
  · rw [show 160000609-1=160000608 by norm_num]
    reduce_mod_char
  · have e : 160000609-1 = [2^5, 3^1, 887^1, 1879^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (160000609-1)/2=80000304 by norm_num]
      have value : (11:ZMod 160000609)^80000304=((160000608:ℕ):ZMod 160000609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (160000609-1)/3=53333536 by norm_num]
      have value : (11:ZMod 160000609)^53333536=((115048319:ℕ):ZMod 160000609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (160000609-1)/887=180384 by norm_num]
      have value : (11:ZMod 160000609)^180384=((13095502:ℕ):ZMod 160000609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (160000609-1)/1879=85152 by norm_num]
      have value : (11:ZMod 160000609)^85152=((117306011:ℕ):ZMod 160000609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_167587561 : Nat.Prime 167587561 := by
  refine lucas_primality 167587561 (17 : ZMod 167587561) ?_ (fun q hq hd => ?_)
  · rw [show 167587561-1=167587560 by norm_num]
    reduce_mod_char
  · have e : 167587561-1 = [2^3, 3^2, 5^1, 7^1, 73^1, 911^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/2=83793780 by norm_num]
      have value : (17:ZMod 167587561)^83793780=((167587560:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/3=55862520 by norm_num]
      have value : (17:ZMod 167587561)^55862520=((162034820:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/5=33517512 by norm_num]
      have value : (17:ZMod 167587561)^33517512=((87790027:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/7=23941080 by norm_num]
      have value : (17:ZMod 167587561)^23941080=((77735656:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/73=2295720 by norm_num]
      have value : (17:ZMod 167587561)^2295720=((95422904:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167587561-1)/911=183960 by norm_num]
      have value : (17:ZMod 167587561)^183960=((97157539:ℕ):ZMod 167587561) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_221382671 : Nat.Prime 221382671 := by
  refine lucas_primality 221382671 (11 : ZMod 221382671) ?_ (fun q hq hd => ?_)
  · rw [show 221382671-1=221382670 by norm_num]
    reduce_mod_char
  · have e : 221382671-1 = [2^1, 5^1, 17^2, 76603^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (221382671-1)/2=110691335 by norm_num]
      have value : (11:ZMod 221382671)^110691335=((221382670:ℕ):ZMod 221382671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (221382671-1)/5=44276534 by norm_num]
      have value : (11:ZMod 221382671)^44276534=((111999418:ℕ):ZMod 221382671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (221382671-1)/17=13022510 by norm_num]
      have value : (11:ZMod 221382671)^13022510=((85933124:ℕ):ZMod 221382671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (221382671-1)/76603=2890 by norm_num]
      have value : (11:ZMod 221382671)^2890=((17107163:ℕ):ZMod 221382671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_229457231 : Nat.Prime 229457231 := by
  refine lucas_primality 229457231 (11 : ZMod 229457231) ?_ (fun q hq hd => ?_)
  · rw [show 229457231-1=229457230 by norm_num]
    reduce_mod_char
  · have e : 229457231-1 = [2^1, 5^1, 22945723^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (229457231-1)/2=114728615 by norm_num]
      have value : (11:ZMod 229457231)^114728615=((229457230:ℕ):ZMod 229457231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (229457231-1)/5=45891446 by norm_num]
      have value : (11:ZMod 229457231)^45891446=((18778481:ℕ):ZMod 229457231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_22945723).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (229457231-1)/22945723=10 by norm_num]
      have value : (11:ZMod 229457231)^10=((8757498:ℕ):ZMod 229457231) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_244153589 : Nat.Prime 244153589 := by
  refine lucas_primality 244153589 (2 : ZMod 244153589) ?_ (fun q hq hd => ?_)
  · rw [show 244153589-1=244153588 by norm_num]
    reduce_mod_char
  · have e : 244153589-1 = [2^2, 7^1, 8719771^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (244153589-1)/2=122076794 by norm_num]
      have value : (2:ZMod 244153589)^122076794=((244153588:ℕ):ZMod 244153589) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (244153589-1)/7=34879084 by norm_num]
      have value : (2:ZMod 244153589)^34879084=((134515089:ℕ):ZMod 244153589) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8719771).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (244153589-1)/8719771=28 by norm_num]
      have value : (2:ZMod 244153589)^28=((24281867:ℕ):ZMod 244153589) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_276828863 : Nat.Prime 276828863 := by
  refine lucas_primality 276828863 (5 : ZMod 276828863) ?_ (fun q hq hd => ?_)
  · rw [show 276828863-1=276828862 by norm_num]
    reduce_mod_char
  · have e : 276828863-1 = [2^1, 4517^1, 30643^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276828863-1)/2=138414431 by norm_num]
      have value : (5:ZMod 276828863)^138414431=((276828862:ℕ):ZMod 276828863) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276828863-1)/4517=61286 by norm_num]
      have value : (5:ZMod 276828863)^61286=((140067833:ℕ):ZMod 276828863) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276828863-1)/30643=9034 by norm_num]
      have value : (5:ZMod 276828863)^9034=((11517153:ℕ):ZMod 276828863) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_285070859 : Nat.Prime 285070859 := by
  refine lucas_primality 285070859 (2 : ZMod 285070859) ?_ (fun q hq hd => ?_)
  · rw [show 285070859-1=285070858 by norm_num]
    reduce_mod_char
  · have e : 285070859-1 = [2^1, 17^1, 1601^1, 5237^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (285070859-1)/2=142535429 by norm_num]
      have value : (2:ZMod 285070859)^142535429=((285070858:ℕ):ZMod 285070859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (285070859-1)/17=16768874 by norm_num]
      have value : (2:ZMod 285070859)^16768874=((220814364:ℕ):ZMod 285070859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (285070859-1)/1601=178058 by norm_num]
      have value : (2:ZMod 285070859)^178058=((61901598:ℕ):ZMod 285070859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (285070859-1)/5237=54434 by norm_num]
      have value : (2:ZMod 285070859)^54434=((60875061:ℕ):ZMod 285070859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_302116019 : Nat.Prime 302116019 := by
  refine lucas_primality 302116019 (2 : ZMod 302116019) ?_ (fun q hq hd => ?_)
  · rw [show 302116019-1=302116018 by norm_num]
    reduce_mod_char
  · have e : 302116019-1 = [2^1, 31^1, 89^1, 54751^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (302116019-1)/2=151058009 by norm_num]
      have value : (2:ZMod 302116019)^151058009=((302116018:ℕ):ZMod 302116019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (302116019-1)/31=9745678 by norm_num]
      have value : (2:ZMod 302116019)^9745678=((22874387:ℕ):ZMod 302116019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (302116019-1)/89=3394562 by norm_num]
      have value : (2:ZMod 302116019)^3394562=((150407636:ℕ):ZMod 302116019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (302116019-1)/54751=5518 by norm_num]
      have value : (2:ZMod 302116019)^5518=((278331402:ℕ):ZMod 302116019) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_367811617 : Nat.Prime 367811617 := by
  refine lucas_primality 367811617 (5 : ZMod 367811617) ?_ (fun q hq hd => ?_)
  · rw [show 367811617-1=367811616 by norm_num]
    reduce_mod_char
  · have e : 367811617-1 = [2^5, 3^1, 461^1, 8311^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (367811617-1)/2=183905808 by norm_num]
      have value : (5:ZMod 367811617)^183905808=((367811616:ℕ):ZMod 367811617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (367811617-1)/3=122603872 by norm_num]
      have value : (5:ZMod 367811617)^122603872=((120224915:ℕ):ZMod 367811617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (367811617-1)/461=797856 by norm_num]
      have value : (5:ZMod 367811617)^797856=((72570313:ℕ):ZMod 367811617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (367811617-1)/8311=44256 by norm_num]
      have value : (5:ZMod 367811617)^44256=((296509905:ℕ):ZMod 367811617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_373661621 : Nat.Prime 373661621 := by
  refine lucas_primality 373661621 (2 : ZMod 373661621) ?_ (fun q hq hd => ?_)
  · rw [show 373661621-1=373661620 by norm_num]
    reduce_mod_char
  · have e : 373661621-1 = [2^2, 5^1, 101^1, 113^1, 1637^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (373661621-1)/2=186830810 by norm_num]
      have value : (2:ZMod 373661621)^186830810=((373661620:ℕ):ZMod 373661621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (373661621-1)/5=74732324 by norm_num]
      have value : (2:ZMod 373661621)^74732324=((223741406:ℕ):ZMod 373661621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (373661621-1)/101=3699620 by norm_num]
      have value : (2:ZMod 373661621)^3699620=((36669052:ℕ):ZMod 373661621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (373661621-1)/113=3306740 by norm_num]
      have value : (2:ZMod 373661621)^3306740=((8253678:ℕ):ZMod 373661621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (373661621-1)/1637=228260 by norm_num]
      have value : (2:ZMod 373661621)^228260=((341856679:ℕ):ZMod 373661621) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_375376021 : Nat.Prime 375376021 := by
  refine lucas_primality 375376021 (2 : ZMod 375376021) ?_ (fun q hq hd => ?_)
  · rw [show 375376021-1=375376020 by norm_num]
    reduce_mod_char
  · have e : 375376021-1 = [2^2, 3^1, 5^1, 1559^1, 4013^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (375376021-1)/2=187688010 by norm_num]
      have value : (2:ZMod 375376021)^187688010=((375376020:ℕ):ZMod 375376021) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (375376021-1)/3=125125340 by norm_num]
      have value : (2:ZMod 375376021)^125125340=((214944977:ℕ):ZMod 375376021) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (375376021-1)/5=75075204 by norm_num]
      have value : (2:ZMod 375376021)^75075204=((217101829:ℕ):ZMod 375376021) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (375376021-1)/1559=240780 by norm_num]
      have value : (2:ZMod 375376021)^240780=((38520799:ℕ):ZMod 375376021) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (375376021-1)/4013=93540 by norm_num]
      have value : (2:ZMod 375376021)^93540=((100613457:ℕ):ZMod 375376021) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_397518403 : Nat.Prime 397518403 := by
  refine lucas_primality 397518403 (2 : ZMod 397518403) ?_ (fun q hq hd => ?_)
  · rw [show 397518403-1=397518402 by norm_num]
    reduce_mod_char
  · have e : 397518403-1 = [2^1, 3^1, 43^1, 947^1, 1627^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (397518403-1)/2=198759201 by norm_num]
      have value : (2:ZMod 397518403)^198759201=((397518402:ℕ):ZMod 397518403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (397518403-1)/3=132506134 by norm_num]
      have value : (2:ZMod 397518403)^132506134=((122593691:ℕ):ZMod 397518403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (397518403-1)/43=9244614 by norm_num]
      have value : (2:ZMod 397518403)^9244614=((341745492:ℕ):ZMod 397518403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (397518403-1)/947=419766 by norm_num]
      have value : (2:ZMod 397518403)^419766=((73836849:ℕ):ZMod 397518403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (397518403-1)/1627=244326 by norm_num]
      have value : (2:ZMod 397518403)^244326=((31730114:ℕ):ZMod 397518403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_464125439 : Nat.Prime 464125439 := by
  refine lucas_primality 464125439 (7 : ZMod 464125439) ?_ (fun q hq hd => ?_)
  · rw [show 464125439-1=464125438 by norm_num]
    reduce_mod_char
  · have e : 464125439-1 = [2^1, 7^1, 71^1, 173^1, 2699^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (464125439-1)/2=232062719 by norm_num]
      have value : (7:ZMod 464125439)^232062719=((464125438:ℕ):ZMod 464125439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (464125439-1)/7=66303634 by norm_num]
      have value : (7:ZMod 464125439)^66303634=((64092670:ℕ):ZMod 464125439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (464125439-1)/71=6536978 by norm_num]
      have value : (7:ZMod 464125439)^6536978=((209837538:ℕ):ZMod 464125439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (464125439-1)/173=2682806 by norm_num]
      have value : (7:ZMod 464125439)^2682806=((4322824:ℕ):ZMod 464125439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (464125439-1)/2699=171962 by norm_num]
      have value : (7:ZMod 464125439)^171962=((122721394:ℕ):ZMod 464125439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_494431373 : Nat.Prime 494431373 := by
  refine lucas_primality 494431373 (2 : ZMod 494431373) ?_ (fun q hq hd => ?_)
  · rw [show 494431373-1=494431372 by norm_num]
    reduce_mod_char
  · have e : 494431373-1 = [2^2, 43^1, 599^1, 4799^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (494431373-1)/2=247215686 by norm_num]
      have value : (2:ZMod 494431373)^247215686=((494431372:ℕ):ZMod 494431373) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (494431373-1)/43=11498404 by norm_num]
      have value : (2:ZMod 494431373)^11498404=((356973707:ℕ):ZMod 494431373) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (494431373-1)/599=825428 by norm_num]
      have value : (2:ZMod 494431373)^825428=((355437558:ℕ):ZMod 494431373) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (494431373-1)/4799=103028 by norm_num]
      have value : (2:ZMod 494431373)^103028=((389924515:ℕ):ZMod 494431373) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_500911727 : Nat.Prime 500911727 := by
  refine lucas_primality 500911727 (5 : ZMod 500911727) ?_ (fun q hq hd => ?_)
  · rw [show 500911727-1=500911726 by norm_num]
    reduce_mod_char
  · have e : 500911727-1 = [2^1, 7^1, 107^1, 334387^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (500911727-1)/2=250455863 by norm_num]
      have value : (5:ZMod 500911727)^250455863=((500911726:ℕ):ZMod 500911727) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (500911727-1)/7=71558818 by norm_num]
      have value : (5:ZMod 500911727)^71558818=((133739183:ℕ):ZMod 500911727) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (500911727-1)/107=4681418 by norm_num]
      have value : (5:ZMod 500911727)^4681418=((27182715:ℕ):ZMod 500911727) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (500911727-1)/334387=1498 by norm_num]
      have value : (5:ZMod 500911727)^1498=((463294863:ℕ):ZMod 500911727) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_517598189 : Nat.Prime 517598189 := by
  refine lucas_primality 517598189 (2 : ZMod 517598189) ?_ (fun q hq hd => ?_)
  · rw [show 517598189-1=517598188 by norm_num]
    reduce_mod_char
  · have e : 517598189-1 = [2^2, 129399547^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (517598189-1)/2=258799094 by norm_num]
      have value : (2:ZMod 517598189)^258799094=((517598188:ℕ):ZMod 517598189) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_129399547).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (517598189-1)/129399547=4 by norm_num]
      have value : (2:ZMod 517598189)^4=((16:ℕ):ZMod 517598189) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_557356117 : Nat.Prime 557356117 := by
  refine lucas_primality 557356117 (2 : ZMod 557356117) ?_ (fun q hq hd => ?_)
  · rw [show 557356117-1=557356116 by norm_num]
    reduce_mod_char
  · have e : 557356117-1 = [2^2, 3^1, 67^1, 359^1, 1931^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (557356117-1)/2=278678058 by norm_num]
      have value : (2:ZMod 557356117)^278678058=((557356116:ℕ):ZMod 557356117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (557356117-1)/3=185785372 by norm_num]
      have value : (2:ZMod 557356117)^185785372=((402595177:ℕ):ZMod 557356117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (557356117-1)/67=8318748 by norm_num]
      have value : (2:ZMod 557356117)^8318748=((97967027:ℕ):ZMod 557356117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (557356117-1)/359=1552524 by norm_num]
      have value : (2:ZMod 557356117)^1552524=((232020609:ℕ):ZMod 557356117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (557356117-1)/1931=288636 by norm_num]
      have value : (2:ZMod 557356117)^288636=((144281929:ℕ):ZMod 557356117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_806442811 : Nat.Prime 806442811 := by
  refine lucas_primality 806442811 (11 : ZMod 806442811) ?_ (fun q hq hd => ?_)
  · rw [show 806442811-1=806442810 by norm_num]
    reduce_mod_char
  · have e : 806442811-1 = [2^1, 3^1, 5^1, 1051^1, 25577^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (806442811-1)/2=403221405 by norm_num]
      have value : (11:ZMod 806442811)^403221405=((806442810:ℕ):ZMod 806442811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (806442811-1)/3=268814270 by norm_num]
      have value : (11:ZMod 806442811)^268814270=((514174616:ℕ):ZMod 806442811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (806442811-1)/5=161288562 by norm_num]
      have value : (11:ZMod 806442811)^161288562=((187801095:ℕ):ZMod 806442811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (806442811-1)/1051=767310 by norm_num]
      have value : (11:ZMod 806442811)^767310=((348200927:ℕ):ZMod 806442811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (806442811-1)/25577=31530 by norm_num]
      have value : (11:ZMod 806442811)^31530=((737388559:ℕ):ZMod 806442811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_838717001 : Nat.Prime 838717001 := by
  refine lucas_primality 838717001 (6 : ZMod 838717001) ?_ (fun q hq hd => ?_)
  · rw [show 838717001-1=838717000 by norm_num]
    reduce_mod_char
  · have e : 838717001-1 = [2^3, 5^3, 11^1, 19^1, 4013^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (838717001-1)/2=419358500 by norm_num]
      have value : (6:ZMod 838717001)^419358500=((838717000:ℕ):ZMod 838717001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (838717001-1)/5=167743400 by norm_num]
      have value : (6:ZMod 838717001)^167743400=((729986907:ℕ):ZMod 838717001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (838717001-1)/11=76247000 by norm_num]
      have value : (6:ZMod 838717001)^76247000=((787836765:ℕ):ZMod 838717001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (838717001-1)/19=44143000 by norm_num]
      have value : (6:ZMod 838717001)^44143000=((341827798:ℕ):ZMod 838717001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (838717001-1)/4013=209000 by norm_num]
      have value : (6:ZMod 838717001)^209000=((783835213:ℕ):ZMod 838717001) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_994637467 : Nat.Prime 994637467 := by
  refine lucas_primality 994637467 (13 : ZMod 994637467) ?_ (fun q hq hd => ?_)
  · rw [show 994637467-1=994637466 by norm_num]
    reduce_mod_char
  · have e : 994637467-1 = [2^1, 3^2, 191^1, 193^1, 1499^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (994637467-1)/2=497318733 by norm_num]
      have value : (13:ZMod 994637467)^497318733=((994637466:ℕ):ZMod 994637467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (994637467-1)/3=331545822 by norm_num]
      have value : (13:ZMod 994637467)^331545822=((225851150:ℕ):ZMod 994637467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (994637467-1)/191=5207526 by norm_num]
      have value : (13:ZMod 994637467)^5207526=((942241607:ℕ):ZMod 994637467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (994637467-1)/193=5153562 by norm_num]
      have value : (13:ZMod 994637467)^5153562=((868143582:ℕ):ZMod 994637467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (994637467-1)/1499=663534 by norm_num]
      have value : (13:ZMod 994637467)^663534=((187556873:ℕ):ZMod 994637467) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1242416017 : Nat.Prime 1242416017 := by
  refine lucas_primality 1242416017 (7 : ZMod 1242416017) ?_ (fun q hq hd => ?_)
  · rw [show 1242416017-1=1242416016 by norm_num]
    reduce_mod_char
  · have e : 1242416017-1 = [2^4, 3^3, 31^1, 113^1, 821^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1242416017-1)/2=621208008 by norm_num]
      have value : (7:ZMod 1242416017)^621208008=((1242416016:ℕ):ZMod 1242416017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1242416017-1)/3=414138672 by norm_num]
      have value : (7:ZMod 1242416017)^414138672=((390121389:ℕ):ZMod 1242416017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1242416017-1)/31=40077936 by norm_num]
      have value : (7:ZMod 1242416017)^40077936=((584810250:ℕ):ZMod 1242416017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1242416017-1)/113=10994832 by norm_num]
      have value : (7:ZMod 1242416017)^10994832=((40849232:ℕ):ZMod 1242416017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1242416017-1)/821=1513296 by norm_num]
      have value : (7:ZMod 1242416017)^1513296=((491100836:ℕ):ZMod 1242416017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1313783249 : Nat.Prime 1313783249 := by
  refine lucas_primality 1313783249 (3 : ZMod 1313783249) ?_ (fun q hq hd => ?_)
  · rw [show 1313783249-1=1313783248 by norm_num]
    reduce_mod_char
  · have e : 1313783249-1 = [2^4, 82111453^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1313783249-1)/2=656891624 by norm_num]
      have value : (3:ZMod 1313783249)^656891624=((1313783248:ℕ):ZMod 1313783249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_82111453).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1313783249-1)/82111453=16 by norm_num]
      have value : (3:ZMod 1313783249)^16=((43046721:ℕ):ZMod 1313783249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1458489713 : Nat.Prime 1458489713 := by
  refine lucas_primality 1458489713 (3 : ZMod 1458489713) ?_ (fun q hq hd => ?_)
  · rw [show 1458489713-1=1458489712 by norm_num]
    reduce_mod_char
  · have e : 1458489713-1 = [2^4, 47^1, 1939481^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1458489713-1)/2=729244856 by norm_num]
      have value : (3:ZMod 1458489713)^729244856=((1458489712:ℕ):ZMod 1458489713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1458489713-1)/47=31031696 by norm_num]
      have value : (3:ZMod 1458489713)^31031696=((662762111:ℕ):ZMod 1458489713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1458489713-1)/1939481=752 by norm_num]
      have value : (3:ZMod 1458489713)^752=((274638305:ℕ):ZMod 1458489713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1580200129 : Nat.Prime 1580200129 := by
  refine lucas_primality 1580200129 (11 : ZMod 1580200129) ?_ (fun q hq hd => ?_)
  · rw [show 1580200129-1=1580200128 by norm_num]
    reduce_mod_char
  · have e : 1580200129-1 = [2^6, 3^2, 13^1, 281^1, 751^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1580200129-1)/2=790100064 by norm_num]
      have value : (11:ZMod 1580200129)^790100064=((1580200128:ℕ):ZMod 1580200129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1580200129-1)/3=526733376 by norm_num]
      have value : (11:ZMod 1580200129)^526733376=((1532439139:ℕ):ZMod 1580200129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1580200129-1)/13=121553856 by norm_num]
      have value : (11:ZMod 1580200129)^121553856=((754422583:ℕ):ZMod 1580200129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1580200129-1)/281=5623488 by norm_num]
      have value : (11:ZMod 1580200129)^5623488=((472300045:ℕ):ZMod 1580200129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1580200129-1)/751=2104128 by norm_num]
      have value : (11:ZMod 1580200129)^2104128=((1490978271:ℕ):ZMod 1580200129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1626457831 : Nat.Prime 1626457831 := by
  refine lucas_primality 1626457831 (13 : ZMod 1626457831) ?_ (fun q hq hd => ?_)
  · rw [show 1626457831-1=1626457830 by norm_num]
    reduce_mod_char
  · have e : 1626457831-1 = [2^1, 3^1, 5^1, 17^1, 67^1, 47599^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/2=813228915 by norm_num]
      have value : (13:ZMod 1626457831)^813228915=((1626457830:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/3=542152610 by norm_num]
      have value : (13:ZMod 1626457831)^542152610=((523057853:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/5=325291566 by norm_num]
      have value : (13:ZMod 1626457831)^325291566=((138752691:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/17=95673990 by norm_num]
      have value : (13:ZMod 1626457831)^95673990=((672128588:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/67=24275490 by norm_num]
      have value : (13:ZMod 1626457831)^24275490=((475029182:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1626457831-1)/47599=34170 by norm_num]
      have value : (13:ZMod 1626457831)^34170=((520823769:ℕ):ZMod 1626457831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1653802399 : Nat.Prime 1653802399 := by
  refine lucas_primality 1653802399 (7 : ZMod 1653802399) ?_ (fun q hq hd => ?_)
  · rw [show 1653802399-1=1653802398 by norm_num]
    reduce_mod_char
  · have e : 1653802399-1 = [2^1, 3^2, 17^1, 1567^1, 3449^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1653802399-1)/2=826901199 by norm_num]
      have value : (7:ZMod 1653802399)^826901199=((1653802398:ℕ):ZMod 1653802399) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1653802399-1)/3=551267466 by norm_num]
      have value : (7:ZMod 1653802399)^551267466=((465255078:ℕ):ZMod 1653802399) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1653802399-1)/17=97282494 by norm_num]
      have value : (7:ZMod 1653802399)^97282494=((1000228686:ℕ):ZMod 1653802399) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1653802399-1)/1567=1055394 by norm_num]
      have value : (7:ZMod 1653802399)^1055394=((129005829:ℕ):ZMod 1653802399) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1653802399-1)/3449=479502 by norm_num]
      have value : (7:ZMod 1653802399)^479502=((1000365072:ℕ):ZMod 1653802399) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1822399157 : Nat.Prime 1822399157 := by
  refine lucas_primality 1822399157 (2 : ZMod 1822399157) ?_ (fun q hq hd => ?_)
  · rw [show 1822399157-1=1822399156 by norm_num]
    reduce_mod_char
  · have e : 1822399157-1 = [2^2, 61^1, 73^1, 101^1, 1013^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1822399157-1)/2=911199578 by norm_num]
      have value : (2:ZMod 1822399157)^911199578=((1822399156:ℕ):ZMod 1822399157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1822399157-1)/61=29875396 by norm_num]
      have value : (2:ZMod 1822399157)^29875396=((29689643:ℕ):ZMod 1822399157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1822399157-1)/73=24964372 by norm_num]
      have value : (2:ZMod 1822399157)^24964372=((694723608:ℕ):ZMod 1822399157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1822399157-1)/101=18043556 by norm_num]
      have value : (2:ZMod 1822399157)^18043556=((236200655:ℕ):ZMod 1822399157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1822399157-1)/1013=1799012 by norm_num]
      have value : (2:ZMod 1822399157)^1799012=((525741688:ℕ):ZMod 1822399157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1953228713 : Nat.Prime 1953228713 := by
  refine lucas_primality 1953228713 (3 : ZMod 1953228713) ?_ (fun q hq hd => ?_)
  · rw [show 1953228713-1=1953228712 by norm_num]
    reduce_mod_char
  · have e : 1953228713-1 = [2^3, 244153589^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1953228713-1)/2=976614356 by norm_num]
      have value : (3:ZMod 1953228713)^976614356=((1953228712:ℕ):ZMod 1953228713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_244153589).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1953228713-1)/244153589=8 by norm_num]
      have value : (3:ZMod 1953228713)^8=((6561:ℕ):ZMod 1953228713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2255190799 : Nat.Prime 2255190799 := by
  refine lucas_primality 2255190799 (6 : ZMod 2255190799) ?_ (fun q hq hd => ?_)
  · rw [show 2255190799-1=2255190798 by norm_num]
    reduce_mod_char
  · have e : 2255190799-1 = [2^1, 3^1, 7^2, 1399^1, 5483^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2255190799-1)/2=1127595399 by norm_num]
      have value : (6:ZMod 2255190799)^1127595399=((2255190798:ℕ):ZMod 2255190799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2255190799-1)/3=751730266 by norm_num]
      have value : (6:ZMod 2255190799)^751730266=((389451124:ℕ):ZMod 2255190799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2255190799-1)/7=322170114 by norm_num]
      have value : (6:ZMod 2255190799)^322170114=((2051289565:ℕ):ZMod 2255190799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2255190799-1)/1399=1612002 by norm_num]
      have value : (6:ZMod 2255190799)^1612002=((671219596:ℕ):ZMod 2255190799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2255190799-1)/5483=411306 by norm_num]
      have value : (6:ZMod 2255190799)^411306=((491947947:ℕ):ZMod 2255190799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2292774331 : Nat.Prime 2292774331 := by
  refine lucas_primality 2292774331 (10 : ZMod 2292774331) ?_ (fun q hq hd => ?_)
  · rw [show 2292774331-1=2292774330 by norm_num]
    reduce_mod_char
  · have e : 2292774331-1 = [2^1, 3^1, 5^1, 7^1, 11^1, 599^1, 1657^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/2=1146387165 by norm_num]
      have value : (10:ZMod 2292774331)^1146387165=((2292774330:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/3=764258110 by norm_num]
      have value : (10:ZMod 2292774331)^764258110=((2086202766:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/5=458554866 by norm_num]
      have value : (10:ZMod 2292774331)^458554866=((47822641:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/7=327539190 by norm_num]
      have value : (10:ZMod 2292774331)^327539190=((1595187545:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/11=208434030 by norm_num]
      have value : (10:ZMod 2292774331)^208434030=((2052261177:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/599=3827670 by norm_num]
      have value : (10:ZMod 2292774331)^3827670=((1087860605:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2292774331-1)/1657=1383690 by norm_num]
      have value : (10:ZMod 2292774331)^1383690=((717885695:ℕ):ZMod 2292774331) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2688552313 : Nat.Prime 2688552313 := by
  refine lucas_primality 2688552313 (5 : ZMod 2688552313) ?_ (fun q hq hd => ?_)
  · rw [show 2688552313-1=2688552312 by norm_num]
    reduce_mod_char
  · have e : 2688552313-1 = [2^3, 3^1, 17^1, 37^1, 313^1, 569^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/2=1344276156 by norm_num]
      have value : (5:ZMod 2688552313)^1344276156=((2688552312:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/3=896184104 by norm_num]
      have value : (5:ZMod 2688552313)^896184104=((1432065436:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/17=158150136 by norm_num]
      have value : (5:ZMod 2688552313)^158150136=((2019225689:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/37=72663576 by norm_num]
      have value : (5:ZMod 2688552313)^72663576=((1502958203:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/313=8589624 by norm_num]
      have value : (5:ZMod 2688552313)^8589624=((919855172:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2688552313-1)/569=4725048 by norm_num]
      have value : (5:ZMod 2688552313)^4725048=((198966758:ℕ):ZMod 2688552313) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2700316547 : Nat.Prime 2700316547 := by
  refine lucas_primality 2700316547 (2 : ZMod 2700316547) ?_ (fun q hq hd => ?_)
  · rw [show 2700316547-1=2700316546 by norm_num]
    reduce_mod_char
  · have e : 2700316547-1 = [2^1, 6637^1, 203429^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2700316547-1)/2=1350158273 by norm_num]
      have value : (2:ZMod 2700316547)^1350158273=((2700316546:ℕ):ZMod 2700316547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2700316547-1)/6637=406858 by norm_num]
      have value : (2:ZMod 2700316547)^406858=((1459812963:ℕ):ZMod 2700316547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2700316547-1)/203429=13274 by norm_num]
      have value : (2:ZMod 2700316547)^13274=((2590466205:ℕ):ZMod 2700316547) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3110839003 : Nat.Prime 3110839003 := by
  refine lucas_primality 3110839003 (3 : ZMod 3110839003) ?_ (fun q hq hd => ?_)
  · rw [show 3110839003-1=3110839002 by norm_num]
    reduce_mod_char
  · have e : 3110839003-1 = [2^1, 3^2, 41^1, 4215229^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3110839003-1)/2=1555419501 by norm_num]
      have value : (3:ZMod 3110839003)^1555419501=((3110839002:ℕ):ZMod 3110839003) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3110839003-1)/3=1036946334 by norm_num]
      have value : (3:ZMod 3110839003)^1036946334=((1951357222:ℕ):ZMod 3110839003) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3110839003-1)/41=75874122 by norm_num]
      have value : (3:ZMod 3110839003)^75874122=((1820288360:ℕ):ZMod 3110839003) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4215229).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3110839003-1)/4215229=738 by norm_num]
      have value : (3:ZMod 3110839003)^738=((1257356493:ℕ):ZMod 3110839003) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3882945841 : Nat.Prime 3882945841 := by
  refine lucas_primality 3882945841 (7 : ZMod 3882945841) ?_ (fun q hq hd => ?_)
  · rw [show 3882945841-1=3882945840 by norm_num]
    reduce_mod_char
  · have e : 3882945841-1 = [2^4, 3^1, 5^1, 83^1, 397^1, 491^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/2=1941472920 by norm_num]
      have value : (7:ZMod 3882945841)^1941472920=((3882945840:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/3=1294315280 by norm_num]
      have value : (7:ZMod 3882945841)^1294315280=((1479480751:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/5=776589168 by norm_num]
      have value : (7:ZMod 3882945841)^776589168=((3460511595:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/83=46782480 by norm_num]
      have value : (7:ZMod 3882945841)^46782480=((2390260878:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/397=9780720 by norm_num]
      have value : (7:ZMod 3882945841)^9780720=((331741026:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3882945841-1)/491=7908240 by norm_num]
      have value : (7:ZMod 3882945841)^7908240=((204849861:ℕ):ZMod 3882945841) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4483939451 : Nat.Prime 4483939451 := by
  refine lucas_primality 4483939451 (2 : ZMod 4483939451) ?_ (fun q hq hd => ?_)
  · rw [show 4483939451-1=4483939450 by norm_num]
    reduce_mod_char
  · have e : 4483939451-1 = [2^1, 5^2, 1237^1, 72497^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4483939451-1)/2=2241969725 by norm_num]
      have value : (2:ZMod 4483939451)^2241969725=((4483939450:ℕ):ZMod 4483939451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4483939451-1)/5=896787890 by norm_num]
      have value : (2:ZMod 4483939451)^896787890=((2962472512:ℕ):ZMod 4483939451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4483939451-1)/1237=3624850 by norm_num]
      have value : (2:ZMod 4483939451)^3624850=((1061274102:ℕ):ZMod 4483939451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4483939451-1)/72497=61850 by norm_num]
      have value : (2:ZMod 4483939451)^61850=((1681115066:ℕ):ZMod 4483939451) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4767070513 : Nat.Prime 4767070513 := by
  refine lucas_primality 4767070513 (5 : ZMod 4767070513) ?_ (fun q hq hd => ?_)
  · rw [show 4767070513-1=4767070512 by norm_num]
    reduce_mod_char
  · have e : 4767070513-1 = [2^4, 3^1, 19^1, 613^1, 8527^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4767070513-1)/2=2383535256 by norm_num]
      have value : (5:ZMod 4767070513)^2383535256=((4767070512:ℕ):ZMod 4767070513) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4767070513-1)/3=1589023504 by norm_num]
      have value : (5:ZMod 4767070513)^1589023504=((1786391478:ℕ):ZMod 4767070513) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4767070513-1)/19=250898448 by norm_num]
      have value : (5:ZMod 4767070513)^250898448=((320470335:ℕ):ZMod 4767070513) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4767070513-1)/613=7776624 by norm_num]
      have value : (5:ZMod 4767070513)^7776624=((3835159306:ℕ):ZMod 4767070513) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4767070513-1)/8527=559056 by norm_num]
      have value : (5:ZMod 4767070513)^559056=((4688993786:ℕ):ZMod 4767070513) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4889566939 : Nat.Prime 4889566939 := by
  refine lucas_primality 4889566939 (2 : ZMod 4889566939) ?_ (fun q hq hd => ?_)
  · rw [show 4889566939-1=4889566938 by norm_num]
    reduce_mod_char
  · have e : 4889566939-1 = [2^1, 3^1, 151^1, 1889^1, 2857^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4889566939-1)/2=2444783469 by norm_num]
      have value : (2:ZMod 4889566939)^2444783469=((4889566938:ℕ):ZMod 4889566939) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4889566939-1)/3=1629855646 by norm_num]
      have value : (2:ZMod 4889566939)^1629855646=((1716675433:ℕ):ZMod 4889566939) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4889566939-1)/151=32381238 by norm_num]
      have value : (2:ZMod 4889566939)^32381238=((2079931855:ℕ):ZMod 4889566939) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4889566939-1)/1889=2588442 by norm_num]
      have value : (2:ZMod 4889566939)^2588442=((3811872485:ℕ):ZMod 4889566939) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4889566939-1)/2857=1711434 by norm_num]
      have value : (2:ZMod 4889566939)^1711434=((1916556637:ℕ):ZMod 4889566939) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6161787097 : Nat.Prime 6161787097 := by
  refine lucas_primality 6161787097 (5 : ZMod 6161787097) ?_ (fun q hq hd => ?_)
  · rw [show 6161787097-1=6161787096 by norm_num]
    reduce_mod_char
  · have e : 6161787097-1 = [2^3, 3^1, 19^1, 593^1, 22787^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6161787097-1)/2=3080893548 by norm_num]
      have value : (5:ZMod 6161787097)^3080893548=((6161787096:ℕ):ZMod 6161787097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6161787097-1)/3=2053929032 by norm_num]
      have value : (5:ZMod 6161787097)^2053929032=((4071482992:ℕ):ZMod 6161787097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6161787097-1)/19=324304584 by norm_num]
      have value : (5:ZMod 6161787097)^324304584=((520346450:ℕ):ZMod 6161787097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6161787097-1)/593=10390872 by norm_num]
      have value : (5:ZMod 6161787097)^10390872=((5702489836:ℕ):ZMod 6161787097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6161787097-1)/22787=270408 by norm_num]
      have value : (5:ZMod 6161787097)^270408=((3074842348:ℕ):ZMod 6161787097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6648059477 : Nat.Prime 6648059477 := by
  refine lucas_primality 6648059477 (2 : ZMod 6648059477) ?_ (fun q hq hd => ?_)
  · rw [show 6648059477-1=6648059476 by norm_num]
    reduce_mod_char
  · have e : 6648059477-1 = [2^2, 491^1, 3384959^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6648059477-1)/2=3324029738 by norm_num]
      have value : (2:ZMod 6648059477)^3324029738=((6648059476:ℕ):ZMod 6648059477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6648059477-1)/491=13539836 by norm_num]
      have value : (2:ZMod 6648059477)^13539836=((5214298099:ℕ):ZMod 6648059477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3384959).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6648059477-1)/3384959=1964 by norm_num]
      have value : (2:ZMod 6648059477)^1964=((5400491020:ℕ):ZMod 6648059477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7311625843 : Nat.Prime 7311625843 := by
  refine lucas_primality 7311625843 (3 : ZMod 7311625843) ?_ (fun q hq hd => ?_)
  · rw [show 7311625843-1=7311625842 by norm_num]
    reduce_mod_char
  · have e : 7311625843-1 = [2^1, 3^1, 97^1, 257^1, 48883^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7311625843-1)/2=3655812921 by norm_num]
      have value : (3:ZMod 7311625843)^3655812921=((7311625842:ℕ):ZMod 7311625843) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7311625843-1)/3=2437208614 by norm_num]
      have value : (3:ZMod 7311625843)^2437208614=((6262905702:ℕ):ZMod 7311625843) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7311625843-1)/97=75377586 by norm_num]
      have value : (3:ZMod 7311625843)^75377586=((6734044087:ℕ):ZMod 7311625843) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7311625843-1)/257=28449906 by norm_num]
      have value : (3:ZMod 7311625843)^28449906=((441256774:ℕ):ZMod 7311625843) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7311625843-1)/48883=149574 by norm_num]
      have value : (3:ZMod 7311625843)^149574=((159847787:ℕ):ZMod 7311625843) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7357141409 : Nat.Prime 7357141409 := by
  refine lucas_primality 7357141409 (3 : ZMod 7357141409) ?_ (fun q hq hd => ?_)
  · rw [show 7357141409-1=7357141408 by norm_num]
    reduce_mod_char
  · have e : 7357141409-1 = [2^5, 17^1, 59^1, 229223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7357141409-1)/2=3678570704 by norm_num]
      have value : (3:ZMod 7357141409)^3678570704=((7357141408:ℕ):ZMod 7357141409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7357141409-1)/17=432773024 by norm_num]
      have value : (3:ZMod 7357141409)^432773024=((4206340854:ℕ):ZMod 7357141409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7357141409-1)/59=124697312 by norm_num]
      have value : (3:ZMod 7357141409)^124697312=((2635035064:ℕ):ZMod 7357141409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7357141409-1)/229223=32096 by norm_num]
      have value : (3:ZMod 7357141409)^32096=((5680407681:ℕ):ZMod 7357141409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9038026759 : Nat.Prime 9038026759 := by
  refine lucas_primality 9038026759 (3 : ZMod 9038026759) ?_ (fun q hq hd => ?_)
  · rw [show 9038026759-1=9038026758 by norm_num]
    reduce_mod_char
  · have e : 9038026759-1 = [2^1, 3^1, 79^1, 359^1, 53113^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9038026759-1)/2=4519013379 by norm_num]
      have value : (3:ZMod 9038026759)^4519013379=((9038026758:ℕ):ZMod 9038026759) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9038026759-1)/3=3012675586 by norm_num]
      have value : (3:ZMod 9038026759)^3012675586=((8102669993:ℕ):ZMod 9038026759) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9038026759-1)/79=114405402 by norm_num]
      have value : (3:ZMod 9038026759)^114405402=((5541003522:ℕ):ZMod 9038026759) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9038026759-1)/359=25175562 by norm_num]
      have value : (3:ZMod 9038026759)^25175562=((2278553574:ℕ):ZMod 9038026759) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9038026759-1)/53113=170166 by norm_num]
      have value : (3:ZMod 9038026759)^170166=((4749965328:ℕ):ZMod 9038026759) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9831592081 : Nat.Prime 9831592081 := by
  refine lucas_primality 9831592081 (7 : ZMod 9831592081) ?_ (fun q hq hd => ?_)
  · rw [show 9831592081-1=9831592080 by norm_num]
    reduce_mod_char
  · have e : 9831592081-1 = [2^4, 3^4, 5^1, 991^1, 1531^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9831592081-1)/2=4915796040 by norm_num]
      have value : (7:ZMod 9831592081)^4915796040=((9831592080:ℕ):ZMod 9831592081) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9831592081-1)/3=3277197360 by norm_num]
      have value : (7:ZMod 9831592081)^3277197360=((2723368194:ℕ):ZMod 9831592081) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9831592081-1)/5=1966318416 by norm_num]
      have value : (7:ZMod 9831592081)^1966318416=((4950237708:ℕ):ZMod 9831592081) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9831592081-1)/991=9920880 by norm_num]
      have value : (7:ZMod 9831592081)^9920880=((5266869180:ℕ):ZMod 9831592081) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9831592081-1)/1531=6421680 by norm_num]
      have value : (7:ZMod 9831592081)^6421680=((8766174204:ℕ):ZMod 9831592081) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11403997309 : Nat.Prime 11403997309 := by
  refine lucas_primality 11403997309 (2 : ZMod 11403997309) ?_ (fun q hq hd => ?_)
  · rw [show 11403997309-1=11403997308 by norm_num]
    reduce_mod_char
  · have e : 11403997309-1 = [2^2, 3^2, 11^1, 809^1, 35597^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11403997309-1)/2=5701998654 by norm_num]
      have value : (2:ZMod 11403997309)^5701998654=((11403997308:ℕ):ZMod 11403997309) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11403997309-1)/3=3801332436 by norm_num]
      have value : (2:ZMod 11403997309)^3801332436=((8202193465:ℕ):ZMod 11403997309) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11403997309-1)/11=1036727028 by norm_num]
      have value : (2:ZMod 11403997309)^1036727028=((7158668861:ℕ):ZMod 11403997309) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11403997309-1)/809=14096412 by norm_num]
      have value : (2:ZMod 11403997309)^14096412=((8153192595:ℕ):ZMod 11403997309) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11403997309-1)/35597=320364 by norm_num]
      have value : (2:ZMod 11403997309)^320364=((10779777050:ℕ):ZMod 11403997309) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11442263009 : Nat.Prime 11442263009 := by
  refine lucas_primality 11442263009 (6 : ZMod 11442263009) ?_ (fun q hq hd => ?_)
  · rw [show 11442263009-1=11442263008 by norm_num]
    reduce_mod_char
  · have e : 11442263009-1 = [2^5, 11^1, 23^1, 809^1, 1747^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11442263009-1)/2=5721131504 by norm_num]
      have value : (6:ZMod 11442263009)^5721131504=((11442263008:ℕ):ZMod 11442263009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11442263009-1)/11=1040205728 by norm_num]
      have value : (6:ZMod 11442263009)^1040205728=((7253199177:ℕ):ZMod 11442263009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11442263009-1)/23=497489696 by norm_num]
      have value : (6:ZMod 11442263009)^497489696=((6318535312:ℕ):ZMod 11442263009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11442263009-1)/809=14143712 by norm_num]
      have value : (6:ZMod 11442263009)^14143712=((4980139413:ℕ):ZMod 11442263009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11442263009-1)/1747=6549664 by norm_num]
      have value : (6:ZMod 11442263009)^6549664=((3931526765:ℕ):ZMod 11442263009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11633331811 : Nat.Prime 11633331811 := by
  refine lucas_primality 11633331811 (2 : ZMod 11633331811) ?_ (fun q hq hd => ?_)
  · rw [show 11633331811-1=11633331810 by norm_num]
    reduce_mod_char
  · have e : 11633331811-1 = [2^1, 3^1, 5^1, 1429^1, 271363^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11633331811-1)/2=5816665905 by norm_num]
      have value : (2:ZMod 11633331811)^5816665905=((11633331810:ℕ):ZMod 11633331811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11633331811-1)/3=3877777270 by norm_num]
      have value : (2:ZMod 11633331811)^3877777270=((5234038970:ℕ):ZMod 11633331811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11633331811-1)/5=2326666362 by norm_num]
      have value : (2:ZMod 11633331811)^2326666362=((2640210886:ℕ):ZMod 11633331811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11633331811-1)/1429=8140890 by norm_num]
      have value : (2:ZMod 11633331811)^8140890=((9814335295:ℕ):ZMod 11633331811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11633331811-1)/271363=42870 by norm_num]
      have value : (2:ZMod 11633331811)^42870=((714139689:ℕ):ZMod 11633331811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11969169721 : Nat.Prime 11969169721 := by
  refine lucas_primality 11969169721 (19 : ZMod 11969169721) ?_ (fun q hq hd => ?_)
  · rw [show 11969169721-1=11969169720 by norm_num]
    reduce_mod_char
  · have e : 11969169721-1 = [2^3, 3^1, 5^1, 1613^1, 61837^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11969169721-1)/2=5984584860 by norm_num]
      have value : (19:ZMod 11969169721)^5984584860=((11969169720:ℕ):ZMod 11969169721) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11969169721-1)/3=3989723240 by norm_num]
      have value : (19:ZMod 11969169721)^3989723240=((8392257568:ℕ):ZMod 11969169721) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11969169721-1)/5=2393833944 by norm_num]
      have value : (19:ZMod 11969169721)^2393833944=((4911594011:ℕ):ZMod 11969169721) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11969169721-1)/1613=7420440 by norm_num]
      have value : (19:ZMod 11969169721)^7420440=((4066319264:ℕ):ZMod 11969169721) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11969169721-1)/61837=193560 by norm_num]
      have value : (19:ZMod 11969169721)^193560=((5754515602:ℕ):ZMod 11969169721) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_15931266569 : Nat.Prime 15931266569 := by
  refine lucas_primality 15931266569 (6 : ZMod 15931266569) ?_ (fun q hq hd => ?_)
  · rw [show 15931266569-1=15931266568 by norm_num]
    reduce_mod_char
  · have e : 15931266569-1 = [2^3, 7^1, 409^1, 695567^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15931266569-1)/2=7965633284 by norm_num]
      have value : (6:ZMod 15931266569)^7965633284=((15931266568:ℕ):ZMod 15931266569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15931266569-1)/7=2275895224 by norm_num]
      have value : (6:ZMod 15931266569)^2275895224=((8694626098:ℕ):ZMod 15931266569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15931266569-1)/409=38951752 by norm_num]
      have value : (6:ZMod 15931266569)^38951752=((10508288972:ℕ):ZMod 15931266569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15931266569-1)/695567=22904 by norm_num]
      have value : (6:ZMod 15931266569)^22904=((4748526502:ℕ):ZMod 15931266569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_17041170761 : Nat.Prime 17041170761 := by
  refine lucas_primality 17041170761 (3 : ZMod 17041170761) ?_ (fun q hq hd => ?_)
  · rw [show 17041170761-1=17041170760 by norm_num]
    reduce_mod_char
  · have e : 17041170761-1 = [2^3, 5^1, 857^1, 497117^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17041170761-1)/2=8520585380 by norm_num]
      have value : (3:ZMod 17041170761)^8520585380=((17041170760:ℕ):ZMod 17041170761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17041170761-1)/5=3408234152 by norm_num]
      have value : (3:ZMod 17041170761)^3408234152=((7341737742:ℕ):ZMod 17041170761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17041170761-1)/857=19884680 by norm_num]
      have value : (3:ZMod 17041170761)^19884680=((1290920952:ℕ):ZMod 17041170761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17041170761-1)/497117=34280 by norm_num]
      have value : (3:ZMod 17041170761)^34280=((4872940314:ℕ):ZMod 17041170761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_24027723913 : Nat.Prime 24027723913 := by
  refine lucas_primality 24027723913 (10 : ZMod 24027723913) ?_ (fun q hq hd => ?_)
  · rw [show 24027723913-1=24027723912 by norm_num]
    reduce_mod_char
  · have e : 24027723913-1 = [2^3, 3^1, 19^2, 521^1, 5323^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24027723913-1)/2=12013861956 by norm_num]
      have value : (10:ZMod 24027723913)^12013861956=((24027723912:ℕ):ZMod 24027723913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24027723913-1)/3=8009241304 by norm_num]
      have value : (10:ZMod 24027723913)^8009241304=((1992666806:ℕ):ZMod 24027723913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24027723913-1)/19=1264617048 by norm_num]
      have value : (10:ZMod 24027723913)^1264617048=((22228072751:ℕ):ZMod 24027723913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24027723913-1)/521=46118472 by norm_num]
      have value : (10:ZMod 24027723913)^46118472=((3410625469:ℕ):ZMod 24027723913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24027723913-1)/5323=4513944 by norm_num]
      have value : (10:ZMod 24027723913)^4513944=((10481752851:ℕ):ZMod 24027723913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_28635951833 : Nat.Prime 28635951833 := by
  refine lucas_primality 28635951833 (5 : ZMod 28635951833) ?_ (fun q hq hd => ?_)
  · rw [show 28635951833-1=28635951832 by norm_num]
    reduce_mod_char
  · have e : 28635951833-1 = [2^3, 23^1, 293^1, 313^1, 1697^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (28635951833-1)/2=14317975916 by norm_num]
      have value : (5:ZMod 28635951833)^14317975916=((28635951832:ℕ):ZMod 28635951833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (28635951833-1)/23=1245041384 by norm_num]
      have value : (5:ZMod 28635951833)^1245041384=((12240042168:ℕ):ZMod 28635951833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (28635951833-1)/293=97733624 by norm_num]
      have value : (5:ZMod 28635951833)^97733624=((1547867749:ℕ):ZMod 28635951833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (28635951833-1)/313=91488664 by norm_num]
      have value : (5:ZMod 28635951833)^91488664=((27400618187:ℕ):ZMod 28635951833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (28635951833-1)/1697=16874456 by norm_num]
      have value : (5:ZMod 28635951833)^16874456=((7862944067:ℕ):ZMod 28635951833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_30550808599 : Nat.Prime 30550808599 := by
  refine lucas_primality 30550808599 (11 : ZMod 30550808599) ?_ (fun q hq hd => ?_)
  · rw [show 30550808599-1=30550808598 by norm_num]
    reduce_mod_char
  · have e : 30550808599-1 = [2^1, 3^1, 23^1, 221382671^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30550808599-1)/2=15275404299 by norm_num]
      have value : (11:ZMod 30550808599)^15275404299=((30550808598:ℕ):ZMod 30550808599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30550808599-1)/3=10183602866 by norm_num]
      have value : (11:ZMod 30550808599)^10183602866=((2304080027:ℕ):ZMod 30550808599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30550808599-1)/23=1328296026 by norm_num]
      have value : (11:ZMod 30550808599)^1328296026=((12172505410:ℕ):ZMod 30550808599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_221382671).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (30550808599-1)/221382671=138 by norm_num]
      have value : (11:ZMod 30550808599)^138=((29799887019:ℕ):ZMod 30550808599) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_32530922761 : Nat.Prime 32530922761 := by
  refine lucas_primality 32530922761 (19 : ZMod 32530922761) ?_ (fun q hq hd => ?_)
  · rw [show 32530922761-1=32530922760 by norm_num]
    reduce_mod_char
  · have e : 32530922761-1 = [2^3, 3^1, 5^1, 7^1, 991^1, 39079^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/2=16265461380 by norm_num]
      have value : (19:ZMod 32530922761)^16265461380=((32530922760:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/3=10843640920 by norm_num]
      have value : (19:ZMod 32530922761)^10843640920=((10699093622:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/5=6506184552 by norm_num]
      have value : (19:ZMod 32530922761)^6506184552=((13424206731:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/7=4647274680 by norm_num]
      have value : (19:ZMod 32530922761)^4647274680=((26704203451:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/991=32826360 by norm_num]
      have value : (19:ZMod 32530922761)^32826360=((11412585309:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (32530922761-1)/39079=832440 by norm_num]
      have value : (19:ZMod 32530922761)^832440=((10287629277:ℕ):ZMod 32530922761) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_38023970069 : Nat.Prime 38023970069 := by
  refine lucas_primality 38023970069 (2 : ZMod 38023970069) ?_ (fun q hq hd => ?_)
  · rw [show 38023970069-1=38023970068 by norm_num]
    reduce_mod_char
  · have e : 38023970069-1 = [2^2, 7^1, 401^1, 701^1, 4831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38023970069-1)/2=19011985034 by norm_num]
      have value : (2:ZMod 38023970069)^19011985034=((38023970068:ℕ):ZMod 38023970069) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38023970069-1)/7=5431995724 by norm_num]
      have value : (2:ZMod 38023970069)^5431995724=((29604315639:ℕ):ZMod 38023970069) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38023970069-1)/401=94822868 by norm_num]
      have value : (2:ZMod 38023970069)^94822868=((7010296930:ℕ):ZMod 38023970069) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38023970069-1)/701=54242468 by norm_num]
      have value : (2:ZMod 38023970069)^54242468=((24333998322:ℕ):ZMod 38023970069) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38023970069-1)/4831=7870828 by norm_num]
      have value : (2:ZMod 38023970069)^7870828=((12530534481:ℕ):ZMod 38023970069) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_38345380261 : Nat.Prime 38345380261 := by
  refine lucas_primality 38345380261 (7 : ZMod 38345380261) ?_ (fun q hq hd => ?_)
  · rw [show 38345380261-1=38345380260 by norm_num]
    reduce_mod_char
  · have e : 38345380261-1 = [2^2, 3^1, 5^1, 11^1, 211^1, 227^1, 1213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/2=19172690130 by norm_num]
      have value : (7:ZMod 38345380261)^19172690130=((38345380260:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/3=12781793420 by norm_num]
      have value : (7:ZMod 38345380261)^12781793420=((19392238125:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/5=7669076052 by norm_num]
      have value : (7:ZMod 38345380261)^7669076052=((31039270033:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/11=3485943660 by norm_num]
      have value : (7:ZMod 38345380261)^3485943660=((12965785450:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/211=181731660 by norm_num]
      have value : (7:ZMod 38345380261)^181731660=((16485796536:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/227=168922380 by norm_num]
      have value : (7:ZMod 38345380261)^168922380=((23834754251:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (38345380261-1)/1213=31612020 by norm_num]
      have value : (7:ZMod 38345380261)^31612020=((25576244555:ℕ):ZMod 38345380261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_41029332361 : Nat.Prime 41029332361 := by
  refine lucas_primality 41029332361 (11 : ZMod 41029332361) ?_ (fun q hq hd => ?_)
  · rw [show 41029332361-1=41029332360 by norm_num]
    reduce_mod_char
  · have e : 41029332361-1 = [2^3, 3^1, 5^1, 43^1, 719^1, 11059^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/2=20514666180 by norm_num]
      have value : (11:ZMod 41029332361)^20514666180=((41029332360:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/3=13676444120 by norm_num]
      have value : (11:ZMod 41029332361)^13676444120=((38913325749:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/5=8205866472 by norm_num]
      have value : (11:ZMod 41029332361)^8205866472=((28754164063:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/43=954170520 by norm_num]
      have value : (11:ZMod 41029332361)^954170520=((39806005972:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/719=57064440 by norm_num]
      have value : (11:ZMod 41029332361)^57064440=((22711762700:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (41029332361-1)/11059=3710040 by norm_num]
      have value : (11:ZMod 41029332361)^3710040=((1550445944:ℕ):ZMod 41029332361) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_42345464641 : Nat.Prime 42345464641 := by
  refine lucas_primality 42345464641 (11 : ZMod 42345464641) ?_ (fun q hq hd => ?_)
  · rw [show 42345464641-1=42345464640 by norm_num]
    reduce_mod_char
  · have e : 42345464641-1 = [2^6, 3^1, 5^1, 1553^1, 28403^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42345464641-1)/2=21172732320 by norm_num]
      have value : (11:ZMod 42345464641)^21172732320=((42345464640:ℕ):ZMod 42345464641) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42345464641-1)/3=14115154880 by norm_num]
      have value : (11:ZMod 42345464641)^14115154880=((35006859066:ℕ):ZMod 42345464641) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42345464641-1)/5=8469092928 by norm_num]
      have value : (11:ZMod 42345464641)^8469092928=((24895200313:ℕ):ZMod 42345464641) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42345464641-1)/1553=27266880 by norm_num]
      have value : (11:ZMod 42345464641)^27266880=((39743312603:ℕ):ZMod 42345464641) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42345464641-1)/28403=1490880 by norm_num]
      have value : (11:ZMod 42345464641)^1490880=((18370622026:ℕ):ZMod 42345464641) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_44913012163 : Nat.Prime 44913012163 := by
  refine lucas_primality 44913012163 (2 : ZMod 44913012163) ?_ (fun q hq hd => ?_)
  · rw [show 44913012163-1=44913012162 by norm_num]
    reduce_mod_char
  · have e : 44913012163-1 = [2^1, 3^1, 1151^1, 6503477^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44913012163-1)/2=22456506081 by norm_num]
      have value : (2:ZMod 44913012163)^22456506081=((44913012162:ℕ):ZMod 44913012163) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44913012163-1)/3=14971004054 by norm_num]
      have value : (2:ZMod 44913012163)^14971004054=((10739154837:ℕ):ZMod 44913012163) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44913012163-1)/1151=39020862 by norm_num]
      have value : (2:ZMod 44913012163)^39020862=((29744128669:ℕ):ZMod 44913012163) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6503477).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (44913012163-1)/6503477=6906 by norm_num]
      have value : (2:ZMod 44913012163)^6906=((3434012300:ℕ):ZMod 44913012163) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_46590046879 : Nat.Prime 46590046879 := by
  refine lucas_primality 46590046879 (21 : ZMod 46590046879) ?_ (fun q hq hd => ?_)
  · rw [show 46590046879-1=46590046878 by norm_num]
    reduce_mod_char
  · have e : 46590046879-1 = [2^1, 3^1, 31^2, 67^1, 83^1, 1453^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/2=23295023439 by norm_num]
      have value : (21:ZMod 46590046879)^23295023439=((46590046878:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/3=15530015626 by norm_num]
      have value : (21:ZMod 46590046879)^15530015626=((44535092619:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/31=1502904738 by norm_num]
      have value : (21:ZMod 46590046879)^1502904738=((44195838893:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/67=695373834 by norm_num]
      have value : (21:ZMod 46590046879)^695373834=((18300910996:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/83=561325866 by norm_num]
      have value : (21:ZMod 46590046879)^561325866=((26472171310:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46590046879-1)/1453=32064726 by norm_num]
      have value : (21:ZMod 46590046879)^32064726=((29620272270:ℕ):ZMod 46590046879) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_46605286061 : Nat.Prime 46605286061 := by
  refine lucas_primality 46605286061 (2 : ZMod 46605286061) ?_ (fun q hq hd => ?_)
  · rw [show 46605286061-1=46605286060 by norm_num]
    reduce_mod_char
  · have e : 46605286061-1 = [2^2, 5^1, 53^1, 383^1, 114797^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46605286061-1)/2=23302643030 by norm_num]
      have value : (2:ZMod 46605286061)^23302643030=((46605286060:ℕ):ZMod 46605286061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46605286061-1)/5=9321057212 by norm_num]
      have value : (2:ZMod 46605286061)^9321057212=((40431757876:ℕ):ZMod 46605286061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46605286061-1)/53=879345020 by norm_num]
      have value : (2:ZMod 46605286061)^879345020=((6425194769:ℕ):ZMod 46605286061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46605286061-1)/383=121684820 by norm_num]
      have value : (2:ZMod 46605286061)^121684820=((35177837547:ℕ):ZMod 46605286061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46605286061-1)/114797=405980 by norm_num]
      have value : (2:ZMod 46605286061)^405980=((3140641163:ℕ):ZMod 46605286061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_46867050823 : Nat.Prime 46867050823 := by
  refine lucas_primality 46867050823 (6 : ZMod 46867050823) ?_ (fun q hq hd => ?_)
  · rw [show 46867050823-1=46867050822 by norm_num]
    reduce_mod_char
  · have e : 46867050823-1 = [2^1, 3^1, 491^1, 1867^1, 8521^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46867050823-1)/2=23433525411 by norm_num]
      have value : (6:ZMod 46867050823)^23433525411=((46867050822:ℕ):ZMod 46867050823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46867050823-1)/3=15622350274 by norm_num]
      have value : (6:ZMod 46867050823)^15622350274=((37132065441:ℕ):ZMod 46867050823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46867050823-1)/491=95452242 by norm_num]
      have value : (6:ZMod 46867050823)^95452242=((5630316897:ℕ):ZMod 46867050823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46867050823-1)/1867=25102866 by norm_num]
      have value : (6:ZMod 46867050823)^25102866=((20219274746:ℕ):ZMod 46867050823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46867050823-1)/8521=5500182 by norm_num]
      have value : (6:ZMod 46867050823)^5500182=((29026240476:ℕ):ZMod 46867050823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_50323020061 : Nat.Prime 50323020061 := by
  refine lucas_primality 50323020061 (6 : ZMod 50323020061) ?_ (fun q hq hd => ?_)
  · rw [show 50323020061-1=50323020060 by norm_num]
    reduce_mod_char
  · have e : 50323020061-1 = [2^2, 3^1, 5^1, 838717001^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50323020061-1)/2=25161510030 by norm_num]
      have value : (6:ZMod 50323020061)^25161510030=((50323020060:ℕ):ZMod 50323020061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50323020061-1)/3=16774340020 by norm_num]
      have value : (6:ZMod 50323020061)^16774340020=((41346489835:ℕ):ZMod 50323020061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50323020061-1)/5=10064604012 by norm_num]
      have value : (6:ZMod 50323020061)^10064604012=((1871995556:ℕ):ZMod 50323020061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_838717001).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50323020061-1)/838717001=60 by norm_num]
      have value : (6:ZMod 50323020061)^60=((1397487410:ℕ):ZMod 50323020061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_50980748009 : Nat.Prime 50980748009 := by
  refine lucas_primality 50980748009 (6 : ZMod 50980748009) ?_ (fun q hq hd => ?_)
  · rw [show 50980748009-1=50980748008 by norm_num]
    reduce_mod_char
  · have e : 50980748009-1 = [2^3, 337^1, 18909773^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50980748009-1)/2=25490374004 by norm_num]
      have value : (6:ZMod 50980748009)^25490374004=((50980748008:ℕ):ZMod 50980748009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50980748009-1)/337=151278184 by norm_num]
      have value : (6:ZMod 50980748009)^151278184=((30125340654:ℕ):ZMod 50980748009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18909773).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50980748009-1)/18909773=2696 by norm_num]
      have value : (6:ZMod 50980748009)^2696=((9774229846:ℕ):ZMod 50980748009) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_56181324541 : Nat.Prime 56181324541 := by
  refine lucas_primality 56181324541 (19 : ZMod 56181324541) ?_ (fun q hq hd => ?_)
  · rw [show 56181324541-1=56181324540 by norm_num]
    reduce_mod_char
  · have e : 56181324541-1 = [2^2, 3^1, 5^1, 11^1, 1117^1, 76207^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/2=28090662270 by norm_num]
      have value : (19:ZMod 56181324541)^28090662270=((56181324540:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/3=18727108180 by norm_num]
      have value : (19:ZMod 56181324541)^18727108180=((41047215177:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/5=11236264908 by norm_num]
      have value : (19:ZMod 56181324541)^11236264908=((49394206308:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/11=5107393140 by norm_num]
      have value : (19:ZMod 56181324541)^5107393140=((17284713075:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/1117=50296620 by norm_num]
      have value : (19:ZMod 56181324541)^50296620=((7422369629:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56181324541-1)/76207=737220 by norm_num]
      have value : (19:ZMod 56181324541)^737220=((40929735608:ℕ):ZMod 56181324541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_57821512027 : Nat.Prime 57821512027 := by
  refine lucas_primality 57821512027 (2 : ZMod 57821512027) ?_ (fun q hq hd => ?_)
  · rw [show 57821512027-1=57821512026 by norm_num]
    reduce_mod_char
  · have e : 57821512027-1 = [2^1, 3^1, 1801^1, 5350871^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57821512027-1)/2=28910756013 by norm_num]
      have value : (2:ZMod 57821512027)^28910756013=((57821512026:ℕ):ZMod 57821512027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57821512027-1)/3=19273837342 by norm_num]
      have value : (2:ZMod 57821512027)^19273837342=((32128951275:ℕ):ZMod 57821512027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57821512027-1)/1801=32105226 by norm_num]
      have value : (2:ZMod 57821512027)^32105226=((5171017022:ℕ):ZMod 57821512027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_5350871).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57821512027-1)/5350871=10806 by norm_num]
      have value : (2:ZMod 57821512027)^10806=((16791037304:ℕ):ZMod 57821512027) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_66820932817 : Nat.Prime 66820932817 := by
  refine lucas_primality 66820932817 (5 : ZMod 66820932817) ?_ (fun q hq hd => ?_)
  · rw [show 66820932817-1=66820932816 by norm_num]
    reduce_mod_char
  · have e : 66820932817-1 = [2^4, 3^1, 11^1, 373^1, 339289^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (66820932817-1)/2=33410466408 by norm_num]
      have value : (5:ZMod 66820932817)^33410466408=((66820932816:ℕ):ZMod 66820932817) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (66820932817-1)/3=22273644272 by norm_num]
      have value : (5:ZMod 66820932817)^22273644272=((41516334834:ℕ):ZMod 66820932817) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (66820932817-1)/11=6074630256 by norm_num]
      have value : (5:ZMod 66820932817)^6074630256=((54495508906:ℕ):ZMod 66820932817) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (66820932817-1)/373=179144592 by norm_num]
      have value : (5:ZMod 66820932817)^179144592=((5198616381:ℕ):ZMod 66820932817) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (66820932817-1)/339289=196944 by norm_num]
      have value : (5:ZMod 66820932817)^196944=((48506898966:ℕ):ZMod 66820932817) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_68153928977 : Nat.Prime 68153928977 := by
  refine lucas_primality 68153928977 (3 : ZMod 68153928977) ?_ (fun q hq hd => ?_)
  · rw [show 68153928977-1=68153928976 by norm_num]
    reduce_mod_char
  · have e : 68153928977-1 = [2^4, 7^1, 101^1, 6024923^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68153928977-1)/2=34076964488 by norm_num]
      have value : (3:ZMod 68153928977)^34076964488=((68153928976:ℕ):ZMod 68153928977) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68153928977-1)/7=9736275568 by norm_num]
      have value : (3:ZMod 68153928977)^9736275568=((66174041011:ℕ):ZMod 68153928977) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68153928977-1)/101=674791376 by norm_num]
      have value : (3:ZMod 68153928977)^674791376=((29252310821:ℕ):ZMod 68153928977) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6024923).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68153928977-1)/6024923=11312 by norm_num]
      have value : (3:ZMod 68153928977)^11312=((20696955082:ℕ):ZMod 68153928977) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_73065267949 : Nat.Prime 73065267949 := by
  refine lucas_primality 73065267949 (10 : ZMod 73065267949) ?_ (fun q hq hd => ?_)
  · rw [show 73065267949-1=73065267948 by norm_num]
    reduce_mod_char
  · have e : 73065267949-1 = [2^2, 3^1, 59^1, 103199531^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (73065267949-1)/2=36532633974 by norm_num]
      have value : (10:ZMod 73065267949)^36532633974=((73065267948:ℕ):ZMod 73065267949) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (73065267949-1)/3=24355089316 by norm_num]
      have value : (10:ZMod 73065267949)^24355089316=((46322995489:ℕ):ZMod 73065267949) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (73065267949-1)/59=1238394372 by norm_num]
      have value : (10:ZMod 73065267949)^1238394372=((19224019283:ℕ):ZMod 73065267949) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_103199531).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (73065267949-1)/103199531=708 by norm_num]
      have value : (10:ZMod 73065267949)^708=((67715212669:ℕ):ZMod 73065267949) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_80710910117 : Nat.Prime 80710910117 := by
  refine lucas_primality 80710910117 (2 : ZMod 80710910117) ?_ (fun q hq hd => ?_)
  · rw [show 80710910117-1=80710910116 by norm_num]
    reduce_mod_char
  · have e : 80710910117-1 = [2^2, 743^1, 3607^1, 7529^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (80710910117-1)/2=40355455058 by norm_num]
      have value : (2:ZMod 80710910117)^40355455058=((80710910116:ℕ):ZMod 80710910117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (80710910117-1)/743=108628412 by norm_num]
      have value : (2:ZMod 80710910117)^108628412=((31665024805:ℕ):ZMod 80710910117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (80710910117-1)/3607=22376188 by norm_num]
      have value : (2:ZMod 80710910117)^22376188=((75860435933:ℕ):ZMod 80710910117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (80710910117-1)/7529=10720004 by norm_num]
      have value : (2:ZMod 80710910117)^10720004=((25455576045:ℕ):ZMod 80710910117) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_86102831261 : Nat.Prime 86102831261 := by
  refine lucas_primality 86102831261 (2 : ZMod 86102831261) ?_ (fun q hq hd => ?_)
  · rw [show 86102831261-1=86102831260 by norm_num]
    reduce_mod_char
  · have e : 86102831261-1 = [2^2, 5^1, 557^1, 617^1, 12527^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (86102831261-1)/2=43051415630 by norm_num]
      have value : (2:ZMod 86102831261)^43051415630=((86102831260:ℕ):ZMod 86102831261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (86102831261-1)/5=17220566252 by norm_num]
      have value : (2:ZMod 86102831261)^17220566252=((6618364158:ℕ):ZMod 86102831261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (86102831261-1)/557=154583180 by norm_num]
      have value : (2:ZMod 86102831261)^154583180=((56714734154:ℕ):ZMod 86102831261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (86102831261-1)/617=139550780 by norm_num]
      have value : (2:ZMod 86102831261)^139550780=((63365013424:ℕ):ZMod 86102831261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (86102831261-1)/12527=6873380 by norm_num]
      have value : (2:ZMod 86102831261)^6873380=((20163380001:ℕ):ZMod 86102831261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_88257028063 : Nat.Prime 88257028063 := by
  refine lucas_primality 88257028063 (6 : ZMod 88257028063) ?_ (fun q hq hd => ?_)
  · rw [show 88257028063-1=88257028062 by norm_num]
    reduce_mod_char
  · have e : 88257028063-1 = [2^1, 3^1, 7^2, 17^1, 1987^1, 8887^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/2=44128514031 by norm_num]
      have value : (6:ZMod 88257028063)^44128514031=((88257028062:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/3=29419009354 by norm_num]
      have value : (6:ZMod 88257028063)^29419009354=((27508158464:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/7=12608146866 by norm_num]
      have value : (6:ZMod 88257028063)^12608146866=((73770286922:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/17=5191589886 by norm_num]
      have value : (6:ZMod 88257028063)^5191589886=((75465423468:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/1987=44417226 by norm_num]
      have value : (6:ZMod 88257028063)^44417226=((60356832405:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (88257028063-1)/8887=9931026 by norm_num]
      have value : (6:ZMod 88257028063)^9931026=((11530010027:ℕ):ZMod 88257028063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_100344347549 : Nat.Prime 100344347549 := by
  refine lucas_primality 100344347549 (2 : ZMod 100344347549) ?_ (fun q hq hd => ?_)
  · rw [show 100344347549-1=100344347548 by norm_num]
    reduce_mod_char
  · have e : 100344347549-1 = [2^2, 509^1, 49285043^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100344347549-1)/2=50172173774 by norm_num]
      have value : (2:ZMod 100344347549)^50172173774=((100344347548:ℕ):ZMod 100344347549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100344347549-1)/509=197140172 by norm_num]
      have value : (2:ZMod 100344347549)^197140172=((52493259498:ℕ):ZMod 100344347549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_49285043).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100344347549-1)/49285043=2036 by norm_num]
      have value : (2:ZMod 100344347549)^2036=((93276874898:ℕ):ZMod 100344347549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_161763628157 : Nat.Prime 161763628157 := by
  refine lucas_primality 161763628157 (2 : ZMod 161763628157) ?_ (fun q hq hd => ?_)
  · rw [show 161763628157-1=161763628156 by norm_num]
    reduce_mod_char
  · have e : 161763628157-1 = [2^2, 13^1, 3110839003^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (161763628157-1)/2=80881814078 by norm_num]
      have value : (2:ZMod 161763628157)^80881814078=((161763628156:ℕ):ZMod 161763628157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (161763628157-1)/13=12443356012 by norm_num]
      have value : (2:ZMod 161763628157)^12443356012=((32853459773:ℕ):ZMod 161763628157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3110839003).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (161763628157-1)/3110839003=52 by norm_num]
      have value : (2:ZMod 161763628157)^52=((100219479616:ℕ):ZMod 161763628157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_176018423311 : Nat.Prime 176018423311 := by
  refine lucas_primality 176018423311 (15 : ZMod 176018423311) ?_ (fun q hq hd => ?_)
  · rw [show 176018423311-1=176018423310 by norm_num]
    reduce_mod_char
  · have e : 176018423311-1 = [2^1, 3^2, 5^1, 199^1, 1861^1, 5281^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/2=88009211655 by norm_num]
      have value : (15:ZMod 176018423311)^88009211655=((176018423310:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/3=58672807770 by norm_num]
      have value : (15:ZMod 176018423311)^58672807770=((39689939523:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/5=35203684662 by norm_num]
      have value : (15:ZMod 176018423311)^35203684662=((40532903376:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/199=884514690 by norm_num]
      have value : (15:ZMod 176018423311)^884514690=((13463772691:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/1861=94582710 by norm_num]
      have value : (15:ZMod 176018423311)^94582710=((86316065112:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (176018423311-1)/5281=33330510 by norm_num]
      have value : (15:ZMod 176018423311)^33330510=((74796678890:ℕ):ZMod 176018423311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_178220892103 : Nat.Prime 178220892103 := by
  refine lucas_primality 178220892103 (3 : ZMod 178220892103) ?_ (fun q hq hd => ?_)
  · rw [show 178220892103-1=178220892102 by norm_num]
    reduce_mod_char
  · have e : 178220892103-1 = [2^1, 3^1, 11^1, 2700316547^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (178220892103-1)/2=89110446051 by norm_num]
      have value : (3:ZMod 178220892103)^89110446051=((178220892102:ℕ):ZMod 178220892103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (178220892103-1)/3=59406964034 by norm_num]
      have value : (3:ZMod 178220892103)^59406964034=((71097785770:ℕ):ZMod 178220892103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (178220892103-1)/11=16201899282 by norm_num]
      have value : (3:ZMod 178220892103)^16201899282=((53619595967:ℕ):ZMod 178220892103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2700316547).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (178220892103-1)/2700316547=66 by norm_num]
      have value : (3:ZMod 178220892103)^66=((114332280431:ℕ):ZMod 178220892103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_186456126421 : Nat.Prime 186456126421 := by
  refine lucas_primality 186456126421 (10 : ZMod 186456126421) ?_ (fun q hq hd => ?_)
  · rw [show 186456126421-1=186456126420 by norm_num]
    reduce_mod_char
  · have e : 186456126421-1 = [2^2, 3^3, 5^1, 67^1, 5153569^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (186456126421-1)/2=93228063210 by norm_num]
      have value : (10:ZMod 186456126421)^93228063210=((186456126420:ℕ):ZMod 186456126421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (186456126421-1)/3=62152042140 by norm_num]
      have value : (10:ZMod 186456126421)^62152042140=((15387206152:ℕ):ZMod 186456126421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (186456126421-1)/5=37291225284 by norm_num]
      have value : (10:ZMod 186456126421)^37291225284=((111990629759:ℕ):ZMod 186456126421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (186456126421-1)/67=2782927260 by norm_num]
      have value : (10:ZMod 186456126421)^2782927260=((108661844574:ℕ):ZMod 186456126421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_5153569).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (186456126421-1)/5153569=36180 by norm_num]
      have value : (10:ZMod 186456126421)^36180=((67813594066:ℕ):ZMod 186456126421) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_304586922121 : Nat.Prime 304586922121 := by
  refine lucas_primality 304586922121 (19 : ZMod 304586922121) ?_ (fun q hq hd => ?_)
  · rw [show 304586922121-1=304586922120 by norm_num]
    reduce_mod_char
  · have e : 304586922121-1 = [2^3, 3^1, 5^1, 13^2, 41^1, 337^1, 1087^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/2=152293461060 by norm_num]
      have value : (19:ZMod 304586922121)^152293461060=((304586922120:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/3=101528974040 by norm_num]
      have value : (19:ZMod 304586922121)^101528974040=((32310610263:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/5=60917384424 by norm_num]
      have value : (19:ZMod 304586922121)^60917384424=((213026420282:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/13=23429763240 by norm_num]
      have value : (19:ZMod 304586922121)^23429763240=((113886444013:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/41=7428949320 by norm_num]
      have value : (19:ZMod 304586922121)^7428949320=((22169883792:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/337=903818760 by norm_num]
      have value : (19:ZMod 304586922121)^903818760=((163908231094:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (304586922121-1)/1087=280208760 by norm_num]
      have value : (19:ZMod 304586922121)^280208760=((136672454285:ℕ):ZMod 304586922121) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_346911635857 : Nat.Prime 346911635857 := by
  refine lucas_primality 346911635857 (5 : ZMod 346911635857) ?_ (fun q hq hd => ?_)
  · rw [show 346911635857-1=346911635856 by norm_num]
    reduce_mod_char
  · have e : 346911635857-1 = [2^4, 3^1, 661^1, 10933927^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (346911635857-1)/2=173455817928 by norm_num]
      have value : (5:ZMod 346911635857)^173455817928=((346911635856:ℕ):ZMod 346911635857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (346911635857-1)/3=115637211952 by norm_num]
      have value : (5:ZMod 346911635857)^115637211952=((311955436666:ℕ):ZMod 346911635857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (346911635857-1)/661=524828496 by norm_num]
      have value : (5:ZMod 346911635857)^524828496=((236340921081:ℕ):ZMod 346911635857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_10933927).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (346911635857-1)/10933927=31728 by norm_num]
      have value : (5:ZMod 346911635857)^31728=((218346629986:ℕ):ZMod 346911635857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_628782170281 : Nat.Prime 628782170281 := by
  refine lucas_primality 628782170281 (13 : ZMod 628782170281) ?_ (fun q hq hd => ?_)
  · rw [show 628782170281-1=628782170280 by norm_num]
    reduce_mod_char
  · have e : 628782170281-1 = [2^3, 3^1, 5^1, 11^1, 59^1, 769^1, 10499^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/2=314391085140 by norm_num]
      have value : (13:ZMod 628782170281)^314391085140=((628782170280:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/3=209594056760 by norm_num]
      have value : (13:ZMod 628782170281)^209594056760=((194630411697:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/5=125756434056 by norm_num]
      have value : (13:ZMod 628782170281)^125756434056=((439342522385:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/11=57162015480 by norm_num]
      have value : (13:ZMod 628782170281)^57162015480=((82703011702:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/59=10657324920 by norm_num]
      have value : (13:ZMod 628782170281)^10657324920=((436245559745:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/769=817662120 by norm_num]
      have value : (13:ZMod 628782170281)^817662120=((95824488669:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (628782170281-1)/10499=59889720 by norm_num]
      have value : (13:ZMod 628782170281)^59889720=((332097587892:ℕ):ZMod 628782170281) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_656366176549 : Nat.Prime 656366176549 := by
  refine lucas_primality 656366176549 (2 : ZMod 656366176549) ?_ (fun q hq hd => ?_)
  · rw [show 656366176549-1=656366176548 by norm_num]
    reduce_mod_char
  · have e : 656366176549-1 = [2^2, 3^2, 1753^1, 10400681^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (656366176549-1)/2=328183088274 by norm_num]
      have value : (2:ZMod 656366176549)^328183088274=((656366176548:ℕ):ZMod 656366176549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (656366176549-1)/3=218788725516 by norm_num]
      have value : (2:ZMod 656366176549)^218788725516=((98027917480:ℕ):ZMod 656366176549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (656366176549-1)/1753=374424516 by norm_num]
      have value : (2:ZMod 656366176549)^374424516=((267027389983:ℕ):ZMod 656366176549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_10400681).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (656366176549-1)/10400681=63108 by norm_num]
      have value : (2:ZMod 656366176549)^63108=((635006260525:ℕ):ZMod 656366176549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_716472870601 : Nat.Prime 716472870601 := by
  refine lucas_primality 716472870601 (7 : ZMod 716472870601) ?_ (fun q hq hd => ?_)
  · rw [show 716472870601-1=716472870600 by norm_num]
    reduce_mod_char
  · have e : 716472870601-1 = [2^3, 3^1, 5^2, 571^1, 2091281^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (716472870601-1)/2=358236435300 by norm_num]
      have value : (7:ZMod 716472870601)^358236435300=((716472870600:ℕ):ZMod 716472870601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (716472870601-1)/3=238824290200 by norm_num]
      have value : (7:ZMod 716472870601)^238824290200=((16081115631:ℕ):ZMod 716472870601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (716472870601-1)/5=143294574120 by norm_num]
      have value : (7:ZMod 716472870601)^143294574120=((709752084915:ℕ):ZMod 716472870601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (716472870601-1)/571=1254768600 by norm_num]
      have value : (7:ZMod 716472870601)^1254768600=((141809733489:ℕ):ZMod 716472870601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2091281).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (716472870601-1)/2091281=342600 by norm_num]
      have value : (7:ZMod 716472870601)^342600=((661720621601:ℕ):ZMod 716472870601) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_789125079571 : Nat.Prime 789125079571 := by
  refine lucas_primality 789125079571 (2 : ZMod 789125079571) ?_ (fun q hq hd => ?_)
  · rw [show 789125079571-1=789125079570 by norm_num]
    reduce_mod_char
  · have e : 789125079571-1 = [2^1, 3^1, 5^1, 47^1, 683^1, 819419^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/2=394562539785 by norm_num]
      have value : (2:ZMod 789125079571)^394562539785=((789125079570:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/3=263041693190 by norm_num]
      have value : (2:ZMod 789125079571)^263041693190=((274837985183:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/5=157825015914 by norm_num]
      have value : (2:ZMod 789125079571)^157825015914=((157536095933:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/47=16789895310 by norm_num]
      have value : (2:ZMod 789125079571)^16789895310=((503312211644:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/683=1155380790 by norm_num]
      have value : (2:ZMod 789125079571)^1155380790=((102677038696:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (789125079571-1)/819419=963030 by norm_num]
      have value : (2:ZMod 789125079571)^963030=((562359307382:ℕ):ZMod 789125079571) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_906312879713 : Nat.Prime 906312879713 := by
  refine lucas_primality 906312879713 (3 : ZMod 906312879713) ?_ (fun q hq hd => ?_)
  · rw [show 906312879713-1=906312879712 by norm_num]
    reduce_mod_char
  · have e : 906312879713-1 = [2^5, 17^1, 61^1, 27311743^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (906312879713-1)/2=453156439856 by norm_num]
      have value : (3:ZMod 906312879713)^453156439856=((906312879712:ℕ):ZMod 906312879713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (906312879713-1)/17=53312522336 by norm_num]
      have value : (3:ZMod 906312879713)^53312522336=((881667858810:ℕ):ZMod 906312879713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (906312879713-1)/61=14857588192 by norm_num]
      have value : (3:ZMod 906312879713)^14857588192=((796351909991:ℕ):ZMod 906312879713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_27311743).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (906312879713-1)/27311743=33184 by norm_num]
      have value : (3:ZMod 906312879713)^33184=((394126297897:ℕ):ZMod 906312879713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_917260056569 : Nat.Prime 917260056569 := by
  refine lucas_primality 917260056569 (3 : ZMod 917260056569) ?_ (fun q hq hd => ?_)
  · rw [show 917260056569-1=917260056568 by norm_num]
    reduce_mod_char
  · have e : 917260056569-1 = [2^3, 79^1, 11927^1, 121687^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (917260056569-1)/2=458630028284 by norm_num]
      have value : (3:ZMod 917260056569)^458630028284=((917260056568:ℕ):ZMod 917260056569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (917260056569-1)/79=11610886792 by norm_num]
      have value : (3:ZMod 917260056569)^11610886792=((350962597687:ℕ):ZMod 917260056569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (917260056569-1)/11927=76906184 by norm_num]
      have value : (3:ZMod 917260056569)^76906184=((161215506955:ℕ):ZMod 917260056569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (917260056569-1)/121687=7537864 by norm_num]
      have value : (3:ZMod 917260056569)^7537864=((634286524032:ℕ):ZMod 917260056569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1026513968671 : Nat.Prime 1026513968671 := by
  refine lucas_primality 1026513968671 (6 : ZMod 1026513968671) ?_ (fun q hq hd => ?_)
  · rw [show 1026513968671-1=1026513968670 by norm_num]
    reduce_mod_char
  · have e : 1026513968671-1 = [2^1, 3^2, 5^1, 67^1, 1381^1, 123269^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/2=513256984335 by norm_num]
      have value : (6:ZMod 1026513968671)^513256984335=((1026513968670:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/3=342171322890 by norm_num]
      have value : (6:ZMod 1026513968671)^342171322890=((784882805643:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/5=205302793734 by norm_num]
      have value : (6:ZMod 1026513968671)^205302793734=((816404334734:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/67=15321104010 by norm_num]
      have value : (6:ZMod 1026513968671)^15321104010=((311213260144:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/1381=743312070 by norm_num]
      have value : (6:ZMod 1026513968671)^743312070=((539513710165:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1026513968671-1)/123269=8327430 by norm_num]
      have value : (6:ZMod 1026513968671)^8327430=((695812778234:ℕ):ZMod 1026513968671) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1045210488629 : Nat.Prime 1045210488629 := by
  refine lucas_primality 1045210488629 (2 : ZMod 1045210488629) ?_ (fun q hq hd => ?_)
  · rw [show 1045210488629-1=1045210488628 by norm_num]
    reduce_mod_char
  · have e : 1045210488629-1 = [2^2, 563^1, 464125439^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1045210488629-1)/2=522605244314 by norm_num]
      have value : (2:ZMod 1045210488629)^522605244314=((1045210488628:ℕ):ZMod 1045210488629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1045210488629-1)/563=1856501756 by norm_num]
      have value : (2:ZMod 1045210488629)^1856501756=((551019078551:ℕ):ZMod 1045210488629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_464125439).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1045210488629-1)/464125439=2252 by norm_num]
      have value : (2:ZMod 1045210488629)^2252=((623062899200:ℕ):ZMod 1045210488629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1053433433551 : Nat.Prime 1053433433551 := by
  refine lucas_primality 1053433433551 (7 : ZMod 1053433433551) ?_ (fun q hq hd => ?_)
  · rw [show 1053433433551-1=1053433433550 by norm_num]
    reduce_mod_char
  · have e : 1053433433551-1 = [2^1, 3^1, 5^2, 61^1, 1699^1, 67763^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/2=526716716775 by norm_num]
      have value : (7:ZMod 1053433433551)^526716716775=((1053433433550:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/3=351144477850 by norm_num]
      have value : (7:ZMod 1053433433551)^351144477850=((179698683812:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/5=210686686710 by norm_num]
      have value : (7:ZMod 1053433433551)^210686686710=((588773718747:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/61=17269400550 by norm_num]
      have value : (7:ZMod 1053433433551)^17269400550=((298881920215:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/1699=620031450 by norm_num]
      have value : (7:ZMod 1053433433551)^620031450=((931864216994:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1053433433551-1)/67763=15545850 by norm_num]
      have value : (7:ZMod 1053433433551)^15545850=((785150609906:ℕ):ZMod 1053433433551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1346364828577 : Nat.Prime 1346364828577 := by
  refine lucas_primality 1346364828577 (5 : ZMod 1346364828577) ?_ (fun q hq hd => ?_)
  · rw [show 1346364828577-1=1346364828576 by norm_num]
    reduce_mod_char
  · have e : 1346364828577-1 = [2^5, 3^2, 607^1, 7701611^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1346364828577-1)/2=673182414288 by norm_num]
      have value : (5:ZMod 1346364828577)^673182414288=((1346364828576:ℕ):ZMod 1346364828577) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1346364828577-1)/3=448788276192 by norm_num]
      have value : (5:ZMod 1346364828577)^448788276192=((6742498508:ℕ):ZMod 1346364828577) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1346364828577-1)/607=2218063968 by norm_num]
      have value : (5:ZMod 1346364828577)^2218063968=((1334955197729:ℕ):ZMod 1346364828577) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_7701611).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1346364828577-1)/7701611=174816 by norm_num]
      have value : (5:ZMod 1346364828577)^174816=((183431708485:ℕ):ZMod 1346364828577) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1635952393057 : Nat.Prime 1635952393057 := by
  refine lucas_primality 1635952393057 (7 : ZMod 1635952393057) ?_ (fun q hq hd => ?_)
  · rw [show 1635952393057-1=1635952393056 by norm_num]
    reduce_mod_char
  · have e : 1635952393057-1 = [2^5, 3^1, 17041170761^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1635952393057-1)/2=817976196528 by norm_num]
      have value : (7:ZMod 1635952393057)^817976196528=((1635952393056:ℕ):ZMod 1635952393057) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1635952393057-1)/3=545317464352 by norm_num]
      have value : (7:ZMod 1635952393057)^545317464352=((1125844158791:ℕ):ZMod 1635952393057) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_17041170761).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1635952393057-1)/17041170761=96 by norm_num]
      have value : (7:ZMod 1635952393057)^96=((1132003840518:ℕ):ZMod 1635952393057) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1641889897357 : Nat.Prime 1641889897357 := by
  refine lucas_primality 1641889897357 (11 : ZMod 1641889897357) ?_ (fun q hq hd => ?_)
  · rw [show 1641889897357-1=1641889897356 by norm_num]
    reduce_mod_char
  · have e : 1641889897357-1 = [2^2, 3^1, 17^1, 1109^1, 7257421^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1641889897357-1)/2=820944948678 by norm_num]
      have value : (11:ZMod 1641889897357)^820944948678=((1641889897356:ℕ):ZMod 1641889897357) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1641889897357-1)/3=547296632452 by norm_num]
      have value : (11:ZMod 1641889897357)^547296632452=((291635736617:ℕ):ZMod 1641889897357) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1641889897357-1)/17=96581758668 by norm_num]
      have value : (11:ZMod 1641889897357)^96581758668=((1407566954075:ℕ):ZMod 1641889897357) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1641889897357-1)/1109=1480513884 by norm_num]
      have value : (11:ZMod 1641889897357)^1480513884=((42399886682:ℕ):ZMod 1641889897357) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_7257421).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1641889897357-1)/7257421=226236 by norm_num]
      have value : (11:ZMod 1641889897357)^226236=((788182742371:ℕ):ZMod 1641889897357) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1643345675311 : Nat.Prime 1643345675311 := by
  refine lucas_primality 1643345675311 (7 : ZMod 1643345675311) ?_ (fun q hq hd => ?_)
  · rw [show 1643345675311-1=1643345675310 by norm_num]
    reduce_mod_char
  · have e : 1643345675311-1 = [2^1, 3^1, 5^1, 23^1, 7321^1, 325319^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/2=821672837655 by norm_num]
      have value : (7:ZMod 1643345675311)^821672837655=((1643345675310:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/3=547781891770 by norm_num]
      have value : (7:ZMod 1643345675311)^547781891770=((933671017122:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/5=328669135062 by norm_num]
      have value : (7:ZMod 1643345675311)^328669135062=((60916588442:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/23=71449811970 by norm_num]
      have value : (7:ZMod 1643345675311)^71449811970=((1048401491903:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/7321=224470110 by norm_num]
      have value : (7:ZMod 1643345675311)^224470110=((755288109981:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1643345675311-1)/325319=5051490 by norm_num]
      have value : (7:ZMod 1643345675311)^5051490=((296985392326:ℕ):ZMod 1643345675311) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1697011549927 : Nat.Prime 1697011549927 := by
  refine lucas_primality 1697011549927 (5 : ZMod 1697011549927) ?_ (fun q hq hd => ?_)
  · rw [show 1697011549927-1=1697011549926 by norm_num]
    reduce_mod_char
  · have e : 1697011549927-1 = [2^1, 3^1, 7^2, 11^1, 43^1, 1181^1, 10333^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/2=848505774963 by norm_num]
      have value : (5:ZMod 1697011549927)^848505774963=((1697011549926:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/3=565670516642 by norm_num]
      have value : (5:ZMod 1697011549927)^565670516642=((1040881535191:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/7=242430221418 by norm_num]
      have value : (5:ZMod 1697011549927)^242430221418=((44801391846:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/11=154273777266 by norm_num]
      have value : (5:ZMod 1697011549927)^154273777266=((798443361771:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/43=39465384882 by norm_num]
      have value : (5:ZMod 1697011549927)^39465384882=((1437746668176:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/1181=1436927646 by norm_num]
      have value : (5:ZMod 1697011549927)^1436927646=((1679039174446:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1697011549927-1)/10333=164232222 by norm_num]
      have value : (5:ZMod 1697011549927)^164232222=((1104614415172:ℕ):ZMod 1697011549927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1938920305351 : Nat.Prime 1938920305351 := by
  refine lucas_primality 1938920305351 (28 : ZMod 1938920305351) ?_ (fun q hq hd => ?_)
  · rw [show 1938920305351-1=1938920305350 by norm_num]
    reduce_mod_char
  · have e : 1938920305351-1 = [2^1, 3^1, 5^2, 7^2, 1319^1, 199999^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/2=969460152675 by norm_num]
      have value : (28:ZMod 1938920305351)^969460152675=((1938920305350:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/3=646306768450 by norm_num]
      have value : (28:ZMod 1938920305351)^646306768450=((1676941196984:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/5=387784061070 by norm_num]
      have value : (28:ZMod 1938920305351)^387784061070=((1372737456459:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/7=276988615050 by norm_num]
      have value : (28:ZMod 1938920305351)^276988615050=((890328220866:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/1319=1469992650 by norm_num]
      have value : (28:ZMod 1938920305351)^1469992650=((363658781876:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1938920305351-1)/199999=9694650 by norm_num]
      have value : (28:ZMod 1938920305351)^9694650=((1222571593793:ℕ):ZMod 1938920305351) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1940589802793 : Nat.Prime 1940589802793 := by
  refine lucas_primality 1940589802793 (3 : ZMod 1940589802793) ?_ (fun q hq hd => ?_)
  · rw [show 1940589802793-1=1940589802792 by norm_num]
    reduce_mod_char
  · have e : 1940589802793-1 = [2^3, 489851^1, 495199^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1940589802793-1)/2=970294901396 by norm_num]
      have value : (3:ZMod 1940589802793)^970294901396=((1940589802792:ℕ):ZMod 1940589802793) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1940589802793-1)/489851=3961592 by norm_num]
      have value : (3:ZMod 1940589802793)^3961592=((1089986285803:ℕ):ZMod 1940589802793) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1940589802793-1)/495199=3918808 by norm_num]
      have value : (3:ZMod 1940589802793)^3918808=((1795571637575:ℕ):ZMod 1940589802793) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1994925871283 : Nat.Prime 1994925871283 := by
  refine lucas_primality 1994925871283 (2 : ZMod 1994925871283) ?_ (fun q hq hd => ?_)
  · rw [show 1994925871283-1=1994925871282 by norm_num]
    reduce_mod_char
  · have e : 1994925871283-1 = [2^1, 3499^1, 285070859^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1994925871283-1)/2=997462935641 by norm_num]
      have value : (2:ZMod 1994925871283)^997462935641=((1994925871282:ℕ):ZMod 1994925871283) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1994925871283-1)/3499=570141718 by norm_num]
      have value : (2:ZMod 1994925871283)^570141718=((990607568159:ℕ):ZMod 1994925871283) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_285070859).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1994925871283-1)/285070859=6998 by norm_num]
      have value : (2:ZMod 1994925871283)^6998=((843765603044:ℕ):ZMod 1994925871283) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2060670101053 : Nat.Prime 2060670101053 := by
  refine lucas_primality 2060670101053 (5 : ZMod 2060670101053) ?_ (fun q hq hd => ?_)
  · rw [show 2060670101053-1=2060670101052 by norm_num]
    reduce_mod_char
  · have e : 2060670101053-1 = [2^2, 3^1, 19^1, 9038026759^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2060670101053-1)/2=1030335050526 by norm_num]
      have value : (5:ZMod 2060670101053)^1030335050526=((2060670101052:ℕ):ZMod 2060670101053) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2060670101053-1)/3=686890033684 by norm_num]
      have value : (5:ZMod 2060670101053)^686890033684=((1222177707424:ℕ):ZMod 2060670101053) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2060670101053-1)/19=108456321108 by norm_num]
      have value : (5:ZMod 2060670101053)^108456321108=((1578443752673:ℕ):ZMod 2060670101053) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_9038026759).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2060670101053-1)/9038026759=228 by norm_num]
      have value : (5:ZMod 2060670101053)^228=((1149843762604:ℕ):ZMod 2060670101053) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2232731563709 : Nat.Prime 2232731563709 := by
  refine lucas_primality 2232731563709 (2 : ZMod 2232731563709) ?_ (fun q hq hd => ?_)
  · rw [show 2232731563709-1=2232731563708 by norm_num]
    reduce_mod_char
  · have e : 2232731563709-1 = [2^2, 53^1, 137^1, 173^1, 587^1, 757^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/2=1116365781854 by norm_num]
      have value : (2:ZMod 2232731563709)^1116365781854=((2232731563708:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/53=42127010636 by norm_num]
      have value : (2:ZMod 2232731563709)^42127010636=((797276116985:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/137=16297310684 by norm_num]
      have value : (2:ZMod 2232731563709)^16297310684=((512286462564:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/173=12905962796 by norm_num]
      have value : (2:ZMod 2232731563709)^12905962796=((629603073781:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/587=3803631284 by norm_num]
      have value : (2:ZMod 2232731563709)^3803631284=((1398157063384:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2232731563709-1)/757=2949447244 by norm_num]
      have value : (2:ZMod 2232731563709)^2949447244=((1252337356404:ℕ):ZMod 2232731563709) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2358286520017 : Nat.Prime 2358286520017 := by
  refine lucas_primality 2358286520017 (10 : ZMod 2358286520017) ?_ (fun q hq hd => ?_)
  · rw [show 2358286520017-1=2358286520016 by norm_num]
    reduce_mod_char
  · have e : 2358286520017-1 = [2^4, 3^1, 7^1, 479^1, 14652839^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2358286520017-1)/2=1179143260008 by norm_num]
      have value : (10:ZMod 2358286520017)^1179143260008=((2358286520016:ℕ):ZMod 2358286520017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2358286520017-1)/3=786095506672 by norm_num]
      have value : (10:ZMod 2358286520017)^786095506672=((2091613126891:ℕ):ZMod 2358286520017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2358286520017-1)/7=336898074288 by norm_num]
      have value : (10:ZMod 2358286520017)^336898074288=((2268333493854:ℕ):ZMod 2358286520017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2358286520017-1)/479=4923353904 by norm_num]
      have value : (10:ZMod 2358286520017)^4923353904=((1333963687235:ℕ):ZMod 2358286520017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14652839).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2358286520017-1)/14652839=160944 by norm_num]
      have value : (10:ZMod 2358286520017)^160944=((353323355428:ℕ):ZMod 2358286520017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3188571402521 : Nat.Prime 3188571402521 := by
  refine lucas_primality 3188571402521 (6 : ZMod 3188571402521) ?_ (fun q hq hd => ?_)
  · rw [show 3188571402521-1=3188571402520 by norm_num]
    reduce_mod_char
  · have e : 3188571402521-1 = [2^3, 5^1, 7^1, 23^1, 113^1, 4381591^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/2=1594285701260 by norm_num]
      have value : (6:ZMod 3188571402521)^1594285701260=((3188571402520:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/5=637714280504 by norm_num]
      have value : (6:ZMod 3188571402521)^637714280504=((2499012165085:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/7=455510200360 by norm_num]
      have value : (6:ZMod 3188571402521)^455510200360=((2379224808888:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/23=138633539240 by norm_num]
      have value : (6:ZMod 3188571402521)^138633539240=((2762832647577:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/113=28217446040 by norm_num]
      have value : (6:ZMod 3188571402521)^28217446040=((1262811821304:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4381591).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3188571402521-1)/4381591=727720 by norm_num]
      have value : (6:ZMod 3188571402521)^727720=((2448724284312:ℕ):ZMod 3188571402521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4193560353757 : Nat.Prime 4193560353757 := by
  refine lucas_primality 4193560353757 (2 : ZMod 4193560353757) ?_ (fun q hq hd => ?_)
  · rw [show 4193560353757-1=4193560353756 by norm_num]
    reduce_mod_char
  · have e : 4193560353757-1 = [2^2, 3^1, 1523^1, 229457231^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4193560353757-1)/2=2096780176878 by norm_num]
      have value : (2:ZMod 4193560353757)^2096780176878=((4193560353756:ℕ):ZMod 4193560353757) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4193560353757-1)/3=1397853451252 by norm_num]
      have value : (2:ZMod 4193560353757)^1397853451252=((4160925989333:ℕ):ZMod 4193560353757) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4193560353757-1)/1523=2753486772 by norm_num]
      have value : (2:ZMod 4193560353757)^2753486772=((915743162186:ℕ):ZMod 4193560353757) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_229457231).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4193560353757-1)/229457231=18276 by norm_num]
      have value : (2:ZMod 4193560353757)^18276=((2362206599851:ℕ):ZMod 4193560353757) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6987247925887 : Nat.Prime 6987247925887 := by
  refine lucas_primality 6987247925887 (6 : ZMod 6987247925887) ?_ (fun q hq hd => ?_)
  · rw [show 6987247925887-1=6987247925886 by norm_num]
    reduce_mod_char
  · have e : 6987247925887-1 = [2^1, 3^3, 23^1, 137^1, 1723^1, 23833^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/2=3493623962943 by norm_num]
      have value : (6:ZMod 6987247925887)^3493623962943=((6987247925886:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/3=2329082641962 by norm_num]
      have value : (6:ZMod 6987247925887)^2329082641962=((834344829987:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/23=303793388082 by norm_num]
      have value : (6:ZMod 6987247925887)^303793388082=((2794603864484:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/137=51001809678 by norm_num]
      have value : (6:ZMod 6987247925887)^51001809678=((2277626381209:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/1723=4055280282 by norm_num]
      have value : (6:ZMod 6987247925887)^4055280282=((5822653613812:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6987247925887-1)/23833=293175342 by norm_num]
      have value : (6:ZMod 6987247925887)^293175342=((6980783394845:ℕ):ZMod 6987247925887) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8060580739649 : Nat.Prime 8060580739649 := by
  refine lucas_primality 8060580739649 (3 : ZMod 8060580739649) ?_ (fun q hq hd => ?_)
  · rw [show 8060580739649-1=8060580739648 by norm_num]
    reduce_mod_char
  · have e : 8060580739649-1 = [2^6, 37^1, 1399^1, 2433139^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8060580739649-1)/2=4030290369824 by norm_num]
      have value : (3:ZMod 8060580739649)^4030290369824=((8060580739648:ℕ):ZMod 8060580739649) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8060580739649-1)/37=217853533504 by norm_num]
      have value : (3:ZMod 8060580739649)^217853533504=((7580057265272:ℕ):ZMod 8060580739649) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8060580739649-1)/1399=5761673152 by norm_num]
      have value : (3:ZMod 8060580739649)^5761673152=((1075693728266:ℕ):ZMod 8060580739649) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2433139).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8060580739649-1)/2433139=3312832 by norm_num]
      have value : (3:ZMod 8060580739649)^3312832=((3839773358097:ℕ):ZMod 8060580739649) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8329440546187 : Nat.Prime 8329440546187 := by
  refine lucas_primality 8329440546187 (2 : ZMod 8329440546187) ?_ (fun q hq hd => ?_)
  · rw [show 8329440546187-1=8329440546186 by norm_num]
    reduce_mod_char
  · have e : 8329440546187-1 = [2^1, 3^1, 19^1, 73065267949^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8329440546187-1)/2=4164720273093 by norm_num]
      have value : (2:ZMod 8329440546187)^4164720273093=((8329440546186:ℕ):ZMod 8329440546187) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8329440546187-1)/3=2776480182062 by norm_num]
      have value : (2:ZMod 8329440546187)^2776480182062=((7492164883988:ℕ):ZMod 8329440546187) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8329440546187-1)/19=438391607694 by norm_num]
      have value : (2:ZMod 8329440546187)^438391607694=((1131894994091:ℕ):ZMod 8329440546187) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_73065267949).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8329440546187-1)/73065267949=114 by norm_num]
      have value : (2:ZMod 8329440546187)^114=((6259082067016:ℕ):ZMod 8329440546187) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_10602811969987 : Nat.Prime 10602811969987 := by
  refine lucas_primality 10602811969987 (14 : ZMod 10602811969987) ?_ (fun q hq hd => ?_)
  · rw [show 10602811969987-1=10602811969986 by norm_num]
    reduce_mod_char
  · have e : 10602811969987-1 = [2^1, 3^1, 23^1, 1999^1, 38435203^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10602811969987-1)/2=5301405984993 by norm_num]
      have value : (14:ZMod 10602811969987)^5301405984993=((10602811969986:ℕ):ZMod 10602811969987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10602811969987-1)/3=3534270656662 by norm_num]
      have value : (14:ZMod 10602811969987)^3534270656662=((2666515866307:ℕ):ZMod 10602811969987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10602811969987-1)/23=460991824782 by norm_num]
      have value : (14:ZMod 10602811969987)^460991824782=((6501745039336:ℕ):ZMod 10602811969987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10602811969987-1)/1999=5304058014 by norm_num]
      have value : (14:ZMod 10602811969987)^5304058014=((1973412137718:ℕ):ZMod 10602811969987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_38435203).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10602811969987-1)/38435203=275862 by norm_num]
      have value : (14:ZMod 10602811969987)^275862=((10500083723355:ℕ):ZMod 10602811969987) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11785558282679 : Nat.Prime 11785558282679 := by
  refine lucas_primality 11785558282679 (11 : ZMod 11785558282679) ?_ (fun q hq hd => ?_)
  · rw [show 11785558282679-1=11785558282678 by norm_num]
    reduce_mod_char
  · have e : 11785558282679-1 = [2^1, 402851^1, 14627689^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11785558282679-1)/2=5892779141339 by norm_num]
      have value : (11:ZMod 11785558282679)^5892779141339=((11785558282678:ℕ):ZMod 11785558282679) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11785558282679-1)/402851=29255378 by norm_num]
      have value : (11:ZMod 11785558282679)^29255378=((5164022890221:ℕ):ZMod 11785558282679) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14627689).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11785558282679-1)/14627689=805702 by norm_num]
      have value : (11:ZMod 11785558282679)^805702=((5035848212775:ℕ):ZMod 11785558282679) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_12364020606319 : Nat.Prime 12364020606319 := by
  refine lucas_primality 12364020606319 (6 : ZMod 12364020606319) ?_ (fun q hq hd => ?_)
  · rw [show 12364020606319-1=12364020606318 by norm_num]
    reduce_mod_char
  · have e : 12364020606319-1 = [2^1, 3^1, 2060670101053^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12364020606319-1)/2=6182010303159 by norm_num]
      have value : (6:ZMod 12364020606319)^6182010303159=((12364020606318:ℕ):ZMod 12364020606319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12364020606319-1)/3=4121340202106 by norm_num]
      have value : (6:ZMod 12364020606319)^4121340202106=((7821020806805:ℕ):ZMod 12364020606319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2060670101053).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (12364020606319-1)/2060670101053=6 by norm_num]
      have value : (6:ZMod 12364020606319)^6=((46656:ℕ):ZMod 12364020606319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_18497742410113 : Nat.Prime 18497742410113 := by
  refine lucas_primality 18497742410113 (11 : ZMod 18497742410113) ?_ (fun q hq hd => ?_)
  · rw [show 18497742410113-1=18497742410112 by norm_num]
    reduce_mod_char
  · have e : 18497742410113-1 = [2^7, 3^1, 7^1, 457^1, 15058207^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18497742410113-1)/2=9248871205056 by norm_num]
      have value : (11:ZMod 18497742410113)^9248871205056=((18497742410112:ℕ):ZMod 18497742410113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18497742410113-1)/3=6165914136704 by norm_num]
      have value : (11:ZMod 18497742410113)^6165914136704=((5858855266646:ℕ):ZMod 18497742410113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18497742410113-1)/7=2642534630016 by norm_num]
      have value : (11:ZMod 18497742410113)^2642534630016=((4202287451597:ℕ):ZMod 18497742410113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18497742410113-1)/457=40476460416 by norm_num]
      have value : (11:ZMod 18497742410113)^40476460416=((18490807243255:ℕ):ZMod 18497742410113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_15058207).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18497742410113-1)/15058207=1228416 by norm_num]
      have value : (11:ZMod 18497742410113)^1228416=((13914235121395:ℕ):ZMod 18497742410113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_42775004361799 : Nat.Prime 42775004361799 := by
  refine lucas_primality 42775004361799 (3 : ZMod 42775004361799) ?_ (fun q hq hd => ?_)
  · rw [show 42775004361799-1=42775004361798 by norm_num]
    reduce_mod_char
  · have e : 42775004361799-1 = [2^1, 3^2, 19^1, 13049^1, 9584881^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42775004361799-1)/2=21387502180899 by norm_num]
      have value : (3:ZMod 42775004361799)^21387502180899=((42775004361798:ℕ):ZMod 42775004361799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42775004361799-1)/3=14258334787266 by norm_num]
      have value : (3:ZMod 42775004361799)^14258334787266=((18285044461581:ℕ):ZMod 42775004361799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42775004361799-1)/19=2251316019042 by norm_num]
      have value : (3:ZMod 42775004361799)^2251316019042=((27212052629438:ℕ):ZMod 42775004361799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42775004361799-1)/13049=3278029302 by norm_num]
      have value : (3:ZMod 42775004361799)^3278029302=((4352899859779:ℕ):ZMod 42775004361799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_9584881).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42775004361799-1)/9584881=4462758 by norm_num]
      have value : (3:ZMod 42775004361799)^4462758=((16777878194492:ℕ):ZMod 42775004361799) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_49805934796549 : Nat.Prime 49805934796549 := by
  refine lucas_primality 49805934796549 (10 : ZMod 49805934796549) ?_ (fun q hq hd => ?_)
  · rw [show 49805934796549-1=49805934796548 by norm_num]
    reduce_mod_char
  · have e : 49805934796549-1 = [2^2, 3^6, 7^1, 19^1, 71^1, 1051^1, 1721^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/2=24902967398274 by norm_num]
      have value : (10:ZMod 49805934796549)^24902967398274=((49805934796548:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/3=16601978265516 by norm_num]
      have value : (10:ZMod 49805934796549)^16601978265516=((26139051162069:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/7=7115133542364 by norm_num]
      have value : (10:ZMod 49805934796549)^7115133542364=((37857012889091:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/19=2621364989292 by norm_num]
      have value : (10:ZMod 49805934796549)^2621364989292=((46629607324335:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/71=701492039388 by norm_num]
      have value : (10:ZMod 49805934796549)^701492039388=((10832748280383:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/1051=47389091148 by norm_num]
      have value : (10:ZMod 49805934796549)^47389091148=((37325704970891:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49805934796549-1)/1721=28940113188 by norm_num]
      have value : (10:ZMod 49805934796549)^28940113188=((42881256816286:ℕ):ZMod 49805934796549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_101461570493629 : Nat.Prime 101461570493629 := by
  refine lucas_primality 101461570493629 (6 : ZMod 101461570493629) ?_ (fun q hq hd => ?_)
  · rw [show 101461570493629-1=101461570493628 by norm_num]
    reduce_mod_char
  · have e : 101461570493629-1 = [2^2, 3^1, 839^1, 4283^1, 2352937^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101461570493629-1)/2=50730785246814 by norm_num]
      have value : (6:ZMod 101461570493629)^50730785246814=((101461570493628:ℕ):ZMod 101461570493629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101461570493629-1)/3=33820523497876 by norm_num]
      have value : (6:ZMod 101461570493629)^33820523497876=((2311908584964:ℕ):ZMod 101461570493629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101461570493629-1)/839=120931550052 by norm_num]
      have value : (6:ZMod 101461570493629)^120931550052=((19524084362662:ℕ):ZMod 101461570493629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101461570493629-1)/4283=23689369716 by norm_num]
      have value : (6:ZMod 101461570493629)^23689369716=((14766871231484:ℕ):ZMod 101461570493629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2352937).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101461570493629-1)/2352937=43121244 by norm_num]
      have value : (6:ZMod 101461570493629)^43121244=((70915561776146:ℕ):ZMod 101461570493629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_110103502551811 : Nat.Prime 110103502551811 := by
  refine lucas_primality 110103502551811 (2 : ZMod 110103502551811) ?_ (fun q hq hd => ?_)
  · rw [show 110103502551811-1=110103502551810 by norm_num]
    reduce_mod_char
  · have e : 110103502551811-1 = [2^1, 3^1, 5^1, 1879^1, 1953228713^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110103502551811-1)/2=55051751275905 by norm_num]
      have value : (2:ZMod 110103502551811)^55051751275905=((110103502551810:ℕ):ZMod 110103502551811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110103502551811-1)/3=36701167517270 by norm_num]
      have value : (2:ZMod 110103502551811)^36701167517270=((78160661772727:ℕ):ZMod 110103502551811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110103502551811-1)/5=22020700510362 by norm_num]
      have value : (2:ZMod 110103502551811)^22020700510362=((77610225536325:ℕ):ZMod 110103502551811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110103502551811-1)/1879=58596861390 by norm_num]
      have value : (2:ZMod 110103502551811)^58596861390=((14028546657706:ℕ):ZMod 110103502551811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1953228713).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110103502551811-1)/1953228713=56370 by norm_num]
      have value : (2:ZMod 110103502551811)^56370=((46226645362878:ℕ):ZMod 110103502551811) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_130791644481299 : Nat.Prime 130791644481299 := by
  refine lucas_primality 130791644481299 (2 : ZMod 130791644481299) ?_ (fun q hq hd => ?_)
  · rw [show 130791644481299-1=130791644481298 by norm_num]
    reduce_mod_char
  · have e : 130791644481299-1 = [2^1, 2953^1, 82793^1, 267481^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (130791644481299-1)/2=65395822240649 by norm_num]
      have value : (2:ZMod 130791644481299)^65395822240649=((130791644481298:ℕ):ZMod 130791644481299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (130791644481299-1)/2953=44291108866 by norm_num]
      have value : (2:ZMod 130791644481299)^44291108866=((2522772956922:ℕ):ZMod 130791644481299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (130791644481299-1)/82793=1579742786 by norm_num]
      have value : (2:ZMod 130791644481299)^1579742786=((38968843345152:ℕ):ZMod 130791644481299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (130791644481299-1)/267481=488975458 by norm_num]
      have value : (2:ZMod 130791644481299)^488975458=((126820479157072:ℕ):ZMod 130791644481299) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_131772523484533 : Nat.Prime 131772523484533 := by
  refine lucas_primality 131772523484533 (2 : ZMod 131772523484533) ?_ (fun q hq hd => ?_)
  · rw [show 131772523484533-1=131772523484532 by norm_num]
    reduce_mod_char
  · have e : 131772523484533-1 = [2^2, 3^1, 7^1, 37^1, 1303^1, 1879^1, 17317^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/2=65886261742266 by norm_num]
      have value : (2:ZMod 131772523484533)^65886261742266=((131772523484532:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/3=43924174494844 by norm_num]
      have value : (2:ZMod 131772523484533)^43924174494844=((128908104054143:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/7=18824646212076 by norm_num]
      have value : (2:ZMod 131772523484533)^18824646212076=((28207383039188:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/37=3561419553636 by norm_num]
      have value : (2:ZMod 131772523484533)^3561419553636=((114217694135348:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/1303=101130102444 by norm_num]
      have value : (2:ZMod 131772523484533)^101130102444=((37329112078648:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/1879=70129070508 by norm_num]
      have value : (2:ZMod 131772523484533)^70129070508=((17195618666113:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131772523484533-1)/17317=7609431396 by norm_num]
      have value : (2:ZMod 131772523484533)^7609431396=((38002576323313:ℕ):ZMod 131772523484533) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_202923140987257 : Nat.Prime 202923140987257 := by
  refine lucas_primality 202923140987257 (13 : ZMod 202923140987257) ?_ (fun q hq hd => ?_)
  · rw [show 202923140987257-1=202923140987256 by norm_num]
    reduce_mod_char
  · have e : 202923140987257-1 = [2^3, 3^1, 839^1, 4283^1, 2352937^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (202923140987257-1)/2=101461570493628 by norm_num]
      have value : (13:ZMod 202923140987257)^101461570493628=((202923140987256:ℕ):ZMod 202923140987257) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (202923140987257-1)/3=67641046995752 by norm_num]
      have value : (13:ZMod 202923140987257)^67641046995752=((3407635334719:ℕ):ZMod 202923140987257) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (202923140987257-1)/839=241863100104 by norm_num]
      have value : (13:ZMod 202923140987257)^241863100104=((61413193412303:ℕ):ZMod 202923140987257) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (202923140987257-1)/4283=47378739432 by norm_num]
      have value : (13:ZMod 202923140987257)^47378739432=((45156268635392:ℕ):ZMod 202923140987257) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2352937).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (202923140987257-1)/2352937=86242488 by norm_num]
      have value : (13:ZMod 202923140987257)^86242488=((100737299986721:ℕ):ZMod 202923140987257) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_212140049088221 : Nat.Prime 212140049088221 := by
  refine lucas_primality 212140049088221 (2 : ZMod 212140049088221) ?_ (fun q hq hd => ?_)
  · rw [show 212140049088221-1=212140049088220 by norm_num]
    reduce_mod_char
  · have e : 212140049088221-1 = [2^2, 5^1, 11^1, 23^1, 92761^1, 451967^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/2=106070024544110 by norm_num]
      have value : (2:ZMod 212140049088221)^106070024544110=((212140049088220:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/5=42428009817644 by norm_num]
      have value : (2:ZMod 212140049088221)^42428009817644=((158952173181258:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/11=19285459008020 by norm_num]
      have value : (2:ZMod 212140049088221)^19285459008020=((43421137632122:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/23=9223480395140 by norm_num]
      have value : (2:ZMod 212140049088221)^9223480395140=((187105277232642:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/92761=2286953020 by norm_num]
      have value : (2:ZMod 212140049088221)^2286953020=((157820042270048:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (212140049088221-1)/451967=469370660 by norm_num]
      have value : (2:ZMod 212140049088221)^469370660=((19406149934543:ℕ):ZMod 212140049088221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_248693871246439 : Nat.Prime 248693871246439 := by
  refine lucas_primality 248693871246439 (11 : ZMod 248693871246439) ?_ (fun q hq hd => ?_)
  · rw [show 248693871246439-1=248693871246438 by norm_num]
    reduce_mod_char
  · have e : 248693871246439-1 = [2^1, 3^1, 61^1, 199^1, 397^1, 1787^1, 4813^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/2=124346935623219 by norm_num]
      have value : (11:ZMod 248693871246439)^124346935623219=((248693871246438:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/3=82897957082146 by norm_num]
      have value : (11:ZMod 248693871246439)^82897957082146=((53697055605192:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/61=4076948708958 by norm_num]
      have value : (11:ZMod 248693871246439)^4076948708958=((179490554521345:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/199=1249717945962 by norm_num]
      have value : (11:ZMod 248693871246439)^1249717945962=((131582732566533:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/397=626432925054 by norm_num]
      have value : (11:ZMod 248693871246439)^626432925054=((235553987258047:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/1787=139168366674 by norm_num]
      have value : (11:ZMod 248693871246439)^139168366674=((84502186835215:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (248693871246439-1)/4813=51671280126 by norm_num]
      have value : (11:ZMod 248693871246439)^51671280126=((129543858419277:ℕ):ZMod 248693871246439) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_262680045721123 : Nat.Prime 262680045721123 := by
  refine lucas_primality 262680045721123 (2 : ZMod 262680045721123) ?_ (fun q hq hd => ?_)
  · rw [show 262680045721123-1=262680045721122 by norm_num]
    reduce_mod_char
  · have e : 262680045721123-1 = [2^1, 3^1, 41^1, 2063^1, 517598189^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (262680045721123-1)/2=131340022860561 by norm_num]
      have value : (2:ZMod 262680045721123)^131340022860561=((262680045721122:ℕ):ZMod 262680045721123) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (262680045721123-1)/3=87560015240374 by norm_num]
      have value : (2:ZMod 262680045721123)^87560015240374=((189912398143251:ℕ):ZMod 262680045721123) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (262680045721123-1)/41=6406830383442 by norm_num]
      have value : (2:ZMod 262680045721123)^6406830383442=((166800532501110:ℕ):ZMod 262680045721123) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (262680045721123-1)/2063=127329154494 by norm_num]
      have value : (2:ZMod 262680045721123)^127329154494=((56028647912555:ℕ):ZMod 262680045721123) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_517598189).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (262680045721123-1)/517598189=507498 by norm_num]
      have value : (2:ZMod 262680045721123)^507498=((219411705827559:ℕ):ZMod 262680045721123) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_278111906819689 : Nat.Prime 278111906819689 := by
  refine lucas_primality 278111906819689 (11 : ZMod 278111906819689) ?_ (fun q hq hd => ?_)
  · rw [show 278111906819689-1=278111906819688 by norm_num]
    reduce_mod_char
  · have e : 278111906819689-1 = [2^3, 3^1, 53^1, 61^1, 1033^1, 3469783^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/2=139055953409844 by norm_num]
      have value : (11:ZMod 278111906819689)^139055953409844=((278111906819688:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/3=92703968939896 by norm_num]
      have value : (11:ZMod 278111906819689)^92703968939896=((30290785381313:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/53=5247394468296 by norm_num]
      have value : (11:ZMod 278111906819689)^5247394468296=((99348324531210:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/61=4559211587208 by norm_num]
      have value : (11:ZMod 278111906819689)^4559211587208=((198574875857011:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/1033=269227402536 by norm_num]
      have value : (11:ZMod 278111906819689)^269227402536=((26598836003045:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3469783).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (278111906819689-1)/3469783=80152536 by norm_num]
      have value : (11:ZMod 278111906819689)^80152536=((207810479892644:ℕ):ZMod 278111906819689) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_416990846864693 : Nat.Prime 416990846864693 := by
  refine lucas_primality 416990846864693 (2 : ZMod 416990846864693) ?_ (fun q hq hd => ?_)
  · rw [show 416990846864693-1=416990846864692 by norm_num]
    reduce_mod_char
  · have e : 416990846864693-1 = [2^2, 23^1, 61^1, 5839^1, 12725369^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (416990846864693-1)/2=208495423432346 by norm_num]
      have value : (2:ZMod 416990846864693)^208495423432346=((416990846864692:ℕ):ZMod 416990846864693) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (416990846864693-1)/23=18130036820204 by norm_num]
      have value : (2:ZMod 416990846864693)^18130036820204=((267358941410209:ℕ):ZMod 416990846864693) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (416990846864693-1)/61=6835915522372 by norm_num]
      have value : (2:ZMod 416990846864693)^6835915522372=((223758024827672:ℕ):ZMod 416990846864693) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (416990846864693-1)/5839=71414770828 by norm_num]
      have value : (2:ZMod 416990846864693)^71414770828=((395512553598041:ℕ):ZMod 416990846864693) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_12725369).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (416990846864693-1)/12725369=32768468 by norm_num]
      have value : (2:ZMod 416990846864693)^32768468=((192766812185633:ℕ):ZMod 416990846864693) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_486764200222453 : Nat.Prime 486764200222453 := by
  refine lucas_primality 486764200222453 (2 : ZMod 486764200222453) ?_ (fun q hq hd => ?_)
  · rw [show 486764200222453-1=486764200222452 by norm_num]
    reduce_mod_char
  · have e : 486764200222453-1 = [2^2, 3^2, 47^1, 1993^1, 144348067^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (486764200222453-1)/2=243382100111226 by norm_num]
      have value : (2:ZMod 486764200222453)^243382100111226=((486764200222452:ℕ):ZMod 486764200222453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (486764200222453-1)/3=162254733407484 by norm_num]
      have value : (2:ZMod 486764200222453)^162254733407484=((227627061396350:ℕ):ZMod 486764200222453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (486764200222453-1)/47=10356685111116 by norm_num]
      have value : (2:ZMod 486764200222453)^10356685111116=((189564896955958:ℕ):ZMod 486764200222453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (486764200222453-1)/1993=244236929364 by norm_num]
      have value : (2:ZMod 486764200222453)^244236929364=((392741026791014:ℕ):ZMod 486764200222453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_144348067).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (486764200222453-1)/144348067=3372156 by norm_num]
      have value : (2:ZMod 486764200222453)^3372156=((33544390408447:ℕ):ZMod 486764200222453) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_541566400231159 : Nat.Prime 541566400231159 := by
  refine lucas_primality 541566400231159 (7 : ZMod 541566400231159) ?_ (fun q hq hd => ?_)
  · rw [show 541566400231159-1=541566400231158 by norm_num]
    reduce_mod_char
  · have e : 541566400231159-1 = [2^1, 3^1, 79^1, 229^1, 1697^1, 2940059^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/2=270783200115579 by norm_num]
      have value : (7:ZMod 541566400231159)^270783200115579=((541566400231158:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/3=180522133410386 by norm_num]
      have value : (7:ZMod 541566400231159)^180522133410386=((414187073850979:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/79=6855270889002 by norm_num]
      have value : (7:ZMod 541566400231159)^6855270889002=((310796544682772:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/229=2364918778302 by norm_num]
      have value : (7:ZMod 541566400231159)^2364918778302=((536222682091420:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/1697=319131644214 by norm_num]
      have value : (7:ZMod 541566400231159)^319131644214=((161544072917006:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2940059).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (541566400231159-1)/2940059=184202562 by norm_num]
      have value : (7:ZMod 541566400231159)^184202562=((502628171035095:ℕ):ZMod 541566400231159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_636632347558157 : Nat.Prime 636632347558157 := by
  refine lucas_primality 636632347558157 (2 : ZMod 636632347558157) ?_ (fun q hq hd => ?_)
  · rw [show 636632347558157-1=636632347558156 by norm_num]
    reduce_mod_char
  · have e : 636632347558157-1 = [2^2, 17^1, 107^1, 863^1, 101387687^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (636632347558157-1)/2=318316173779078 by norm_num]
      have value : (2:ZMod 636632347558157)^318316173779078=((636632347558156:ℕ):ZMod 636632347558157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (636632347558157-1)/17=37448961621068 by norm_num]
      have value : (2:ZMod 636632347558157)^37448961621068=((2177097473903:ℕ):ZMod 636632347558157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (636632347558157-1)/107=5949835023908 by norm_num]
      have value : (2:ZMod 636632347558157)^5949835023908=((256636690222752:ℕ):ZMod 636632347558157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (636632347558157-1)/863=737696810612 by norm_num]
      have value : (2:ZMod 636632347558157)^737696810612=((401754086842011:ℕ):ZMod 636632347558157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_101387687).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (636632347558157-1)/101387687=6279188 by norm_num]
      have value : (2:ZMod 636632347558157)^6279188=((480915381917209:ℕ):ZMod 636632347558157) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_768980089280629 : Nat.Prime 768980089280629 := by
  refine lucas_primality 768980089280629 (2 : ZMod 768980089280629) ?_ (fun q hq hd => ?_)
  · rw [show 768980089280629-1=768980089280628 by norm_num]
    reduce_mod_char
  · have e : 768980089280629-1 = [2^2, 3^2, 1907^1, 17477^1, 640907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (768980089280629-1)/2=384490044640314 by norm_num]
      have value : (2:ZMod 768980089280629)^384490044640314=((768980089280628:ℕ):ZMod 768980089280629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (768980089280629-1)/3=256326696426876 by norm_num]
      have value : (2:ZMod 768980089280629)^256326696426876=((461345887547080:ℕ):ZMod 768980089280629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (768980089280629-1)/1907=403240739004 by norm_num]
      have value : (2:ZMod 768980089280629)^403240739004=((655817543878944:ℕ):ZMod 768980089280629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (768980089280629-1)/17477=43999547364 by norm_num]
      have value : (2:ZMod 768980089280629)^43999547364=((360229601651979:ℕ):ZMod 768980089280629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (768980089280629-1)/640907=1199831004 by norm_num]
      have value : (2:ZMod 768980089280629)^1199831004=((417985375801620:ℕ):ZMod 768980089280629) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_987924988197061 : Nat.Prime 987924988197061 := by
  refine lucas_primality 987924988197061 (2 : ZMod 987924988197061) ?_ (fun q hq hd => ?_)
  · rw [show 987924988197061-1=987924988197060 by norm_num]
    reduce_mod_char
  · have e : 987924988197061-1 = [2^2, 3^1, 5^1, 1439^1, 11442263009^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (987924988197061-1)/2=493962494098530 by norm_num]
      have value : (2:ZMod 987924988197061)^493962494098530=((987924988197060:ℕ):ZMod 987924988197061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (987924988197061-1)/3=329308329399020 by norm_num]
      have value : (2:ZMod 987924988197061)^329308329399020=((859338116266322:ℕ):ZMod 987924988197061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (987924988197061-1)/5=197584997639412 by norm_num]
      have value : (2:ZMod 987924988197061)^197584997639412=((220354677619412:ℕ):ZMod 987924988197061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (987924988197061-1)/1439=686535780540 by norm_num]
      have value : (2:ZMod 987924988197061)^686535780540=((488085657507166:ℕ):ZMod 987924988197061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11442263009).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (987924988197061-1)/11442263009=86340 by norm_num]
      have value : (2:ZMod 987924988197061)^86340=((289771999085042:ℕ):ZMod 987924988197061) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1046333155850393 : Nat.Prime 1046333155850393 := by
  refine lucas_primality 1046333155850393 (3 : ZMod 1046333155850393) ?_ (fun q hq hd => ?_)
  · rw [show 1046333155850393-1=1046333155850392 by norm_num]
    reduce_mod_char
  · have e : 1046333155850393-1 = [2^3, 130791644481299^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1046333155850393-1)/2=523166577925196 by norm_num]
      have value : (3:ZMod 1046333155850393)^523166577925196=((1046333155850392:ℕ):ZMod 1046333155850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_130791644481299).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1046333155850393-1)/130791644481299=8 by norm_num]
      have value : (3:ZMod 1046333155850393)^8=((6561:ℕ):ZMod 1046333155850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2147070501214493 : Nat.Prime 2147070501214493 := by
  refine lucas_primality 2147070501214493 (2 : ZMod 2147070501214493) ?_ (fun q hq hd => ?_)
  · rw [show 2147070501214493-1=2147070501214492 by norm_num]
    reduce_mod_char
  · have e : 2147070501214493-1 = [2^2, 7^2, 6011^1, 1822399157^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2147070501214493-1)/2=1073535250607246 by norm_num]
      have value : (2:ZMod 2147070501214493)^1073535250607246=((2147070501214492:ℕ):ZMod 2147070501214493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2147070501214493-1)/7=306724357316356 by norm_num]
      have value : (2:ZMod 2147070501214493)^306724357316356=((273927048160335:ℕ):ZMod 2147070501214493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2147070501214493-1)/6011=357190234772 by norm_num]
      have value : (2:ZMod 2147070501214493)^357190234772=((1706983027236149:ℕ):ZMod 2147070501214493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1822399157).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2147070501214493-1)/1822399157=1178156 by norm_num]
      have value : (2:ZMod 2147070501214493)^1178156=((1389974591888657:ℕ):ZMod 2147070501214493) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3152160548653477 : Nat.Prime 3152160548653477 := by
  refine lucas_primality 3152160548653477 (2 : ZMod 3152160548653477) ?_ (fun q hq hd => ?_)
  · rw [show 3152160548653477-1=3152160548653476 by norm_num]
    reduce_mod_char
  · have e : 3152160548653477-1 = [2^2, 3^1, 262680045721123^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3152160548653477-1)/2=1576080274326738 by norm_num]
      have value : (2:ZMod 3152160548653477)^1576080274326738=((3152160548653476:ℕ):ZMod 3152160548653477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3152160548653477-1)/3=1050720182884492 by norm_num]
      have value : (2:ZMod 3152160548653477)^1050720182884492=((3036890502659499:ℕ):ZMod 3152160548653477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_262680045721123).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3152160548653477-1)/262680045721123=12 by norm_num]
      have value : (2:ZMod 3152160548653477)^12=((4096:ℕ):ZMod 3152160548653477) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4345168537466551 : Nat.Prime 4345168537466551 := by
  refine lucas_primality 4345168537466551 (7 : ZMod 4345168537466551) ?_ (fun q hq hd => ?_)
  · rw [show 4345168537466551-1=4345168537466550 by norm_num]
    reduce_mod_char
  · have e : 4345168537466551-1 = [2^1, 3^2, 5^2, 31^1, 1031^1, 302116019^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/2=2172584268733275 by norm_num]
      have value : (7:ZMod 4345168537466551)^2172584268733275=((4345168537466550:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/3=1448389512488850 by norm_num]
      have value : (7:ZMod 4345168537466551)^1448389512488850=((3696658142968665:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/5=869033707493310 by norm_num]
      have value : (7:ZMod 4345168537466551)^869033707493310=((2885321215598255:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/31=140166727015050 by norm_num]
      have value : (7:ZMod 4345168537466551)^140166727015050=((1277913243275563:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/1031=4214518465050 by norm_num]
      have value : (7:ZMod 4345168537466551)^4214518465050=((3393716119383717:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_302116019).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4345168537466551-1)/302116019=14382450 by norm_num]
      have value : (7:ZMod 4345168537466551)^14382450=((396235611475969:ℕ):ZMod 4345168537466551) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4434412421083387 : Nat.Prime 4434412421083387 := by
  refine lucas_primality 4434412421083387 (7 : ZMod 4434412421083387) ?_ (fun q hq hd => ?_)
  · rw [show 4434412421083387-1=4434412421083386 by norm_num]
    reduce_mod_char
  · have e : 4434412421083387-1 = [2^1, 3^1, 7^1, 547^1, 3001^1, 6737^1, 9547^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/2=2217206210541693 by norm_num]
      have value : (7:ZMod 4434412421083387)^2217206210541693=((4434412421083386:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/3=1478137473694462 by norm_num]
      have value : (7:ZMod 4434412421083387)^1478137473694462=((2653973742398628:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/7=633487488726198 by norm_num]
      have value : (7:ZMod 4434412421083387)^633487488726198=((201087249582020:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/547=8106786875838 by norm_num]
      have value : (7:ZMod 4434412421083387)^8106786875838=((3016582103136091:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/3001=1477644925386 by norm_num]
      have value : (7:ZMod 4434412421083387)^1477644925386=((1692788205535868:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/6737=658217666778 by norm_num]
      have value : (7:ZMod 4434412421083387)^658217666778=((2821507161383658:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4434412421083387-1)/9547=464482289838 by norm_num]
      have value : (7:ZMod 4434412421083387)^464482289838=((4140329378281887:ℕ):ZMod 4434412421083387) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4784277068065549 : Nat.Prime 4784277068065549 := by
  refine lucas_primality 4784277068065549 (2 : ZMod 4784277068065549) ?_ (fun q hq hd => ?_)
  · rw [show 4784277068065549-1=4784277068065548 by norm_num]
    reduce_mod_char
  · have e : 4784277068065549-1 = [2^2, 3^2, 1723^1, 229769^1, 335689^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4784277068065549-1)/2=2392138534032774 by norm_num]
      have value : (2:ZMod 4784277068065549)^2392138534032774=((4784277068065548:ℕ):ZMod 4784277068065549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4784277068065549-1)/3=1594759022688516 by norm_num]
      have value : (2:ZMod 4784277068065549)^1594759022688516=((1770019439486381:ℕ):ZMod 4784277068065549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4784277068065549-1)/1723=2776713330276 by norm_num]
      have value : (2:ZMod 4784277068065549)^2776713330276=((2373343873118969:ℕ):ZMod 4784277068065549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4784277068065549-1)/229769=20822117292 by norm_num]
      have value : (2:ZMod 4784277068065549)^20822117292=((1898761069115474:ℕ):ZMod 4784277068065549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4784277068065549-1)/335689=14252111532 by norm_num]
      have value : (2:ZMod 4784277068065549)^14252111532=((975965241591429:ℕ):ZMod 4784277068065549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9568554136131097 : Nat.Prime 9568554136131097 := by
  refine lucas_primality 9568554136131097 (5 : ZMod 9568554136131097) ?_ (fun q hq hd => ?_)
  · rw [show 9568554136131097-1=9568554136131096 by norm_num]
    reduce_mod_char
  · have e : 9568554136131097-1 = [2^3, 3^2, 1723^1, 229769^1, 335689^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9568554136131097-1)/2=4784277068065548 by norm_num]
      have value : (5:ZMod 9568554136131097)^4784277068065548=((9568554136131096:ℕ):ZMod 9568554136131097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9568554136131097-1)/3=3189518045377032 by norm_num]
      have value : (5:ZMod 9568554136131097)^3189518045377032=((478294188981838:ℕ):ZMod 9568554136131097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9568554136131097-1)/1723=5553426660552 by norm_num]
      have value : (5:ZMod 9568554136131097)^5553426660552=((1209336693360230:ℕ):ZMod 9568554136131097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9568554136131097-1)/229769=41644234584 by norm_num]
      have value : (5:ZMod 9568554136131097)^41644234584=((4455496883136569:ℕ):ZMod 9568554136131097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9568554136131097-1)/335689=28504223064 by norm_num]
      have value : (5:ZMod 9568554136131097)^28504223064=((5695872896873157:ℕ):ZMod 9568554136131097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11048962734365707 : Nat.Prime 11048962734365707 := by
  refine lucas_primality 11048962734365707 (2 : ZMod 11048962734365707) ?_ (fun q hq hd => ?_)
  · rw [show 11048962734365707-1=11048962734365706 by norm_num]
    reduce_mod_char
  · have e : 11048962734365707-1 = [2^1, 3^2, 61^1, 908749^1, 11073253^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11048962734365707-1)/2=5524481367182853 by norm_num]
      have value : (2:ZMod 11048962734365707)^5524481367182853=((11048962734365706:ℕ):ZMod 11048962734365707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11048962734365707-1)/3=3682987578121902 by norm_num]
      have value : (2:ZMod 11048962734365707)^3682987578121902=((7249521950122506:ℕ):ZMod 11048962734365707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11048962734365707-1)/61=181130536628946 by norm_num]
      have value : (2:ZMod 11048962734365707)^181130536628946=((3912471661749290:ℕ):ZMod 11048962734365707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11048962734365707-1)/908749=12158431794 by norm_num]
      have value : (2:ZMod 11048962734365707)^12158431794=((2898105670203800:ℕ):ZMod 11048962734365707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11073253).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11048962734365707-1)/11073253=997806402 by norm_num]
      have value : (2:ZMod 11048962734365707)^997806402=((7181769741593400:ℕ):ZMod 11048962734365707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11061323243799403 : Nat.Prime 11061323243799403 := by
  refine lucas_primality 11061323243799403 (2 : ZMod 11061323243799403) ?_ (fun q hq hd => ?_)
  · rw [show 11061323243799403-1=11061323243799402 by norm_num]
    reduce_mod_char
  · have e : 11061323243799403-1 = [2^1, 3^1, 7^1, 1877^1, 243701^1, 575753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/2=5530661621899701 by norm_num]
      have value : (2:ZMod 11061323243799403)^5530661621899701=((11061323243799402:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/3=3687107747933134 by norm_num]
      have value : (2:ZMod 11061323243799403)^3687107747933134=((6655699431544760:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/7=1580189034828486 by norm_num]
      have value : (2:ZMod 11061323243799403)^1580189034828486=((835984174014379:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/1877=5893086437826 by norm_num]
      have value : (2:ZMod 11061323243799403)^5893086437826=((9265698360137707:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/243701=45388912002 by norm_num]
      have value : (2:ZMod 11061323243799403)^45388912002=((9192998490453904:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11061323243799403-1)/575753=19211924634 by norm_num]
      have value : (2:ZMod 11061323243799403)^19211924634=((3648935490398887:ℕ):ZMod 11061323243799403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11121299299859531 : Nat.Prime 11121299299859531 := by
  refine lucas_primality 11121299299859531 (2 : ZMod 11121299299859531) ?_ (fun q hq hd => ?_)
  · rw [show 11121299299859531-1=11121299299859530 by norm_num]
    reduce_mod_char
  · have e : 11121299299859531-1 = [2^1, 5^1, 19^1, 3089^1, 4079^1, 4645477^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/2=5560649649929765 by norm_num]
      have value : (2:ZMod 11121299299859531)^5560649649929765=((11121299299859530:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/5=2224259859971906 by norm_num]
      have value : (2:ZMod 11121299299859531)^2224259859971906=((278533461816836:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/19=585331542097870 by norm_num]
      have value : (2:ZMod 11121299299859531)^585331542097870=((1003614474819511:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/3089=3600291129770 by norm_num]
      have value : (2:ZMod 11121299299859531)^3600291129770=((1657135515765139:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/4079=2726476906070 by norm_num]
      have value : (2:ZMod 11121299299859531)^2726476906070=((1245037684000172:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4645477).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11121299299859531-1)/4645477=2394005890 by norm_num]
      have value : (2:ZMod 11121299299859531)^2394005890=((2642202362654826:ℕ):ZMod 11121299299859531) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_21267183145829197 : Nat.Prime 21267183145829197 := by
  refine lucas_primality 21267183145829197 (2 : ZMod 21267183145829197) ?_ (fun q hq hd => ?_)
  · rw [show 21267183145829197-1=21267183145829196 by norm_num]
    reduce_mod_char
  · have e : 21267183145829197-1 = [2^2, 3^1, 431^1, 8209^1, 500911727^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21267183145829197-1)/2=10633591572914598 by norm_num]
      have value : (2:ZMod 21267183145829197)^10633591572914598=((21267183145829196:ℕ):ZMod 21267183145829197) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21267183145829197-1)/3=7089061048609732 by norm_num]
      have value : (2:ZMod 21267183145829197)^7089061048609732=((2677801424422440:ℕ):ZMod 21267183145829197) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21267183145829197-1)/431=49343812403316 by norm_num]
      have value : (2:ZMod 21267183145829197)^49343812403316=((10665863300603029:ℕ):ZMod 21267183145829197) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21267183145829197-1)/8209=2590715452044 by norm_num]
      have value : (2:ZMod 21267183145829197)^2590715452044=((17619307650611364:ℕ):ZMod 21267183145829197) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_500911727).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21267183145829197-1)/500911727=42456948 by norm_num]
      have value : (2:ZMod 21267183145829197)^42456948=((11582852951727968:ℕ):ZMod 21267183145829197) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_22242598599719063 : Nat.Prime 22242598599719063 := by
  refine lucas_primality 22242598599719063 (5 : ZMod 22242598599719063) ?_ (fun q hq hd => ?_)
  · rw [show 22242598599719063-1=22242598599719062 by norm_num]
    reduce_mod_char
  · have e : 22242598599719063-1 = [2^1, 11121299299859531^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22242598599719063-1)/2=11121299299859531 by norm_num]
      have value : (5:ZMod 22242598599719063)^11121299299859531=((22242598599719062:ℕ):ZMod 22242598599719063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11121299299859531).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22242598599719063-1)/11121299299859531=2 by norm_num]
      have value : (5:ZMod 22242598599719063)^2=((25:ℕ):ZMod 22242598599719063) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_42224123781440833 : Nat.Prime 42224123781440833 := by
  refine lucas_primality 42224123781440833 (5 : ZMod 42224123781440833) ?_ (fun q hq hd => ?_)
  · rw [show 42224123781440833-1=42224123781440832 by norm_num]
    reduce_mod_char
  · have e : 42224123781440833-1 = [2^6, 3^1, 7^1, 11^1, 37^1, 1997^1, 38653507^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/2=21112061890720416 by norm_num]
      have value : (5:ZMod 42224123781440833)^21112061890720416=((42224123781440832:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/3=14074707927146944 by norm_num]
      have value : (5:ZMod 42224123781440833)^14074707927146944=((2538719671456756:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/7=6032017683062976 by norm_num]
      have value : (5:ZMod 42224123781440833)^6032017683062976=((13435464815255779:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/11=3838556707403712 by norm_num]
      have value : (5:ZMod 42224123781440833)^3838556707403712=((17073585595455992:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/37=1141192534633536 by norm_num]
      have value : (5:ZMod 42224123781440833)^1141192534633536=((13875792225558116:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/1997=21143777557056 by norm_num]
      have value : (5:ZMod 42224123781440833)^21143777557056=((674813029831783:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_38653507).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (42224123781440833-1)/38653507=1092374976 by norm_num]
      have value : (5:ZMod 42224123781440833)^1092374976=((30819814756604767:ℕ):ZMod 42224123781440833) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_57411324816786581 : Nat.Prime 57411324816786581 := by
  refine lucas_primality 57411324816786581 (2 : ZMod 57411324816786581) ?_ (fun q hq hd => ?_)
  · rw [show 57411324816786581-1=57411324816786580 by norm_num]
    reduce_mod_char
  · have e : 57411324816786581-1 = [2^2, 5^1, 419^1, 937^1, 7311625843^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57411324816786581-1)/2=28705662408393290 by norm_num]
      have value : (2:ZMod 57411324816786581)^28705662408393290=((57411324816786580:ℕ):ZMod 57411324816786581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57411324816786581-1)/5=11482264963357316 by norm_num]
      have value : (2:ZMod 57411324816786581)^11482264963357316=((37530566492613829:ℕ):ZMod 57411324816786581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57411324816786581-1)/419=137019868297820 by norm_num]
      have value : (2:ZMod 57411324816786581)^137019868297820=((29063786805238788:ℕ):ZMod 57411324816786581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57411324816786581-1)/937=61271424564340 by norm_num]
      have value : (2:ZMod 57411324816786581)^61271424564340=((44384188861306168:ℕ):ZMod 57411324816786581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_7311625843).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (57411324816786581-1)/7311625843=7852060 by norm_num]
      have value : (2:ZMod 57411324816786581)^7852060=((20713008420270825:ℕ):ZMod 57411324816786581) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_72317467784668609 : Nat.Prime 72317467784668609 := by
  refine lucas_primality 72317467784668609 (7 : ZMod 72317467784668609) ?_ (fun q hq hd => ?_)
  · rw [show 72317467784668609-1=72317467784668608 by norm_num]
    reduce_mod_char
  · have e : 72317467784668609-1 = [2^6, 3^6, 953^1, 1626457831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72317467784668609-1)/2=36158733892334304 by norm_num]
      have value : (7:ZMod 72317467784668609)^36158733892334304=((72317467784668608:ℕ):ZMod 72317467784668609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72317467784668609-1)/3=24105822594889536 by norm_num]
      have value : (7:ZMod 72317467784668609)^24105822594889536=((22703746802403962:ℕ):ZMod 72317467784668609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72317467784668609-1)/953=75884016563136 by norm_num]
      have value : (7:ZMod 72317467784668609)^75884016563136=((56696183670799994:ℕ):ZMod 72317467784668609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1626457831).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72317467784668609-1)/1626457831=44463168 by norm_num]
      have value : (7:ZMod 72317467784668609)^44463168=((6460980041791334:ℕ):ZMod 72317467784668609) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_128448095657340553 : Nat.Prime 128448095657340553 := by
  refine lucas_primality 128448095657340553 (7 : ZMod 128448095657340553) ?_ (fun q hq hd => ?_)
  · rw [show 128448095657340553-1=128448095657340552 by norm_num]
    reduce_mod_char
  · have e : 128448095657340553-1 = [2^3, 3^1, 37^1, 3643^1, 48023^1, 826811^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/2=64224047828670276 by norm_num]
      have value : (7:ZMod 128448095657340553)^64224047828670276=((128448095657340552:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/3=42816031885780184 by norm_num]
      have value : (7:ZMod 128448095657340553)^42816031885780184=((107182347158173828:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/37=3471570152901096 by norm_num]
      have value : (7:ZMod 128448095657340553)^3471570152901096=((65963743129223611:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/3643=35258878851864 by norm_num]
      have value : (7:ZMod 128448095657340553)^35258878851864=((24770509658275145:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/48023=2674720356024 by norm_num]
      have value : (7:ZMod 128448095657340553)^2674720356024=((13307191407819593:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (128448095657340553-1)/826811=155353636632 by norm_num]
      have value : (7:ZMod 128448095657340553)^155353636632=((90446967592169045:ℕ):ZMod 128448095657340553) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_297921103326430807 : Nat.Prime 297921103326430807 := by
  refine lucas_primality 297921103326430807 (5 : ZMod 297921103326430807) ?_ (fun q hq hd => ?_)
  · rw [show 297921103326430807-1=297921103326430806 by norm_num]
    reduce_mod_char
  · have e : 297921103326430807-1 = [2^1, 3^1, 61^1, 1949^1, 77017^1, 5422777^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/2=148960551663215403 by norm_num]
      have value : (5:ZMod 297921103326430807)^148960551663215403=((297921103326430806:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/3=99307034442143602 by norm_num]
      have value : (5:ZMod 297921103326430807)^99307034442143602=((248365275118364339:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/61=4883952513548046 by norm_num]
      have value : (5:ZMod 297921103326430807)^4883952513548046=((244070303128989073:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/1949=152858441932494 by norm_num]
      have value : (5:ZMod 297921103326430807)^152858441932494=((86210669099737896:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/77017=3868251208518 by norm_num]
      have value : (5:ZMod 297921103326430807)^3868251208518=((67345074199557233:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_5422777).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (297921103326430807-1)/5422777=54938844678 by norm_num]
      have value : (5:ZMod 297921103326430807)^54938844678=((105904808830570927:ℕ):ZMod 297921103326430807) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_352344105291537089 : Nat.Prime 352344105291537089 := by
  refine lucas_primality 352344105291537089 (3 : ZMod 352344105291537089) ?_ (fun q hq hd => ?_)
  · rw [show 352344105291537089-1=352344105291537088 by norm_num]
    reduce_mod_char
  · have e : 352344105291537089-1 = [2^6, 683^1, 8060580739649^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (352344105291537089-1)/2=176172052645768544 by norm_num]
      have value : (3:ZMod 352344105291537089)^176172052645768544=((352344105291537088:ℕ):ZMod 352344105291537089) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (352344105291537089-1)/683=515877167337536 by norm_num]
      have value : (3:ZMod 352344105291537089)^515877167337536=((3021155835447579:ℕ):ZMod 352344105291537089) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8060580739649).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (352344105291537089-1)/8060580739649=43712 by norm_num]
      have value : (3:ZMod 352344105291537089)^43712=((23080354644671051:ℕ):ZMod 352344105291537089) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_413131384539543067 : Nat.Prime 413131384539543067 := by
  refine lucas_primality 413131384539543067 (5 : ZMod 413131384539543067) ?_ (fun q hq hd => ?_)
  · rw [show 413131384539543067-1=413131384539543066 by norm_num]
    reduce_mod_char
  · have e : 413131384539543067-1 = [2^1, 3^1, 5569^1, 12364020606319^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (413131384539543067-1)/2=206565692269771533 by norm_num]
      have value : (5:ZMod 413131384539543067)^206565692269771533=((413131384539543066:ℕ):ZMod 413131384539543067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (413131384539543067-1)/3=137710461513181022 by norm_num]
      have value : (5:ZMod 413131384539543067)^137710461513181022=((172302598458171643:ℕ):ZMod 413131384539543067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (413131384539543067-1)/5569=74184123637914 by norm_num]
      have value : (5:ZMod 413131384539543067)^74184123637914=((368684872246281775:ℕ):ZMod 413131384539543067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_12364020606319).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (413131384539543067-1)/12364020606319=33414 by norm_num]
      have value : (5:ZMod 413131384539543067)^33414=((36575588807225634:ℕ):ZMod 413131384539543067) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_451434024459734287 : Nat.Prime 451434024459734287 := by
  refine lucas_primality 451434024459734287 (6 : ZMod 451434024459734287) ?_ (fun q hq hd => ?_)
  · rw [show 451434024459734287-1=451434024459734286 by norm_num]
    reduce_mod_char
  · have e : 451434024459734287-1 = [2^1, 3^1, 1039^1, 1439^1, 50323020061^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (451434024459734287-1)/2=225717012229867143 by norm_num]
      have value : (6:ZMod 451434024459734287)^225717012229867143=((451434024459734286:ℕ):ZMod 451434024459734287) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (451434024459734287-1)/3=150478008153244762 by norm_num]
      have value : (6:ZMod 451434024459734287)^150478008153244762=((40492980574821954:ℕ):ZMod 451434024459734287) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (451434024459734287-1)/1039=434488955206674 by norm_num]
      have value : (6:ZMod 451434024459734287)^434488955206674=((451434024445385380:ℕ):ZMod 451434024459734287) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (451434024459734287-1)/1439=313713707060274 by norm_num]
      have value : (6:ZMod 451434024459734287)^313713707060274=((314682197072601685:ℕ):ZMod 451434024459734287) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_50323020061).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (451434024459734287-1)/50323020061=8970726 by norm_num]
      have value : (6:ZMod 451434024459734287)^8970726=((91956685600088945:ℕ):ZMod 451434024459734287) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2478788307237258403 : Nat.Prime 2478788307237258403 := by
  refine lucas_primality 2478788307237258403 (2 : ZMod 2478788307237258403) ?_ (fun q hq hd => ?_)
  · rw [show 2478788307237258403-1=2478788307237258402 by norm_num]
    reduce_mod_char
  · have e : 2478788307237258403-1 = [2^1, 3^1, 413131384539543067^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2478788307237258403-1)/2=1239394153618629201 by norm_num]
      have value : (2:ZMod 2478788307237258403)^1239394153618629201=((2478788307237258402:ℕ):ZMod 2478788307237258403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2478788307237258403-1)/3=826262769079086134 by norm_num]
      have value : (2:ZMod 2478788307237258403)^826262769079086134=((1305160286877025904:ℕ):ZMod 2478788307237258403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_413131384539543067).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2478788307237258403-1)/413131384539543067=6 by norm_num]
      have value : (2:ZMod 2478788307237258403)^6=((64:ℕ):ZMod 2478788307237258403) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_8807136572937814739 : Nat.Prime 8807136572937814739 := by
  refine lucas_primality 8807136572937814739 (2 : ZMod 8807136572937814739) ?_ (fun q hq hd => ?_)
  · rw [show 8807136572937814739-1=8807136572937814738 by norm_num]
    reduce_mod_char
  · have e : 8807136572937814739-1 = [2^1, 11^1, 127^1, 3152160548653477^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8807136572937814739-1)/2=4403568286468907369 by norm_num]
      have value : (2:ZMod 8807136572937814739)^4403568286468907369=((8807136572937814738:ℕ):ZMod 8807136572937814739) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8807136572937814739-1)/11=800648779357983158 by norm_num]
      have value : (2:ZMod 8807136572937814739)^800648779357983158=((8308352229599143570:ℕ):ZMod 8807136572937814739) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8807136572937814739-1)/127=69347532070376494 by norm_num]
      have value : (2:ZMod 8807136572937814739)^69347532070376494=((1497095370392019068:ℕ):ZMod 8807136572937814739) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3152160548653477).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8807136572937814739-1)/3152160548653477=2794 by norm_num]
      have value : (2:ZMod 8807136572937814739)^2794=((770216997735099601:ℕ):ZMod 8807136572937814739) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13522222156816311559 : Nat.Prime 13522222156816311559 := by
  refine lucas_primality 13522222156816311559 (11 : ZMod 13522222156816311559) ?_ (fun q hq hd => ?_)
  · rw [show 13522222156816311559-1=13522222156816311558 by norm_num]
    reduce_mod_char
  · have e : 13522222156816311559-1 = [2^1, 3^1, 89^1, 191^1, 1619^1, 6011^1, 13623223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/2=6761111078408155779 by norm_num]
      have value : (11:ZMod 13522222156816311559)^6761111078408155779=((13522222156816311558:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/3=4507407385605437186 by norm_num]
      have value : (11:ZMod 13522222156816311559)^4507407385605437186=((6103097615499029827:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/89=151935080413666422 by norm_num]
      have value : (11:ZMod 13522222156816311559)^151935080413666422=((5020173527445755803:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/191=70796974643017338 by norm_num]
      have value : (11:ZMod 13522222156816311559)^70796974643017338=((7791832493264182014:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/1619=8352206397045282 by norm_num]
      have value : (11:ZMod 13522222156816311559)^8352206397045282=((9722177869719094756:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/6011=2249579463785778 by norm_num]
      have value : (11:ZMod 13522222156816311559)^2249579463785778=((7630267581184194788:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_13623223).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13522222156816311559-1)/13623223=992586127146 by norm_num]
      have value : (11:ZMod 13522222156816311559)^992586127146=((9605777430177251745:ℕ):ZMod 13522222156816311559) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_21107625882240663397 : Nat.Prime 21107625882240663397 := by
  refine lucas_primality 21107625882240663397 (5 : ZMod 21107625882240663397) ?_ (fun q hq hd => ?_)
  · rw [show 21107625882240663397-1=21107625882240663396 by norm_num]
    reduce_mod_char
  · have e : 21107625882240663397-1 = [2^2, 3^2, 29^1, 1093^1, 18497742410113^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21107625882240663397-1)/2=10553812941120331698 by norm_num]
      have value : (5:ZMod 21107625882240663397)^10553812941120331698=((21107625882240663396:ℕ):ZMod 21107625882240663397) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21107625882240663397-1)/3=7035875294080221132 by norm_num]
      have value : (5:ZMod 21107625882240663397)^7035875294080221132=((2764161849043691222:ℕ):ZMod 21107625882240663397) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21107625882240663397-1)/29=727849168353126324 by norm_num]
      have value : (5:ZMod 21107625882240663397)^727849168353126324=((18547486091939786095:ℕ):ZMod 21107625882240663397) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21107625882240663397-1)/1093=19311643076157972 by norm_num]
      have value : (5:ZMod 21107625882240663397)^19311643076157972=((510512344075007199:ℕ):ZMod 21107625882240663397) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18497742410113).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (21107625882240663397-1)/18497742410113=1141092 by norm_num]
      have value : (5:ZMod 21107625882240663397)^1141092=((20405087937146533613:ℕ):ZMod 21107625882240663397) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_52321128298429854433 : Nat.Prime 52321128298429854433 := by
  refine lucas_primality 52321128298429854433 (5 : ZMod 52321128298429854433) ?_ (fun q hq hd => ?_)
  · rw [show 52321128298429854433-1=52321128298429854432 by norm_num]
    reduce_mod_char
  · have e : 52321128298429854433-1 = [2^5, 3^1, 359^1, 761^1, 1994925871283^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52321128298429854433-1)/2=26160564149214927216 by norm_num]
      have value : (5:ZMod 52321128298429854433)^26160564149214927216=((52321128298429854432:ℕ):ZMod 52321128298429854433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52321128298429854433-1)/3=17440376099476618144 by norm_num]
      have value : (5:ZMod 52321128298429854433)^17440376099476618144=((44288464680988735319:ℕ):ZMod 52321128298429854433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52321128298429854433-1)/359=145741304452450848 by norm_num]
      have value : (5:ZMod 52321128298429854433)^145741304452450848=((52198755623468628393:ℕ):ZMod 52321128298429854433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52321128298429854433-1)/761=68753125227897312 by norm_num]
      have value : (5:ZMod 52321128298429854433)^68753125227897312=((43107366268624607662:ℕ):ZMod 52321128298429854433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1994925871283).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52321128298429854433-1)/1994925871283=26227104 by norm_num]
      have value : (5:ZMod 52321128298429854433)^26227104=((48148593335342614875:ℕ):ZMod 52321128298429854433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_56527168264117378501 : Nat.Prime 56527168264117378501 := by
  refine lucas_primality 56527168264117378501 (10 : ZMod 56527168264117378501) ?_ (fun q hq hd => ?_)
  · rw [show 56527168264117378501-1=56527168264117378500 by norm_num]
    reduce_mod_char
  · have e : 56527168264117378501-1 = [2^2, 3^1, 5^3, 881^1, 42775004361799^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56527168264117378501-1)/2=28263584132058689250 by norm_num]
      have value : (10:ZMod 56527168264117378501)^28263584132058689250=((56527168264117378500:ℕ):ZMod 56527168264117378501) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56527168264117378501-1)/3=18842389421372459500 by norm_num]
      have value : (10:ZMod 56527168264117378501)^18842389421372459500=((28520996074765022457:ℕ):ZMod 56527168264117378501) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56527168264117378501-1)/5=11305433652823475700 by norm_num]
      have value : (10:ZMod 56527168264117378501)^11305433652823475700=((52824353129400953769:ℕ):ZMod 56527168264117378501) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56527168264117378501-1)/881=64162506542698500 by norm_num]
      have value : (10:ZMod 56527168264117378501)^64162506542698500=((2675976216712568837:ℕ):ZMod 56527168264117378501) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_42775004361799).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (56527168264117378501-1)/42775004361799=1321500 by norm_num]
      have value : (10:ZMod 56527168264117378501)^1321500=((39786520987568754380:ℕ):ZMod 56527168264117378501) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_135505324721501415991 : Nat.Prime 135505324721501415991 := by
  refine lucas_primality 135505324721501415991 (6 : ZMod 135505324721501415991) ?_ (fun q hq hd => ?_)
  · rw [show 135505324721501415991-1=135505324721501415990 by norm_num]
    reduce_mod_char
  · have e : 135505324721501415991-1 = [2^1, 3^3, 5^1, 107^1, 1471^1, 3188571402521^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/2=67752662360750707995 by norm_num]
      have value : (6:ZMod 135505324721501415991)^67752662360750707995=((135505324721501415990:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/3=45168441573833805330 by norm_num]
      have value : (6:ZMod 135505324721501415991)^45168441573833805330=((22308416319585149917:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/5=27101064944300283198 by norm_num]
      have value : (6:ZMod 135505324721501415991)^27101064944300283198=((66964109264864210976:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/107=1266404903939265570 by norm_num]
      have value : (6:ZMod 135505324721501415991)^1266404903939265570=((51755101233680243223:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/1471=92117827818831690 by norm_num]
      have value : (6:ZMod 135505324721501415991)^92117827818831690=((3593295020997117158:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3188571402521).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (135505324721501415991-1)/3188571402521=42497190 by norm_num]
      have value : (6:ZMod 135505324721501415991)^42497190=((77629458954948898599:ℕ):ZMod 135505324721501415991) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_213924906379924549637 : Nat.Prime 213924906379924549637 := by
  refine lucas_primality 213924906379924549637 (2 : ZMod 213924906379924549637) ?_ (fun q hq hd => ?_)
  · rw [show 213924906379924549637-1=213924906379924549636 by norm_num]
    reduce_mod_char
  · have e : 213924906379924549637-1 = [2^2, 79^1, 647^1, 1046333155850393^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (213924906379924549637-1)/2=106962453189962274818 by norm_num]
      have value : (2:ZMod 213924906379924549637)^106962453189962274818=((213924906379924549636:ℕ):ZMod 213924906379924549637) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (213924906379924549637-1)/79=2707910207340817084 by norm_num]
      have value : (2:ZMod 213924906379924549637)^2707910207340817084=((61062217853675383086:ℕ):ZMod 213924906379924549637) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (213924906379924549637-1)/647=330641277248724188 by norm_num]
      have value : (2:ZMod 213924906379924549637)^330641277248724188=((84496641316870378168:ℕ):ZMod 213924906379924549637) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1046333155850393).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (213924906379924549637-1)/1046333155850393=204452 by norm_num]
      have value : (2:ZMod 213924906379924549637)^204452=((38295563958146828095:ℕ):ZMod 213924906379924549637) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_452217346112939028007 : Nat.Prime 452217346112939028007 := by
  refine lucas_primality 452217346112939028007 (5 : ZMod 452217346112939028007) ?_ (fun q hq hd => ?_)
  · rw [show 452217346112939028007-1=452217346112939028006 by norm_num]
    reduce_mod_char
  · have e : 452217346112939028007-1 = [2^1, 3^1, 7^3, 11^1, 1433^1, 107873^1, 129226093^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/2=226108673056469514003 by norm_num]
      have value : (5:ZMod 452217346112939028007)^226108673056469514003=((452217346112939028006:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/3=150739115370979676002 by norm_num]
      have value : (5:ZMod 452217346112939028007)^150739115370979676002=((88765189663902493536:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/7=64602478016134146858 by norm_num]
      have value : (5:ZMod 452217346112939028007)^64602478016134146858=((132421740046178152699:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/11=41110667828449002546 by norm_num]
      have value : (5:ZMod 452217346112939028007)^41110667828449002546=((249438397390532537473:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/1433=315573863302818582 by norm_num]
      have value : (5:ZMod 452217346112939028007)^315573863302818582=((278522485256555792883:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/107873=4192127280347622 by norm_num]
      have value : (5:ZMod 452217346112939028007)^4192127280347622=((119600279593061345429:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_129226093).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (452217346112939028007-1)/129226093=3499427519742 by norm_num]
      have value : (5:ZMod 452217346112939028007)^3499427519742=((354464428246073498921:ℕ):ZMod 452217346112939028007) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_526838190432945726217 : Nat.Prime 526838190432945726217 := by
  refine lucas_primality 526838190432945726217 (20 : ZMod 526838190432945726217) ?_ (fun q hq hd => ?_)
  · rw [show 526838190432945726217-1=526838190432945726216 by norm_num]
    reduce_mod_char
  · have e : 526838190432945726217-1 = [2^3, 3^1, 7^1, 1511^1, 67933^1, 30550808599^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/2=263419095216472863108 by norm_num]
      have value : (20:ZMod 526838190432945726217)^263419095216472863108=((526838190432945726216:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/3=175612730144315242072 by norm_num]
      have value : (20:ZMod 526838190432945726217)^175612730144315242072=((269756983219002478557:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/7=75262598633277960888 by norm_num]
      have value : (20:ZMod 526838190432945726217)^75262598633277960888=((88679760659339654540:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/1511=348668557533385656 by norm_num]
      have value : (20:ZMod 526838190432945726217)^348668557533385656=((8771446894971634898:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/67933=7755261661238952 by norm_num]
      have value : (20:ZMod 526838190432945726217)^7755261661238952=((453876615848834305191:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_30550808599).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (526838190432945726217-1)/30550808599=17244656184 by norm_num]
      have value : (20:ZMod 526838190432945726217)^17244656184=((397461073726664439259:ℕ):ZMod 526838190432945726217) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_726298635724247560213 : Nat.Prime 726298635724247560213 := by
  refine lucas_primality 726298635724247560213 (5 : ZMod 726298635724247560213) ?_ (fun q hq hd => ?_)
  · rw [show 726298635724247560213-1=726298635724247560212 by norm_num]
    reduce_mod_char
  · have e : 726298635724247560213-1 = [2^2, 3^3, 7^1, 47^2, 1789^1, 207679^1, 1170563^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/2=363149317862123780106 by norm_num]
      have value : (5:ZMod 726298635724247560213)^363149317862123780106=((726298635724247560212:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/3=242099545241415853404 by norm_num]
      have value : (5:ZMod 726298635724247560213)^242099545241415853404=((204815840045897980466:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/7=103756947960606794316 by norm_num]
      have value : (5:ZMod 726298635724247560213)^103756947960606794316=((364833043738293694413:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/47=15453162462218033196 by norm_num]
      have value : (5:ZMod 726298635724247560213)^15453162462218033196=((32612443634361295325:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/1789=405980232378003108 by norm_num]
      have value : (5:ZMod 726298635724247560213)^405980232378003108=((116951816265996202920:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/207679=3497217512238828 by norm_num]
      have value : (5:ZMod 726298635724247560213)^3497217512238828=((515712076676129872274:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (726298635724247560213-1)/1170563=620469496920924 by norm_num]
      have value : (5:ZMod 726298635724247560213)^620469496920924=((645506027537088664976:ℕ):ZMod 726298635724247560213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_3848818738276552330093 : Nat.Prime 3848818738276552330093 := by
  refine lucas_primality 3848818738276552330093 (2 : ZMod 3848818738276552330093) ?_ (fun q hq hd => ?_)
  · rw [show 3848818738276552330093-1=3848818738276552330092 by norm_num]
    reduce_mod_char
  · have e : 3848818738276552330093-1 = [2^2, 3^1, 11^1, 227^1, 128448095657340553^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3848818738276552330093-1)/2=1924409369138276165046 by norm_num]
      have value : (2:ZMod 3848818738276552330093)^1924409369138276165046=((3848818738276552330092:ℕ):ZMod 3848818738276552330093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3848818738276552330093-1)/3=1282939579425517443364 by norm_num]
      have value : (2:ZMod 3848818738276552330093)^1282939579425517443364=((2481605057432445955059:ℕ):ZMod 3848818738276552330093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3848818738276552330093-1)/11=349892612570595666372 by norm_num]
      have value : (2:ZMod 3848818738276552330093)^349892612570595666372=((2548356106378679683788:ℕ):ZMod 3848818738276552330093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3848818738276552330093-1)/227=16955148626768952996 by norm_num]
      have value : (2:ZMod 3848818738276552330093)^16955148626768952996=((2212938904976707598883:ℕ):ZMod 3848818738276552330093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_128448095657340553).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3848818738276552330093-1)/128448095657340553=29964 by norm_num]
      have value : (2:ZMod 3848818738276552330093)^29964=((2216116048055463762233:ℕ):ZMod 3848818738276552330093) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5969702497213057419979 : Nat.Prime 5969702497213057419979 := by
  refine lucas_primality 5969702497213057419979 (3 : ZMod 5969702497213057419979) ?_ (fun q hq hd => ?_)
  · rw [show 5969702497213057419979-1=5969702497213057419978 by norm_num]
    reduce_mod_char
  · have e : 5969702497213057419979-1 = [2^1, 3^1, 7^1, 156828593^1, 906312879713^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5969702497213057419979-1)/2=2984851248606528709989 by norm_num]
      have value : (3:ZMod 5969702497213057419979)^2984851248606528709989=((5969702497213057419978:ℕ):ZMod 5969702497213057419979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5969702497213057419979-1)/3=1989900832404352473326 by norm_num]
      have value : (3:ZMod 5969702497213057419979)^1989900832404352473326=((4103627675246200543834:ℕ):ZMod 5969702497213057419979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5969702497213057419979-1)/7=852814642459008202854 by norm_num]
      have value : (3:ZMod 5969702497213057419979)^852814642459008202854=((150542619710323359693:ℕ):ZMod 5969702497213057419979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_156828593).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5969702497213057419979-1)/156828593=38065140947946 by norm_num]
      have value : (3:ZMod 5969702497213057419979)^38065140947946=((1819572014708103779324:ℕ):ZMod 5969702497213057419979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_906312879713).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5969702497213057419979-1)/906312879713=6586800906 by norm_num]
      have value : (3:ZMod 5969702497213057419979)^6586800906=((597198840362345504495:ℕ):ZMod 5969702497213057419979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6099372765807893641129 : Nat.Prime 6099372765807893641129 := by
  refine lucas_primality 6099372765807893641129 (13 : ZMod 6099372765807893641129) ?_ (fun q hq hd => ?_)
  · rw [show 6099372765807893641129-1=6099372765807893641128 by norm_num]
    reduce_mod_char
  · have e : 6099372765807893641129-1 = [2^3, 3^1, 173^1, 1231^1, 1301^1, 917260056569^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/2=3049686382903946820564 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^3049686382903946820564=((6099372765807893641128:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/3=2033124255269297880376 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^2033124255269297880376=((5963648255451484636251:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/173=35256489975768171336 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^35256489975768171336=((5321504087411621909499:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/1231=4954811345091708888 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^4954811345091708888=((3389179435442247175679:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/1301=4688218882250494728 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^4688218882250494728=((2694363546360370044926:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_917260056569).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6099372765807893641129-1)/917260056569=6649556712 by norm_num]
      have value : (13:ZMod 6099372765807893641129)^6649556712=((4574289025781888331391:ℕ):ZMod 6099372765807893641129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_11518279837865991731213 : Nat.Prime 11518279837865991731213 := by
  refine lucas_primality 11518279837865991731213 (2 : ZMod 11518279837865991731213) ?_ (fun q hq hd => ?_)
  · rw [show 11518279837865991731213-1=11518279837865991731212 by norm_num]
    reduce_mod_char
  · have e : 11518279837865991731213-1 = [2^2, 7^1, 92767^1, 4434412421083387^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11518279837865991731213-1)/2=5759139918932995865606 by norm_num]
      have value : (2:ZMod 11518279837865991731213)^5759139918932995865606=((11518279837865991731212:ℕ):ZMod 11518279837865991731213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11518279837865991731213-1)/7=1645468548266570247316 by norm_num]
      have value : (2:ZMod 11518279837865991731213)^1645468548266570247316=((555946787460089539400:ℕ):ZMod 11518279837865991731213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11518279837865991731213-1)/92767=124163547790334836 by norm_num]
      have value : (2:ZMod 11518279837865991731213)^124163547790334836=((4854458910410921810916:ℕ):ZMod 11518279837865991731213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4434412421083387).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11518279837865991731213-1)/4434412421083387=2597476 by norm_num]
      have value : (2:ZMod 11518279837865991731213)^2597476=((2163271104154134935500:ℕ):ZMod 11518279837865991731213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13069637768531811105997 : Nat.Prime 13069637768531811105997 := by
  refine lucas_primality 13069637768531811105997 (14 : ZMod 13069637768531811105997) ?_ (fun q hq hd => ?_)
  · rw [show 13069637768531811105997-1=13069637768531811105996 by norm_num]
    reduce_mod_char
  · have e : 13069637768531811105997-1 = [2^2, 3^1, 7^1, 163^1, 114599^1, 8329440546187^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/2=6534818884265905552998 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^6534818884265905552998=((13069637768531811105996:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/3=4356545922843937035332 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^4356545922843937035332=((7737571407595239953416:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/7=1867091109790258729428 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^1867091109790258729428=((10224154819464332771222:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/163=80181826800808657092 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^80181826800808657092=((9349046714155655232321:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/114599=114046699958392404 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^114046699958392404=((8161350053591891554307:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8329440546187).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13069637768531811105997-1)/8329440546187=1569089508 by norm_num]
      have value : (14:ZMod 13069637768531811105997)^1569089508=((10513024957685594371876:ℕ):ZMod 13069637768531811105997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_22282165051327294692847 : Nat.Prime 22282165051327294692847 := by
  refine lucas_primality 22282165051327294692847 (3 : ZMod 22282165051327294692847) ?_ (fun q hq hd => ?_)
  · rw [show 22282165051327294692847-1=22282165051327294692846 by norm_num]
    reduce_mod_char
  · have e : 22282165051327294692847-1 = [2^1, 3^1, 17^1, 276828863^1, 789125079571^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22282165051327294692847-1)/2=11141082525663647346423 by norm_num]
      have value : (3:ZMod 22282165051327294692847)^11141082525663647346423=((22282165051327294692846:ℕ):ZMod 22282165051327294692847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22282165051327294692847-1)/3=7427388350442431564282 by norm_num]
      have value : (3:ZMod 22282165051327294692847)^7427388350442431564282=((4742602917348299753181:ℕ):ZMod 22282165051327294692847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22282165051327294692847-1)/17=1310715591254546746638 by norm_num]
      have value : (3:ZMod 22282165051327294692847)^1310715591254546746638=((6628711153452697181571:ℕ):ZMod 22282165051327294692847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_276828863).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22282165051327294692847-1)/276828863=80490758116242 by norm_num]
      have value : (3:ZMod 22282165051327294692847)^80490758116242=((1929261453651732012297:ℕ):ZMod 22282165051327294692847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_789125079571).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (22282165051327294692847-1)/789125079571=28236544026 by norm_num]
      have value : (3:ZMod 22282165051327294692847)^28236544026=((1310619823617255431869:ℕ):ZMod 22282165051327294692847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_37954229165720344974463 : Nat.Prime 37954229165720344974463 := by
  refine lucas_primality 37954229165720344974463 (5 : ZMod 37954229165720344974463) ?_ (fun q hq hd => ?_)
  · rw [show 37954229165720344974463-1=37954229165720344974462 by norm_num]
    reduce_mod_char
  · have e : 37954229165720344974463-1 = [2^1, 3^1, 7^1, 37^2, 1583^1, 416990846864693^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/2=18977114582860172487231 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^18977114582860172487231=((37954229165720344974462:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/3=12651409721906781658154 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^12651409721906781658154=((29449024216994844776872:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/7=5422032737960049282066 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^5422032737960049282066=((35388006852467280052756:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/37=1025789977451901215526 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^1025789977451901215526=((29019267644744064362855:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/1583=23976139713026118114 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^23976139713026118114=((18237666773671317385395:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_416990846864693).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37954229165720344974463-1)/416990846864693=91019334 by norm_num]
      have value : (5:ZMod 37954229165720344974463)^91019334=((9740549524058351546866:ℕ):ZMod 37954229165720344974463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_131164871075947060375997 : Nat.Prime 131164871075947060375997 := by
  refine lucas_primality 131164871075947060375997 (2 : ZMod 131164871075947060375997) ?_ (fun q hq hd => ?_)
  · rw [show 131164871075947060375997-1=131164871075947060375996 by norm_num]
    reduce_mod_char
  · have e : 131164871075947060375997-1 = [2^2, 7^3, 41^1, 541^1, 2221^1, 1940589802793^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/2=65582435537973530187998 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^65582435537973530187998=((131164871075947060375996:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/7=18737838725135294339428 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^18737838725135294339428=((64307135936528199938954:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/41=3199143196974318545756 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^3199143196974318545756=((123826117910061380054459:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/541=242448929900086987756 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^242448929900086987756=((125499345072359859623205:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/2221=59056673154411103276 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^59056673154411103276=((57832378200909783523090:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1940589802793).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (131164871075947060375997-1)/1940589802793=67590209372 by norm_num]
      have value : (2:ZMod 131164871075947060375997)^67590209372=((33878022853071323339832:ℕ):ZMod 131164871075947060375997) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_193047936293453023863433 : Nat.Prime 193047936293453023863433 := by
  refine lucas_primality 193047936293453023863433 (5 : ZMod 193047936293453023863433) ?_ (fun q hq hd => ?_)
  · rw [show 193047936293453023863433-1=193047936293453023863432 by norm_num]
    reduce_mod_char
  · have e : 193047936293453023863433-1 = [2^3, 3^5, 11^1, 1409^1, 137477^1, 46605286061^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/2=96523968146726511931716 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^96523968146726511931716=((193047936293453023863432:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/3=64349312097817674621144 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^64349312097817674621144=((115898400065668603274686:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/11=17549812390313911260312 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^17549812390313911260312=((90735777446862821128377:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/1409=137010600634104346248 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^137010600634104346248=((130451806571596996527146:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/137477=1404219878913949416 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^1404219878913949416=((186859917228367790939859:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_46605286061).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (193047936293453023863433-1)/46605286061=4142189708712 by norm_num]
      have value : (5:ZMod 193047936293453023863433)^4142189708712=((138178742096188297297820:ℕ):ZMod 193047936293453023863433) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_350864626440168759037393 : Nat.Prime 350864626440168759037393 := by
  refine lucas_primality 350864626440168759037393 (5 : ZMod 350864626440168759037393) ?_ (fun q hq hd => ?_)
  · rw [show 350864626440168759037393-1=350864626440168759037392 by norm_num]
    reduce_mod_char
  · have e : 350864626440168759037393-1 = [2^4, 3^2, 7^1, 13^1, 1259^1, 21267183145829197^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/2=175432313220084379518696 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^175432313220084379518696=((350864626440168759037392:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/3=116954875480056253012464 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^116954875480056253012464=((155140366483455615394390:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/7=50123518062881251291056 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^50123518062881251291056=((113353081695921558995276:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/13=26989586649243750695184 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^26989586649243750695184=((338788446682118284644698:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/1259=278685167942945797488 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^278685167942945797488=((242468333216328564002101:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_21267183145829197).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (350864626440168759037393-1)/21267183145829197=16497936 by norm_num]
      have value : (5:ZMod 350864626440168759037393)^16497936=((46736762430100253570652:ℕ):ZMod 350864626440168759037393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_704087872752028285850393 : Nat.Prime 704087872752028285850393 := by
  refine lucas_primality 704087872752028285850393 (5 : ZMod 704087872752028285850393) ?_ (fun q hq hd => ?_)
  · rw [show 704087872752028285850393-1=704087872752028285850392 by norm_num]
    reduce_mod_char
  · have e : 704087872752028285850393-1 = [2^3, 7^1, 317^1, 1231^1, 2825299^1, 11403997309^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/2=352043936376014142925196 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^352043936376014142925196=((704087872752028285850392:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/7=100583981821718326550056 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^100583981821718326550056=((279728288705491737135228:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/317=2221097390384947273976 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^2221097390384947273976=((1853020188851841:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/1231=571964153332273181032 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^571964153332273181032=((345078206680114941563018:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2825299).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/2825299=249208268842352008 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^249208268842352008=((564492452269356816487710:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11403997309).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (704087872752028285850393-1)/11403997309=61740445360888 by norm_num]
      have value : (5:ZMod 704087872752028285850393)^61740445360888=((181559275172369118773123:ℕ):ZMod 704087872752028285850393) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_967552023902948327226541 : Nat.Prime 967552023902948327226541 := by
  refine lucas_primality 967552023902948327226541 (2 : ZMod 967552023902948327226541) ?_ (fun q hq hd => ?_)
  · rw [show 967552023902948327226541-1=967552023902948327226540 by norm_num]
    reduce_mod_char
  · have e : 967552023902948327226541-1 = [2^2, 3^1, 5^1, 1831^1, 8807136572937814739^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (967552023902948327226541-1)/2=483776011951474163613270 by norm_num]
      have value : (2:ZMod 967552023902948327226541)^483776011951474163613270=((967552023902948327226540:ℕ):ZMod 967552023902948327226541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (967552023902948327226541-1)/3=322517341300982775742180 by norm_num]
      have value : (2:ZMod 967552023902948327226541)^322517341300982775742180=((272808077434174260243911:ℕ):ZMod 967552023902948327226541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (967552023902948327226541-1)/5=193510404780589665445308 by norm_num]
      have value : (2:ZMod 967552023902948327226541)^193510404780589665445308=((85878149356694540181079:ℕ):ZMod 967552023902948327226541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (967552023902948327226541-1)/1831=528428194376268884340 by norm_num]
      have value : (2:ZMod 967552023902948327226541)^528428194376268884340=((572171548061421824074731:ℕ):ZMod 967552023902948327226541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8807136572937814739).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (967552023902948327226541-1)/8807136572937814739=109860 by norm_num]
      have value : (2:ZMod 967552023902948327226541)^109860=((549284294026486605934164:ℕ):ZMod 967552023902948327226541) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_6428896180932322631868319 : Nat.Prime 6428896180932322631868319 := by
  refine lucas_primality 6428896180932322631868319 (13 : ZMod 6428896180932322631868319) ?_ (fun q hq hd => ?_)
  · rw [show 6428896180932322631868319-1=6428896180932322631868318 by norm_num]
    reduce_mod_char
  · have e : 6428896180932322631868319-1 = [2^1, 3^2, 41^1, 317^1, 967^1, 1187^1, 18223^1, 1313783249^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/2=3214448090466161315934159 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^3214448090466161315934159=((6428896180932322631868318:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/3=2142965393644107543956106 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^2142965393644107543956106=((5566353335684733409522765:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/41=156802345876398112972398 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^156802345876398112972398=((3613518258797893159570558:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/317=20280429592846443633654 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^20280429592846443633654=((4166006745640595839284143:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/967=6648289742432598378354 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^6648289742432598378354=((4167982257656293846353157:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/1187=5416087768266489159114 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^5416087768266489159114=((1496097979428088286216444:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/18223=352790220102745027266 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^352790220102745027266=((5763383194767120113429217:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1313783249).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6428896180932322631868319-1)/1313783249=4893422248933182 by norm_num]
      have value : (13:ZMod 6428896180932322631868319)^4893422248933182=((6422019583456567125889828:ℕ):ZMod 6428896180932322631868319) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_14141348065551419616688753 : Nat.Prime 14141348065551419616688753 := by
  refine lucas_primality 14141348065551419616688753 (7 : ZMod 14141348065551419616688753) ?_ (fun q hq hd => ?_)
  · rw [show 14141348065551419616688753-1=14141348065551419616688752 by norm_num]
    reduce_mod_char
  · have e : 14141348065551419616688753-1 = [2^4, 3^1, 11^1, 47^1, 463^1, 7608467^1, 161763628157^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/2=7070674032775709808344376 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^7070674032775709808344376=((14141348065551419616688752:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/3=4713782688517139872229584 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^4713782688517139872229584=((9018546581439891412002257:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/11=1285577096868310874244432 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^1285577096868310874244432=((1033366051209782819613724:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/47=300879746075562119504016 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^300879746075562119504016=((8265575199983416261474285:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/463=30542868392119696796304 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^30542868392119696796304=((4559489206907789446645605:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_7608467).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/7608467=1858633028907323856 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^1858633028907323856=((6515026242410785198016430:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_161763628157).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14141348065551419616688753-1)/161763628157=87419825004336 by norm_num]
      have value : (7:ZMod 14141348065551419616688753)^87419825004336=((10968440460406604704631396:ℕ):ZMod 14141348065551419616688753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1409964484596848034116453549 : Nat.Prime 1409964484596848034116453549 := by
  refine lucas_primality 1409964484596848034116453549 (2 : ZMod 1409964484596848034116453549) ?_ (fun q hq hd => ?_)
  · rw [show 1409964484596848034116453549-1=1409964484596848034116453548 by norm_num]
    reduce_mod_char
  · have e : 1409964484596848034116453549-1 = [2^2, 7^1, 47^1, 73^1, 199^1, 881^1, 469723^1, 178220892103^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/2=704982242298424017058226774 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^704982242298424017058226774=((1409964484596848034116453548:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/7=201423497799549719159493364 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^201423497799549719159493364=((809357680115048266577714854:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/47=29999244353124426257796884 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^29999244353124426257796884=((1054758005417632197562367166:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/73=19314581980778740193376076 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^19314581980778740193376076=((280626545913149285813059266:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/199=7085248666315819266916852 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^7085248666315819266916852=((1162067579853075766241589567:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/881=1600413716909021605126508 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^1600413716909021605126508=((861810133127264313536395106:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/469723=3001693518513779470276 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^3001693518513779470276=((727745690513213893186345662:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_178220892103).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1409964484596848034116453549-1)/178220892103=7911331090083316 by norm_num]
      have value : (2:ZMod 1409964484596848034116453549)^7911331090083316=((651549253238604208696871372:ℕ):ZMod 1409964484596848034116453549) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_1487469458468700174260255129 : Nat.Prime 1487469458468700174260255129 := by
  refine lucas_primality 1487469458468700174260255129 (6 : ZMod 1487469458468700174260255129) ?_ (fun q hq hd => ?_)
  · rw [show 1487469458468700174260255129-1=1487469458468700174260255128 by norm_num]
    reduce_mod_char
  · have e : 1487469458468700174260255129-1 = [2^3, 379^1, 1392361^1, 352344105291537089^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1487469458468700174260255129-1)/2=743734729234350087130127564 by norm_num]
      have value : (6:ZMod 1487469458468700174260255129)^743734729234350087130127564=((1487469458468700174260255128:ℕ):ZMod 1487469458468700174260255129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1487469458468700174260255129-1)/379=3924721526302638982217032 by norm_num]
      have value : (6:ZMod 1487469458468700174260255129)^3924721526302638982217032=((841045671204840782621869813:ℕ):ZMod 1487469458468700174260255129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1487469458468700174260255129-1)/1392361=1068307327243940453848 by norm_num]
      have value : (6:ZMod 1487469458468700174260255129)^1068307327243940453848=((69060517848600272221938676:ℕ):ZMod 1487469458468700174260255129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_352344105291537089).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1487469458468700174260255129-1)/352344105291537089=4221638552 by norm_num]
      have value : (6:ZMod 1487469458468700174260255129)^4221638552=((770216273919696518667800920:ℕ):ZMod 1487469458468700174260255129) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_9425664721994083170070495369 : Nat.Prime 9425664721994083170070495369 := by
  refine lucas_primality 9425664721994083170070495369 (11 : ZMod 9425664721994083170070495369) ?_ (fun q hq hd => ?_)
  · rw [show 9425664721994083170070495369-1=9425664721994083170070495368 by norm_num]
    reduce_mod_char
  · have e : 9425664721994083170070495369-1 = [2^3, 3^1, 7^1, 71^1, 521^1, 137273^1, 11048962734365707^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/2=4712832360997041585035247684 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^4712832360997041585035247684=((9425664721994083170070495368:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/3=3141888240664694390023498456 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^3141888240664694390023498456=((711412602988181898869980485:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/7=1346523531713440452867213624 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^1346523531713440452867213624=((8375787010431562974506148870:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/71=132755841154846241831978808 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^132755841154846241831978808=((3014899540361003783760301347:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/521=18091486990391714337947208 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^18091486990391714337947208=((1537711326096407881351309815:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/137273=68663646325162873763016 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^68663646325162873763016=((7633875321479457571078120328:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11048962734365707).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9425664721994083170070495369-1)/11048962734365707=853081411224 by norm_num]
      have value : (11:ZMod 9425664721994083170070495369)^853081411224=((7502257361902732553487860402:ℕ):ZMod 9425664721994083170070495369) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_70903209371751129597097298983 : Nat.Prime 70903209371751129597097298983 := by
  refine lucas_primality 70903209371751129597097298983 (5 : ZMod 70903209371751129597097298983) ?_ (fun q hq hd => ?_)
  · rw [show 70903209371751129597097298983-1=70903209371751129597097298982 by norm_num]
    reduce_mod_char
  · have e : 70903209371751129597097298983-1 = [2^1, 3^1, 19^1, 41^1, 193^1, 1607^1, 6648059477^1, 7357141409^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/2=35451604685875564798548649491 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^35451604685875564798548649491=((70903209371751129597097298982:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/3=23634403123917043199032432994 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^23634403123917043199032432994=((29656551247206008786305919194:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/19=3731747861671112084057752578 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^3731747861671112084057752578=((46582412588888925430323807064:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/41=1729346570042710477977982902 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^1729346570042710477977982902=((52687558919078419139932115530:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/193=367374141822544712938327974 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^367374141822544712938327974=((20333857433175729482730602736:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/1607=44121474406814641939699626 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^44121474406814641939699626=((32076844578575038141023318246:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6648059477).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/6648059477=10665248952277255566 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^10665248952277255566=((51697893515168890231383538693:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_7357141409).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70903209371751129597097298983-1)/7357141409=9637331326133700198 by norm_num]
      have value : (5:ZMod 70903209371751129597097298983)^9637331326133700198=((50073115613970702787145036425:ℕ):ZMod 70903209371751129597097298983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_276214678002708474605252460569 : Nat.Prime 276214678002708474605252460569 := by
  refine lucas_primality 276214678002708474605252460569 (6 : ZMod 276214678002708474605252460569) ?_ (fun q hq hd => ?_)
  · rw [show 276214678002708474605252460569-1=276214678002708474605252460568 by norm_num]
    reduce_mod_char
  · have e : 276214678002708474605252460569-1 = [2^3, 281^1, 49569097^1, 2478788307237258403^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276214678002708474605252460569-1)/2=138107339001354237302626230284 by norm_num]
      have value : (6:ZMod 276214678002708474605252460569)^138107339001354237302626230284=((276214678002708474605252460568:ℕ):ZMod 276214678002708474605252460569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276214678002708474605252460569-1)/281=982970384351275710338976728 by norm_num]
      have value : (6:ZMod 276214678002708474605252460569)^982970384351275710338976728=((44340491640521302426134925636:ℕ):ZMod 276214678002708474605252460569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_49569097).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276214678002708474605252460569-1)/49569097=5572316114669356889944 by norm_num]
      have value : (6:ZMod 276214678002708474605252460569)^5572316114669356889944=((19270561705823117535487355155:ℕ):ZMod 276214678002708474605252460569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2478788307237258403).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (276214678002708474605252460569-1)/2478788307237258403=111431330056 by norm_num]
      have value : (6:ZMod 276214678002708474605252460569)^111431330056=((250304420493527076075034623893:ℕ):ZMod 276214678002708474605252460569) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_698596918188385944388559344951 : Nat.Prime 698596918188385944388559344951 := by
  refine lucas_primality 698596918188385944388559344951 (7 : ZMod 698596918188385944388559344951) ?_ (fun q hq hd => ?_)
  · rw [show 698596918188385944388559344951-1=698596918188385944388559344950 by norm_num]
    reduce_mod_char
  · have e : 698596918188385944388559344951-1 = [2^1, 3^1, 5^2, 7^1, 47^1, 1229^1, 11518279837865991731213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/2=349298459094192972194279672475 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^349298459094192972194279672475=((698596918188385944388559344950:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/3=232865639396128648129519781650 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^232865639396128648129519781650=((2430619349238562420131399590:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/5=139719383637677188877711868990 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^139719383637677188877711868990=((193586071179415998328381116720:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/7=99799559741197992055508477850 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^99799559741197992055508477850=((471535876162840131551688288761:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/47=14863764216774169029543815850 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^14863764216774169029543815850=((407620585931169802588280774864:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/1229=568427109998686691935361550 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^568427109998686691935361550=((262517758722120220249307999161:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11518279837865991731213).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (698596918188385944388559344951-1)/11518279837865991731213=60651150 by norm_num]
      have value : (7:ZMod 698596918188385944388559344951)^60651150=((532505589842612056315342586805:ℕ):ZMod 698596918188385944388559344951) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_83788111263695161224852038971261 : Nat.Prime 83788111263695161224852038971261 := by
  refine lucas_primality 83788111263695161224852038971261 (2 : ZMod 83788111263695161224852038971261) ?_ (fun q hq hd => ?_)
  · rw [show 83788111263695161224852038971261-1=83788111263695161224852038971260 by norm_num]
    reduce_mod_char
  · have e : 83788111263695161224852038971261-1 = [2^2, 3^2, 5^1, 7^1, 1289^1, 24027723913^1, 2147070501214493^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/2=41894055631847580612426019485630 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^41894055631847580612426019485630=((83788111263695161224852038971260:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/3=27929370421231720408284012990420 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^27929370421231720408284012990420=((56672102601940109945538370536289:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/5=16757622252739032244970407794252 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^16757622252739032244970407794252=((573278461405805925819218607148:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/7=11969730180527880174978862710180 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^11969730180527880174978862710180=((27490190341216728711375281518724:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/1289=65002413703409744937821597340 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^65002413703409744937821597340=((49830600419351040120852829445332:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_24027723913).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/24027723913=3487143083842506661020 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^3487143083842506661020=((63726404139642110114982837617287:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2147070501214493).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (83788111263695161224852038971261-1)/2147070501214493=39024387516059820 by norm_num]
      have value : (2:ZMod 83788111263695161224852038971261)^39024387516059820=((476764417319973364250772434635:ℕ):ZMod 83788111263695161224852038971261) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_85580682523570190171339114580943 : Nat.Prime 85580682523570190171339114580943 := by
  refine lucas_primality 85580682523570190171339114580943 (10 : ZMod 85580682523570190171339114580943) ?_ (fun q hq hd => ?_)
  · rw [show 85580682523570190171339114580943-1=85580682523570190171339114580942 by norm_num]
    reduce_mod_char
  · have e : 85580682523570190171339114580943-1 = [2^1, 3^1, 11^1, 19^1, 31^1, 239^1, 1543^1, 5969702497213057419979^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/2=42790341261785095085669557290471 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^42790341261785095085669557290471=((85580682523570190171339114580942:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/3=28526894174523396723779704860314 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^28526894174523396723779704860314=((21909373966954432512862316676630:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/11=7780062047597290015576283143722 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^7780062047597290015576283143722=((44927447733806902043939047292486:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/19=4504246448608957377438900767418 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^4504246448608957377438900767418=((43193706110653764691430840328377:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/31=2760667178179683553914164986482 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^2760667178179683553914164986482=((83866187008833210661351902058061:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/239=358078169554686988164598805778 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^358078169554686988164598805778=((40403567217866668224443687840253:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/1543=55463825355521834200479011394 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^55463825355521834200479011394=((47430003631289958742689164932946:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_5969702497213057419979).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (85580682523570190171339114580943-1)/5969702497213057419979=14335837098 by norm_num]
      have value : (10:ZMod 85580682523570190171339114580943)^14335837098=((49203010291917484381111616042295:ℕ):ZMod 85580682523570190171339114580943) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_473457692973532185395563485086713 : Nat.Prime 473457692973532185395563485086713 := by
  refine lucas_primality 473457692973532185395563485086713 (5 : ZMod 473457692973532185395563485086713) ?_ (fun q hq hd => ?_)
  · rw [show 473457692973532185395563485086713-1=473457692973532185395563485086712 by norm_num]
    reduce_mod_char
  · have e : 473457692973532185395563485086713-1 = [2^3, 3^2, 43^1, 79^1, 461^1, 1091^1, 3848818738276552330093^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/2=236728846486766092697781742543356 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^236728846486766092697781742543356=((473457692973532185395563485086712:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/3=157819230991177395131854495028904 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^157819230991177395131854495028904=((144870742668661765664487019274284:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/43=11010644022640283381292174071784 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^11010644022640283381292174071784=((64904877130220456700616895431726:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/79=5993135354095344118931183355528 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^5993135354095344118931183355528=((132007765607407247855237616326405:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/461=1027023195170351812137881746392 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^1027023195170351812137881746392=((226434809746135907245060395380947:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/1091=433966721332293478822697969832 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^433966721332293478822697969832=((284518723983644537712767631659220:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3848818738276552330093).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (473457692973532185395563485086713-1)/3848818738276552330093=123013767384 by norm_num]
      have value : (5:ZMod 473457692973532185395563485086713)^123013767384=((9603994823689502168376877086040:ℕ):ZMod 473457692973532185395563485086713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_7435680320517208605889337432108461 : Nat.Prime 7435680320517208605889337432108461 := by
  refine lucas_primality 7435680320517208605889337432108461 (2 : ZMod 7435680320517208605889337432108461) ?_ (fun q hq hd => ?_)
  · rw [show 7435680320517208605889337432108461-1=7435680320517208605889337432108460 by norm_num]
    reduce_mod_char
  · have e : 7435680320517208605889337432108461-1 = [2^2, 3^1, 5^1, 7^1, 1361^1, 583789^1, 22282165051327294692847^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/2=3717840160258604302944668716054230 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^3717840160258604302944668716054230=((7435680320517208605889337432108460:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/3=2478560106839069535296445810702820 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^2478560106839069535296445810702820=((1864024537146161186885472516425196:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/5=1487136064103441721177867486421692 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^1487136064103441721177867486421692=((6359302380226960172241142243307660:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/7=1062240045788172657984191061729780 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^1062240045788172657984191061729780=((6663128439354444544597815382908254:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/1361=5463394798322710217405832058860 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^5463394798322710217405832058860=((4072265170535600755554287656491495:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/583789=12736931186639708192325202140 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^12736931186639708192325202140=((5278233678314013336733923201874166:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_22282165051327294692847).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7435680320517208605889337432108461-1)/22282165051327294692847=333705468180 by norm_num]
      have value : (2:ZMod 7435680320517208605889337432108461)^333705468180=((1737077420877571608068902814912263:ℕ):ZMod 7435680320517208605889337432108461) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
end OMA.DoubleCounts
#print axioms OMA.DoubleCounts.pr_7435680320517208605889337432108461
