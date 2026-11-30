import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace OMA.FiveCopies
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
set_option maxHeartbeats 8000000
theorem prime2 : Nat.Prime 2 := by norm_num
theorem prime3 : Nat.Prime 3 := by norm_num
theorem prime5 : Nat.Prime 5 := by norm_num
theorem prime7 : Nat.Prime 7 := by norm_num
theorem prime11 : Nat.Prime 11 := by norm_num
theorem prime13 : Nat.Prime 13 := by norm_num
theorem prime17 : Nat.Prime 17 := by norm_num
theorem prime19 : Nat.Prime 19 := by norm_num
theorem prime23 : Nat.Prime 23 := by norm_num
theorem prime29 : Nat.Prime 29 := by norm_num
theorem prime31 : Nat.Prime 31 := by norm_num
theorem prime37 : Nat.Prime 37 := by norm_num
theorem prime41 : Nat.Prime 41 := by norm_num
theorem prime43 : Nat.Prime 43 := by norm_num
theorem prime47 : Nat.Prime 47 := by norm_num
theorem prime53 : Nat.Prime 53 := by norm_num
theorem prime59 : Nat.Prime 59 := by norm_num
theorem prime61 : Nat.Prime 61 := by norm_num
theorem prime67 : Nat.Prime 67 := by norm_num
theorem prime71 : Nat.Prime 71 := by norm_num
theorem prime73 : Nat.Prime 73 := by norm_num
theorem prime79 : Nat.Prime 79 := by norm_num
theorem prime83 : Nat.Prime 83 := by norm_num
theorem prime89 : Nat.Prime 89 := by norm_num
theorem prime97 : Nat.Prime 97 := by norm_num
theorem prime101 : Nat.Prime 101 := by norm_num
theorem prime107 : Nat.Prime 107 := by norm_num
theorem prime109 : Nat.Prime 109 := by norm_num
theorem prime113 : Nat.Prime 113 := by norm_num
theorem prime127 : Nat.Prime 127 := by norm_num
theorem prime131 : Nat.Prime 131 := by norm_num
theorem prime137 : Nat.Prime 137 := by norm_num
theorem prime139 : Nat.Prime 139 := by norm_num
theorem prime151 : Nat.Prime 151 := by norm_num
theorem prime157 : Nat.Prime 157 := by norm_num
theorem prime193 : Nat.Prime 193 := by norm_num
theorem prime199 : Nat.Prime 199 := by norm_num
theorem prime211 : Nat.Prime 211 := by norm_num
theorem prime227 : Nat.Prime 227 := by norm_num
theorem prime229 : Nat.Prime 229 := by norm_num
theorem prime241 : Nat.Prime 241 := by norm_num
theorem prime251 : Nat.Prime 251 := by norm_num
theorem prime257 : Nat.Prime 257 := by norm_num
theorem prime271 : Nat.Prime 271 := by norm_num
theorem prime277 : Nat.Prime 277 := by norm_num
theorem prime283 : Nat.Prime 283 := by norm_num
theorem prime307 : Nat.Prime 307 := by norm_num
theorem prime331 : Nat.Prime 331 := by norm_num
theorem prime337 : Nat.Prime 337 := by norm_num
theorem prime349 : Nat.Prime 349 := by norm_num
theorem prime353 : Nat.Prime 353 := by norm_num
theorem prime367 : Nat.Prime 367 := by norm_num
theorem prime397 : Nat.Prime 397 := by norm_num
theorem prime509 : Nat.Prime 509 := by norm_num
theorem prime557 : Nat.Prime 557 := by norm_num
theorem prime571 : Nat.Prime 571 := by norm_num
theorem prime641 : Nat.Prime 641 := by norm_num
theorem prime683 : Nat.Prime 683 := by norm_num
theorem prime727 : Nat.Prime 727 := by norm_num
theorem prime761 : Nat.Prime 761 := by norm_num
theorem prime859 : Nat.Prime 859 := by norm_num
theorem prime953 : Nat.Prime 953 := by norm_num
theorem prime991 : Nat.Prime 991 := by norm_num
theorem prime1013 : Nat.Prime 1013 := by norm_num
theorem prime1097 : Nat.Prime 1097 := by norm_num
theorem prime1103 : Nat.Prime 1103 := by norm_num
theorem prime1123 : Nat.Prime 1123 := by norm_num
theorem prime1321 : Nat.Prime 1321 := by norm_num
theorem prime1361 : Nat.Prime 1361 := by norm_num
theorem prime1429 : Nat.Prime 1429 := by norm_num
theorem prime1451 : Nat.Prime 1451 := by norm_num
theorem prime1549 : Nat.Prime 1549 := by norm_num
theorem prime1777 : Nat.Prime 1777 := by norm_num
theorem prime1913 : Nat.Prime 1913 := by norm_num
theorem prime2179 : Nat.Prime 2179 := by
  refine lucas_primality 2179 (7 : ZMod 2179) ?_ (fun q hq hd => ?_)
  · rw [show 2179-1=2178 by norm_num]
    reduce_mod_char
  · have e : 2179-1 = [2^1, 3^2, 11^2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2179-1)/2=1089 by norm_num]
      have h2 : (7:ZMod 2179)^1089 = ((2178:ℕ):ZMod 2179) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2179-1)/3=726 by norm_num]
      have h2 : (7:ZMod 2179)^726 = ((123:ℕ):ZMod 2179) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2179-1)/11=198 by norm_num]
      have h2 : (7:ZMod 2179)^198 = ((2118:ℕ):ZMod 2179) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2203 : Nat.Prime 2203 := by
  refine lucas_primality 2203 (5 : ZMod 2203) ?_ (fun q hq hd => ?_)
  · rw [show 2203-1=2202 by norm_num]
    reduce_mod_char
  · have e : 2203-1 = [2^1, 3^1, 367^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2203-1)/2=1101 by norm_num]
      have h2 : (5:ZMod 2203)^1101 = ((2202:ℕ):ZMod 2203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2203-1)/3=734 by norm_num]
      have h2 : (5:ZMod 2203)^734 = ((285:ℕ):ZMod 2203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime367).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2203-1)/367=6 by norm_num]
      have h2 : (5:ZMod 2203)^6 = ((204:ℕ):ZMod 2203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2207 : Nat.Prime 2207 := by
  refine lucas_primality 2207 (5 : ZMod 2207) ?_ (fun q hq hd => ?_)
  · rw [show 2207-1=2206 by norm_num]
    reduce_mod_char
  · have e : 2207-1 = [2^1, 1103^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2207-1)/2=1103 by norm_num]
      have h2 : (5:ZMod 2207)^1103 = ((2206:ℕ):ZMod 2207) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1103).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2207-1)/1103=2 by norm_num]
      have h2 : (5:ZMod 2207)^2 = ((25:ℕ):ZMod 2207) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2213 : Nat.Prime 2213 := by
  refine lucas_primality 2213 (2 : ZMod 2213) ?_ (fun q hq hd => ?_)
  · rw [show 2213-1=2212 by norm_num]
    reduce_mod_char
  · have e : 2213-1 = [2^2, 7^1, 79^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2213-1)/2=1106 by norm_num]
      have h2 : (2:ZMod 2213)^1106 = ((2212:ℕ):ZMod 2213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2213-1)/7=316 by norm_num]
      have h2 : (2:ZMod 2213)^316 = ((524:ℕ):ZMod 2213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime79).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2213-1)/79=28 by norm_num]
      have h2 : (2:ZMod 2213)^28 = ((769:ℕ):ZMod 2213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2393 : Nat.Prime 2393 := by
  refine lucas_primality 2393 (3 : ZMod 2393) ?_ (fun q hq hd => ?_)
  · rw [show 2393-1=2392 by norm_num]
    reduce_mod_char
  · have e : 2393-1 = [2^3, 13^1, 23^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2393-1)/2=1196 by norm_num]
      have h2 : (3:ZMod 2393)^1196 = ((2392:ℕ):ZMod 2393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2393-1)/13=184 by norm_num]
      have h2 : (3:ZMod 2393)^184 = ((135:ℕ):ZMod 2393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime23).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2393-1)/23=104 by norm_num]
      have h2 : (3:ZMod 2393)^104 = ((2306:ℕ):ZMod 2393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2731 : Nat.Prime 2731 := by
  refine lucas_primality 2731 (3 : ZMod 2731) ?_ (fun q hq hd => ?_)
  · rw [show 2731-1=2730 by norm_num]
    reduce_mod_char
  · have e : 2731-1 = [2^1, 3^1, 5^1, 7^1, 13^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2731-1)/2=1365 by norm_num]
      have h2 : (3:ZMod 2731)^1365 = ((2730:ℕ):ZMod 2731) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2731-1)/3=910 by norm_num]
      have h2 : (3:ZMod 2731)^910 = ((2284:ℕ):ZMod 2731) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2731-1)/5=546 by norm_num]
      have h2 : (3:ZMod 2731)^546 = ((1633:ℕ):ZMod 2731) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2731-1)/7=390 by norm_num]
      have h2 : (3:ZMod 2731)^390 = ((1238:ℕ):ZMod 2731) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2731-1)/13=210 by norm_num]
      have h2 : (3:ZMod 2731)^210 = ((1024:ℕ):ZMod 2731) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2791 : Nat.Prime 2791 := by
  refine lucas_primality 2791 (6 : ZMod 2791) ?_ (fun q hq hd => ?_)
  · rw [show 2791-1=2790 by norm_num]
    reduce_mod_char
  · have e : 2791-1 = [2^1, 3^2, 5^1, 31^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2791-1)/2=1395 by norm_num]
      have h2 : (6:ZMod 2791)^1395 = ((2790:ℕ):ZMod 2791) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2791-1)/3=930 by norm_num]
      have h2 : (6:ZMod 2791)^930 = ((91:ℕ):ZMod 2791) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2791-1)/5=558 by norm_num]
      have h2 : (6:ZMod 2791)^558 = ((800:ℕ):ZMod 2791) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime31).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2791-1)/31=90 by norm_num]
      have h2 : (6:ZMod 2791)^90 = ((1627:ℕ):ZMod 2791) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2833 : Nat.Prime 2833 := by
  refine lucas_primality 2833 (5 : ZMod 2833) ?_ (fun q hq hd => ?_)
  · rw [show 2833-1=2832 by norm_num]
    reduce_mod_char
  · have e : 2833-1 = [2^4, 3^1, 59^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2833-1)/2=1416 by norm_num]
      have h2 : (5:ZMod 2833)^1416 = ((2832:ℕ):ZMod 2833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2833-1)/3=944 by norm_num]
      have h2 : (5:ZMod 2833)^944 = ((1532:ℕ):ZMod 2833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime59).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2833-1)/59=48 by norm_num]
      have h2 : (5:ZMod 2833)^48 = ((2801:ℕ):ZMod 2833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2857 : Nat.Prime 2857 := by
  refine lucas_primality 2857 (11 : ZMod 2857) ?_ (fun q hq hd => ?_)
  · rw [show 2857-1=2856 by norm_num]
    reduce_mod_char
  · have e : 2857-1 = [2^3, 3^1, 7^1, 17^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2857-1)/2=1428 by norm_num]
      have h2 : (11:ZMod 2857)^1428 = ((2856:ℕ):ZMod 2857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2857-1)/3=952 by norm_num]
      have h2 : (11:ZMod 2857)^952 = ((2506:ℕ):ZMod 2857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2857-1)/7=408 by norm_num]
      have h2 : (11:ZMod 2857)^408 = ((2179:ℕ):ZMod 2857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2857-1)/17=168 by norm_num]
      have h2 : (11:ZMod 2857)^168 = ((1275:ℕ):ZMod 2857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2887 : Nat.Prime 2887 := by
  refine lucas_primality 2887 (5 : ZMod 2887) ?_ (fun q hq hd => ?_)
  · rw [show 2887-1=2886 by norm_num]
    reduce_mod_char
  · have e : 2887-1 = [2^1, 3^1, 13^1, 37^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2887-1)/2=1443 by norm_num]
      have h2 : (5:ZMod 2887)^1443 = ((2886:ℕ):ZMod 2887) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2887-1)/3=962 by norm_num]
      have h2 : (5:ZMod 2887)^962 = ((698:ℕ):ZMod 2887) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2887-1)/13=222 by norm_num]
      have h2 : (5:ZMod 2887)^222 = ((2370:ℕ):ZMod 2887) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime37).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2887-1)/37=78 by norm_num]
      have h2 : (5:ZMod 2887)^78 = ((1136:ℕ):ZMod 2887) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime4051 : Nat.Prime 4051 := by
  refine lucas_primality 4051 (10 : ZMod 4051) ?_ (fun q hq hd => ?_)
  · rw [show 4051-1=4050 by norm_num]
    reduce_mod_char
  · have e : 4051-1 = [2^1, 3^4, 5^2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4051-1)/2=2025 by norm_num]
      have h2 : (10:ZMod 4051)^2025 = ((4050:ℕ):ZMod 4051) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4051-1)/3=1350 by norm_num]
      have h2 : (10:ZMod 4051)^1350 = ((797:ℕ):ZMod 4051) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4051-1)/5=810 by norm_num]
      have h2 : (10:ZMod 4051)^810 = ((4019:ℕ):ZMod 4051) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime5153 : Nat.Prime 5153 := by
  refine lucas_primality 5153 (5 : ZMod 5153) ?_ (fun q hq hd => ?_)
  · rw [show 5153-1=5152 by norm_num]
    reduce_mod_char
  · have e : 5153-1 = [2^5, 7^1, 23^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5153-1)/2=2576 by norm_num]
      have h2 : (5:ZMod 5153)^2576 = ((5152:ℕ):ZMod 5153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5153-1)/7=736 by norm_num]
      have h2 : (5:ZMod 5153)^736 = ((3632:ℕ):ZMod 5153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime23).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5153-1)/23=224 by norm_num]
      have h2 : (5:ZMod 5153)^224 = ((3290:ℕ):ZMod 5153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime5419 : Nat.Prime 5419 := by
  refine lucas_primality 5419 (3 : ZMod 5419) ?_ (fun q hq hd => ?_)
  · rw [show 5419-1=5418 by norm_num]
    reduce_mod_char
  · have e : 5419-1 = [2^1, 3^2, 7^1, 43^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5419-1)/2=2709 by norm_num]
      have h2 : (3:ZMod 5419)^2709 = ((5418:ℕ):ZMod 5419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5419-1)/3=1806 by norm_num]
      have h2 : (3:ZMod 5419)^1806 = ((5291:ℕ):ZMod 5419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5419-1)/7=774 by norm_num]
      have h2 : (3:ZMod 5419)^774 = ((64:ℕ):ZMod 5419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime43).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5419-1)/43=126 by norm_num]
      have h2 : (3:ZMod 5419)^126 = ((4406:ℕ):ZMod 5419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime5581 : Nat.Prime 5581 := by
  refine lucas_primality 5581 (6 : ZMod 5581) ?_ (fun q hq hd => ?_)
  · rw [show 5581-1=5580 by norm_num]
    reduce_mod_char
  · have e : 5581-1 = [2^2, 3^2, 5^1, 31^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5581-1)/2=2790 by norm_num]
      have h2 : (6:ZMod 5581)^2790 = ((5580:ℕ):ZMod 5581) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5581-1)/3=1860 by norm_num]
      have h2 : (6:ZMod 5581)^1860 = ((2458:ℕ):ZMod 5581) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5581-1)/5=1116 by norm_num]
      have h2 : (6:ZMod 5581)^1116 = ((3771:ℕ):ZMod 5581) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime31).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5581-1)/31=180 by norm_num]
      have h2 : (6:ZMod 5581)^180 = ((359:ℕ):ZMod 5581) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime5801 : Nat.Prime 5801 := by
  refine lucas_primality 5801 (3 : ZMod 5801) ?_ (fun q hq hd => ?_)
  · rw [show 5801-1=5800 by norm_num]
    reduce_mod_char
  · have e : 5801-1 = [2^3, 5^2, 29^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5801-1)/2=2900 by norm_num]
      have h2 : (3:ZMod 5801)^2900 = ((5800:ℕ):ZMod 5801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5801-1)/5=1160 by norm_num]
      have h2 : (3:ZMod 5801)^1160 = ((5189:ℕ):ZMod 5801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime29).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5801-1)/29=200 by norm_num]
      have h2 : (3:ZMod 5801)^200 = ((4002:ℕ):ZMod 5801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime8191 : Nat.Prime 8191 := by
  refine lucas_primality 8191 (17 : ZMod 8191) ?_ (fun q hq hd => ?_)
  · rw [show 8191-1=8190 by norm_num]
    reduce_mod_char
  · have e : 8191-1 = [2^1, 3^2, 5^1, 7^1, 13^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8191-1)/2=4095 by norm_num]
      have h2 : (17:ZMod 8191)^4095 = ((8190:ℕ):ZMod 8191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8191-1)/3=2730 by norm_num]
      have h2 : (17:ZMod 8191)^2730 = ((8100:ℕ):ZMod 8191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8191-1)/5=1638 by norm_num]
      have h2 : (17:ZMod 8191)^1638 = ((3002:ℕ):ZMod 8191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8191-1)/7=1170 by norm_num]
      have h2 : (17:ZMod 8191)^1170 = ((3085:ℕ):ZMod 8191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8191-1)/13=630 by norm_num]
      have h2 : (17:ZMod 8191)^630 = ((8:ℕ):ZMod 8191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime8707 : Nat.Prime 8707 := by
  refine lucas_primality 8707 (5 : ZMod 8707) ?_ (fun q hq hd => ?_)
  · rw [show 8707-1=8706 by norm_num]
    reduce_mod_char
  · have e : 8707-1 = [2^1, 3^1, 1451^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8707-1)/2=4353 by norm_num]
      have h2 : (5:ZMod 8707)^4353 = ((8706:ℕ):ZMod 8707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8707-1)/3=2902 by norm_num]
      have h2 : (5:ZMod 8707)^2902 = ((6293:ℕ):ZMod 8707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1451).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8707-1)/1451=6 by norm_num]
      have h2 : (5:ZMod 8707)^6 = ((6918:ℕ):ZMod 8707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime9293 : Nat.Prime 9293 := by
  refine lucas_primality 9293 (2 : ZMod 9293) ?_ (fun q hq hd => ?_)
  · rw [show 9293-1=9292 by norm_num]
    reduce_mod_char
  · have e : 9293-1 = [2^2, 23^1, 101^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9293-1)/2=4646 by norm_num]
      have h2 : (2:ZMod 9293)^4646 = ((9292:ℕ):ZMod 9293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime23).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9293-1)/23=404 by norm_num]
      have h2 : (2:ZMod 9293)^404 = ((7448:ℕ):ZMod 9293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime101).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9293-1)/101=92 by norm_num]
      have h2 : (2:ZMod 9293)^92 = ((296:ℕ):ZMod 9293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime12239 : Nat.Prime 12239 := by
  refine lucas_primality 12239 (13 : ZMod 12239) ?_ (fun q hq hd => ?_)
  · rw [show 12239-1=12238 by norm_num]
    reduce_mod_char
  · have e : 12239-1 = [2^1, 29^1, 211^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239-1)/2=6119 by norm_num]
      have h2 : (13:ZMod 12239)^6119 = ((12238:ℕ):ZMod 12239) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime29).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239-1)/29=422 by norm_num]
      have h2 : (13:ZMod 12239)^422 = ((1032:ℕ):ZMod 12239) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime211).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239-1)/211=58 by norm_num]
      have h2 : (13:ZMod 12239)^58 = ((4238:ℕ):ZMod 12239) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime15271 : Nat.Prime 15271 := by
  refine lucas_primality 15271 (11 : ZMod 15271) ?_ (fun q hq hd => ?_)
  · rw [show 15271-1=15270 by norm_num]
    reduce_mod_char
  · have e : 15271-1 = [2^1, 3^1, 5^1, 509^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15271-1)/2=7635 by norm_num]
      have h2 : (11:ZMod 15271)^7635 = ((15270:ℕ):ZMod 15271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15271-1)/3=5090 by norm_num]
      have h2 : (11:ZMod 15271)^5090 = ((3029:ℕ):ZMod 15271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15271-1)/5=3054 by norm_num]
      have h2 : (11:ZMod 15271)^3054 = ((12294:ℕ):ZMod 15271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime509).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15271-1)/509=30 by norm_num]
      have h2 : (11:ZMod 15271)^30 = ((11725:ℕ):ZMod 15271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime17449 : Nat.Prime 17449 := by
  refine lucas_primality 17449 (14 : ZMod 17449) ?_ (fun q hq hd => ?_)
  · rw [show 17449-1=17448 by norm_num]
    reduce_mod_char
  · have e : 17449-1 = [2^3, 3^1, 727^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17449-1)/2=8724 by norm_num]
      have h2 : (14:ZMod 17449)^8724 = ((17448:ℕ):ZMod 17449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17449-1)/3=5816 by norm_num]
      have h2 : (14:ZMod 17449)^5816 = ((16645:ℕ):ZMod 17449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime727).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17449-1)/727=24 by norm_num]
      have h2 : (14:ZMod 17449)^24 = ((6599:ℕ):ZMod 17449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime17657 : Nat.Prime 17657 := by
  refine lucas_primality 17657 (3 : ZMod 17657) ?_ (fun q hq hd => ?_)
  · rw [show 17657-1=17656 by norm_num]
    reduce_mod_char
  · have e : 17657-1 = [2^3, 2207^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17657-1)/2=8828 by norm_num]
      have h2 : (3:ZMod 17657)^8828 = ((17656:ℕ):ZMod 17657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2207).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17657-1)/2207=8 by norm_num]
      have h2 : (3:ZMod 17657)^8 = ((6561:ℕ):ZMod 17657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime21803 : Nat.Prime 21803 := by
  refine lucas_primality 21803 (2 : ZMod 21803) ?_ (fun q hq hd => ?_)
  · rw [show 21803-1=21802 by norm_num]
    reduce_mod_char
  · have e : 21803-1 = [2^1, 11^1, 991^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21803-1)/2=10901 by norm_num]
      have h2 : (2:ZMod 21803)^10901 = ((21802:ℕ):ZMod 21803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21803-1)/11=1982 by norm_num]
      have h2 : (2:ZMod 21803)^1982 = ((1371:ℕ):ZMod 21803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime991).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21803-1)/991=22 by norm_num]
      have h2 : (2:ZMod 21803)^22 = ((8128:ℕ):ZMod 21803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime30841 : Nat.Prime 30841 := by
  refine lucas_primality 30841 (7 : ZMod 30841) ?_ (fun q hq hd => ?_)
  · rw [show 30841-1=30840 by norm_num]
    reduce_mod_char
  · have e : 30841-1 = [2^3, 3^1, 5^1, 257^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30841-1)/2=15420 by norm_num]
      have h2 : (7:ZMod 30841)^15420 = ((30840:ℕ):ZMod 30841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30841-1)/3=10280 by norm_num]
      have h2 : (7:ZMod 30841)^10280 = ((26060:ℕ):ZMod 30841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30841-1)/5=6168 by norm_num]
      have h2 : (7:ZMod 30841)^6168 = ((7392:ℕ):ZMod 30841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime257).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30841-1)/257=120 by norm_num]
      have h2 : (7:ZMod 30841)^120 = ((11139:ℕ):ZMod 30841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime37171 : Nat.Prime 37171 := by
  refine lucas_primality 37171 (3 : ZMod 37171) ?_ (fun q hq hd => ?_)
  · rw [show 37171-1=37170 by norm_num]
    reduce_mod_char
  · have e : 37171-1 = [2^1, 3^2, 5^1, 7^1, 59^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37171-1)/2=18585 by norm_num]
      have h2 : (3:ZMod 37171)^18585 = ((37170:ℕ):ZMod 37171) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37171-1)/3=12390 by norm_num]
      have h2 : (3:ZMod 37171)^12390 = ((29913:ℕ):ZMod 37171) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37171-1)/5=7434 by norm_num]
      have h2 : (3:ZMod 37171)^7434 = ((1580:ℕ):ZMod 37171) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37171-1)/7=5310 by norm_num]
      have h2 : (3:ZMod 37171)^5310 = ((1693:ℕ):ZMod 37171) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime59).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37171-1)/59=630 by norm_num]
      have h2 : (3:ZMod 37171)^630 = ((18767:ℕ):ZMod 37171) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime43691 : Nat.Prime 43691 := by
  refine lucas_primality 43691 (6 : ZMod 43691) ?_ (fun q hq hd => ?_)
  · rw [show 43691-1=43690 by norm_num]
    reduce_mod_char
  · have e : 43691-1 = [2^1, 5^1, 17^1, 257^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43691-1)/2=21845 by norm_num]
      have h2 : (6:ZMod 43691)^21845 = ((43690:ℕ):ZMod 43691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43691-1)/5=8738 by norm_num]
      have h2 : (6:ZMod 43691)^8738 = ((39106:ℕ):ZMod 43691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43691-1)/17=2570 by norm_num]
      have h2 : (6:ZMod 43691)^2570 = ((21845:ℕ):ZMod 43691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime257).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43691-1)/257=170 by norm_num]
      have h2 : (6:ZMod 43691)^170 = ((4157:ℕ):ZMod 43691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime61681 : Nat.Prime 61681 := by
  refine lucas_primality 61681 (29 : ZMod 61681) ?_ (fun q hq hd => ?_)
  · rw [show 61681-1=61680 by norm_num]
    reduce_mod_char
  · have e : 61681-1 = [2^4, 3^1, 5^1, 257^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61681-1)/2=30840 by norm_num]
      have h2 : (29:ZMod 61681)^30840 = ((61680:ℕ):ZMod 61681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61681-1)/3=20560 by norm_num]
      have h2 : (29:ZMod 61681)^20560 = ((19392:ℕ):ZMod 61681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61681-1)/5=12336 by norm_num]
      have h2 : (29:ZMod 61681)^12336 = ((256:ℕ):ZMod 61681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime257).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61681-1)/257=240 by norm_num]
      have h2 : (29:ZMod 61681)^240 = ((59205:ℕ):ZMod 61681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) ?_ (fun q hq hd => ?_)
  · rw [show 65537-1=65536 by norm_num]
    reduce_mod_char
  · have e : 65537-1 = [2^16].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
    subst h1
    rw [show (65537-1)/2=32768 by norm_num]
    have h2 : (3:ZMod 65537)^32768 = ((65536:ℕ):ZMod 65537) := by
      push_cast
      reduce_mod_char
    rw [h2]
    exact zmod_ne_one (by norm_num)
theorem prime75641 : Nat.Prime 75641 := by
  refine lucas_primality 75641 (3 : ZMod 75641) ?_ (fun q hq hd => ?_)
  · rw [show 75641-1=75640 by norm_num]
    reduce_mod_char
  · have e : 75641-1 = [2^3, 5^1, 31^1, 61^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75641-1)/2=37820 by norm_num]
      have h2 : (3:ZMod 75641)^37820 = ((75640:ℕ):ZMod 75641) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75641-1)/5=15128 by norm_num]
      have h2 : (3:ZMod 75641)^15128 = ((55808:ℕ):ZMod 75641) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime31).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75641-1)/31=2440 by norm_num]
      have h2 : (3:ZMod 75641)^2440 = ((50572:ℕ):ZMod 75641) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime61).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75641-1)/61=1240 by norm_num]
      have h2 : (3:ZMod 75641)^1240 = ((56325:ℕ):ZMod 75641) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime87211 : Nat.Prime 87211 := by
  refine lucas_primality 87211 (13 : ZMod 87211) ?_ (fun q hq hd => ?_)
  · rw [show 87211-1=87210 by norm_num]
    reduce_mod_char
  · have e : 87211-1 = [2^1, 3^3, 5^1, 17^1, 19^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (87211-1)/2=43605 by norm_num]
      have h2 : (13:ZMod 87211)^43605 = ((87210:ℕ):ZMod 87211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (87211-1)/3=29070 by norm_num]
      have h2 : (13:ZMod 87211)^29070 = ((511:ℕ):ZMod 87211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (87211-1)/5=17442 by norm_num]
      have h2 : (13:ZMod 87211)^17442 = ((51537:ℕ):ZMod 87211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (87211-1)/17=5130 by norm_num]
      have h2 : (13:ZMod 87211)^5130 = ((27518:ℕ):ZMod 87211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime19).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (87211-1)/19=4590 by norm_num]
      have h2 : (13:ZMod 87211)^4590 = ((10543:ℕ):ZMod 87211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime116131 : Nat.Prime 116131 := by
  refine lucas_primality 116131 (2 : ZMod 116131) ?_ (fun q hq hd => ?_)
  · rw [show 116131-1=116130 by norm_num]
    reduce_mod_char
  · have e : 116131-1 = [2^1, 3^1, 5^1, 7^2, 79^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116131-1)/2=58065 by norm_num]
      have h2 : (2:ZMod 116131)^58065 = ((116130:ℕ):ZMod 116131) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116131-1)/3=38710 by norm_num]
      have h2 : (2:ZMod 116131)^38710 = ((97612:ℕ):ZMod 116131) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116131-1)/5=23226 by norm_num]
      have h2 : (2:ZMod 116131)^23226 = ((107094:ℕ):ZMod 116131) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116131-1)/7=16590 by norm_num]
      have h2 : (2:ZMod 116131)^16590 = ((8814:ℕ):ZMod 116131) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime79).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116131-1)/79=1470 by norm_num]
      have h2 : (2:ZMod 116131)^1470 = ((107013:ℕ):ZMod 116131) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime174763 : Nat.Prime 174763 := by
  refine lucas_primality 174763 (17 : ZMod 174763) ?_ (fun q hq hd => ?_)
  · rw [show 174763-1=174762 by norm_num]
    reduce_mod_char
  · have e : 174763-1 = [2^1, 3^2, 7^1, 19^1, 73^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (174763-1)/2=87381 by norm_num]
      have h2 : (17:ZMod 174763)^87381 = ((174762:ℕ):ZMod 174763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (174763-1)/3=58254 by norm_num]
      have h2 : (17:ZMod 174763)^58254 = ((91079:ℕ):ZMod 174763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (174763-1)/7=24966 by norm_num]
      have h2 : (17:ZMod 174763)^24966 = ((101386:ℕ):ZMod 174763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime19).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (174763-1)/19=9198 by norm_num]
      have h2 : (17:ZMod 174763)^9198 = ((174755:ℕ):ZMod 174763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime73).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (174763-1)/73=2394 by norm_num]
      have h2 : (17:ZMod 174763)^2394 = ((119245:ℕ):ZMod 174763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime252283 : Nat.Prime 252283 := by
  refine lucas_primality 252283 (3 : ZMod 252283) ?_ (fun q hq hd => ?_)
  · rw [show 252283-1=252282 by norm_num]
    reduce_mod_char
  · have e : 252283-1 = [2^1, 3^1, 19^1, 2213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252283-1)/2=126141 by norm_num]
      have h2 : (3:ZMod 252283)^126141 = ((252282:ℕ):ZMod 252283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252283-1)/3=84094 by norm_num]
      have h2 : (3:ZMod 252283)^84094 = ((170550:ℕ):ZMod 252283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime19).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252283-1)/19=13278 by norm_num]
      have h2 : (3:ZMod 252283)^13278 = ((141525:ℕ):ZMod 252283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2213).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252283-1)/2213=114 by norm_num]
      have h2 : (3:ZMod 252283)^114 = ((150169:ℕ):ZMod 252283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime335021 : Nat.Prime 335021 := by
  refine lucas_primality 335021 (2 : ZMod 335021) ?_ (fun q hq hd => ?_)
  · rw [show 335021-1=335020 by norm_num]
    reduce_mod_char
  · have e : 335021-1 = [2^2, 5^1, 7^1, 2393^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (335021-1)/2=167510 by norm_num]
      have h2 : (2:ZMod 335021)^167510 = ((335020:ℕ):ZMod 335021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (335021-1)/5=67004 by norm_num]
      have h2 : (2:ZMod 335021)^67004 = ((272349:ℕ):ZMod 335021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (335021-1)/7=47860 by norm_num]
      have h2 : (2:ZMod 335021)^47860 = ((160448:ℕ):ZMod 335021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2393).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (335021-1)/2393=140 by norm_num]
      have h2 : (2:ZMod 335021)^140 = ((12944:ℕ):ZMod 335021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime858001 : Nat.Prime 858001 := by
  refine lucas_primality 858001 (17 : ZMod 858001) ?_ (fun q hq hd => ?_)
  · rw [show 858001-1=858000 by norm_num]
    reduce_mod_char
  · have e : 858001-1 = [2^4, 3^1, 5^3, 11^1, 13^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (858001-1)/2=429000 by norm_num]
      have h2 : (17:ZMod 858001)^429000 = ((858000:ℕ):ZMod 858001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (858001-1)/3=286000 by norm_num]
      have h2 : (17:ZMod 858001)^286000 = ((267272:ℕ):ZMod 858001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (858001-1)/5=171600 by norm_num]
      have h2 : (17:ZMod 858001)^171600 = ((421970:ℕ):ZMod 858001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (858001-1)/11=78000 by norm_num]
      have h2 : (17:ZMod 858001)^78000 = ((787891:ℕ):ZMod 858001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (858001-1)/13=66000 by norm_num]
      have h2 : (17:ZMod 858001)^66000 = ((479274:ℕ):ZMod 858001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2796203 : Nat.Prime 2796203 := by
  refine lucas_primality 2796203 (5 : ZMod 2796203) ?_ (fun q hq hd => ?_)
  · rw [show 2796203-1=2796202 by norm_num]
    reduce_mod_char
  · have e : 2796203-1 = [2^1, 23^1, 89^1, 683^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2796203-1)/2=1398101 by norm_num]
      have h2 : (5:ZMod 2796203)^1398101 = ((2796202:ℕ):ZMod 2796203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime23).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2796203-1)/23=121574 by norm_num]
      have h2 : (5:ZMod 2796203)^121574 = ((2796195:ℕ):ZMod 2796203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime89).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2796203-1)/89=31418 by norm_num]
      have h2 : (5:ZMod 2796203)^31418 = ((1573709:ℕ):ZMod 2796203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime683).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2796203-1)/683=4094 by norm_num]
      have h2 : (5:ZMod 2796203)^4094 = ((534988:ℕ):ZMod 2796203) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2991673 : Nat.Prime 2991673 := by
  refine lucas_primality 2991673 (7 : ZMod 2991673) ?_ (fun q hq hd => ?_)
  · rw [show 2991673-1=2991672 by norm_num]
    reduce_mod_char
  · have e : 2991673-1 = [2^3, 3^2, 37^1, 1123^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2991673-1)/2=1495836 by norm_num]
      have h2 : (7:ZMod 2991673)^1495836 = ((2991672:ℕ):ZMod 2991673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2991673-1)/3=997224 by norm_num]
      have h2 : (7:ZMod 2991673)^997224 = ((2620717:ℕ):ZMod 2991673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime37).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2991673-1)/37=80856 by norm_num]
      have h2 : (7:ZMod 2991673)^80856 = ((614716:ℕ):ZMod 2991673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1123).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2991673-1)/1123=2664 by norm_num]
      have h2 : (7:ZMod 2991673)^2664 = ((1324242:ℕ):ZMod 2991673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime3033169 : Nat.Prime 3033169 := by
  refine lucas_primality 3033169 (7 : ZMod 3033169) ?_ (fun q hq hd => ?_)
  · rw [show 3033169-1=3033168 by norm_num]
    reduce_mod_char
  · have e : 3033169-1 = [2^4, 3^1, 29^1, 2179^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3033169-1)/2=1516584 by norm_num]
      have h2 : (7:ZMod 3033169)^1516584 = ((3033168:ℕ):ZMod 3033169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3033169-1)/3=1011056 by norm_num]
      have h2 : (7:ZMod 3033169)^1011056 = ((1554651:ℕ):ZMod 3033169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime29).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3033169-1)/29=104592 by norm_num]
      have h2 : (7:ZMod 3033169)^104592 = ((4:ℕ):ZMod 3033169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2179).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3033169-1)/2179=1392 by norm_num]
      have h2 : (7:ZMod 3033169)^1392 = ((1511637:ℕ):ZMod 3033169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime3350209 : Nat.Prime 3350209 := by
  refine lucas_primality 3350209 (13 : ZMod 3350209) ?_ (fun q hq hd => ?_)
  · rw [show 3350209-1=3350208 by norm_num]
    reduce_mod_char
  · have e : 3350209-1 = [2^6, 3^1, 17449^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3350209-1)/2=1675104 by norm_num]
      have h2 : (13:ZMod 3350209)^1675104 = ((3350208:ℕ):ZMod 3350209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3350209-1)/3=1116736 by norm_num]
      have h2 : (13:ZMod 3350209)^1116736 = ((2566014:ℕ):ZMod 3350209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17449).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3350209-1)/17449=192 by norm_num]
      have h2 : (13:ZMod 3350209)^192 = ((2483110:ℕ):ZMod 3350209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime6700417 : Nat.Prime 6700417 := by
  refine lucas_primality 6700417 (5 : ZMod 6700417) ?_ (fun q hq hd => ?_)
  · rw [show 6700417-1=6700416 by norm_num]
    reduce_mod_char
  · have e : 6700417-1 = [2^7, 3^1, 17449^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417-1)/2=3350208 by norm_num]
      have h2 : (5:ZMod 6700417)^3350208 = ((6700416:ℕ):ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417-1)/3=2233472 by norm_num]
      have h2 : (5:ZMod 6700417)^2233472 = ((660974:ℕ):ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17449).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417-1)/17449=384 by norm_num]
      have h2 : (5:ZMod 6700417)^384 = ((1909498:ℕ):ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime10589741 : Nat.Prime 10589741 := by
  refine lucas_primality 10589741 (2 : ZMod 10589741) ?_ (fun q hq hd => ?_)
  · rw [show 10589741-1=10589740 by norm_num]
    reduce_mod_char
  · have e : 10589741-1 = [2^2, 5^1, 7^1, 75641^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10589741-1)/2=5294870 by norm_num]
      have h2 : (2:ZMod 10589741)^5294870 = ((10589740:ℕ):ZMod 10589741) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10589741-1)/5=2117948 by norm_num]
      have h2 : (2:ZMod 10589741)^2117948 = ((3033338:ℕ):ZMod 10589741) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10589741-1)/7=1512820 by norm_num]
      have h2 : (2:ZMod 10589741)^1512820 = ((6110396:ℕ):ZMod 10589741) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime75641).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10589741-1)/75641=140 by norm_num]
      have h2 : (2:ZMod 10589741)^140 = ((5207024:ℕ):ZMod 10589741) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime15790321 : Nat.Prime 15790321 := by
  refine lucas_primality 15790321 (19 : ZMod 15790321) ?_ (fun q hq hd => ?_)
  · rw [show 15790321-1=15790320 by norm_num]
    reduce_mod_char
  · have e : 15790321-1 = [2^4, 3^2, 5^1, 7^1, 13^1, 241^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/2=7895160 by norm_num]
      have h2 : (19:ZMod 15790321)^7895160 = ((15790320:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/3=5263440 by norm_num]
      have h2 : (19:ZMod 15790321)^5263440 = ((14592969:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/5=3158064 by norm_num]
      have h2 : (19:ZMod 15790321)^3158064 = ((3519670:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/7=2255760 by norm_num]
      have h2 : (19:ZMod 15790321)^2255760 = ((15790305:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/13=1214640 by norm_num]
      have h2 : (19:ZMod 15790321)^1214640 = ((10370675:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime241).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15790321-1)/241=65520 by norm_num]
      have h2 : (19:ZMod 15790321)^65520 = ((2608812:ℕ):ZMod 15790321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime22366891 : Nat.Prime 22366891 := by
  refine lucas_primality 22366891 (3 : ZMod 22366891) ?_ (fun q hq hd => ?_)
  · rw [show 22366891-1=22366890 by norm_num]
    reduce_mod_char
  · have e : 22366891-1 = [2^1, 3^2, 5^1, 7^1, 13^1, 2731^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/2=11183445 by norm_num]
      have h2 : (3:ZMod 22366891)^11183445 = ((22366890:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/3=7455630 by norm_num]
      have h2 : (3:ZMod 22366891)^7455630 = ((8191:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/5=4473378 by norm_num]
      have h2 : (3:ZMod 22366891)^4473378 = ((22157401:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/7=3195270 by norm_num]
      have h2 : (3:ZMod 22366891)^3195270 = ((13852865:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/13=1720530 by norm_num]
      have h2 : (3:ZMod 22366891)^1720530 = ((20269739:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2731).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22366891-1)/2731=8190 by norm_num]
      have h2 : (3:ZMod 22366891)^8190 = ((10132425:ℕ):ZMod 22366891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime25781083 : Nat.Prime 25781083 := by
  refine lucas_primality 25781083 (5 : ZMod 25781083) ?_ (fun q hq hd => ?_)
  · rw [show 25781083-1=25781082 by norm_num]
    reduce_mod_char
  · have e : 25781083-1 = [2^1, 3^1, 37^1, 116131^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25781083-1)/2=12890541 by norm_num]
      have h2 : (5:ZMod 25781083)^12890541 = ((25781082:ℕ):ZMod 25781083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25781083-1)/3=8593694 by norm_num]
      have h2 : (5:ZMod 25781083)^8593694 = ((5157975:ℕ):ZMod 25781083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime37).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25781083-1)/37=696786 by norm_num]
      have h2 : (5:ZMod 25781083)^696786 = ((1024:ℕ):ZMod 25781083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime116131).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25781083-1)/116131=222 by norm_num]
      have h2 : (5:ZMod 25781083)^222 = ((10221734:ℕ):ZMod 25781083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime67254877 : Nat.Prime 67254877 := by
  refine lucas_primality 67254877 (2 : ZMod 67254877) ?_ (fun q hq hd => ?_)
  · rw [show 67254877-1=67254876 by norm_num]
    reduce_mod_char
  · have e : 67254877-1 = [2^2, 3^2, 13^1, 131^1, 1097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877-1)/2=33627438 by norm_num]
      have h2 : (2:ZMod 67254877)^33627438 = ((67254876:ℕ):ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877-1)/3=22418292 by norm_num]
      have h2 : (2:ZMod 67254877)^22418292 = ((32183595:ℕ):ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877-1)/13=5173452 by norm_num]
      have h2 : (2:ZMod 67254877)^5173452 = ((19873645:ℕ):ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime131).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877-1)/131=513396 by norm_num]
      have h2 : (2:ZMod 67254877)^513396 = ((18959693:ℕ):ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1097).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877-1)/1097=61308 by norm_num]
      have h2 : (2:ZMod 67254877)^61308 = ((36918246:ℕ):ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime107367629 : Nat.Prime 107367629 := by
  refine lucas_primality 107367629 (3 : ZMod 107367629) ?_ (fun q hq hd => ?_)
  · rw [show 107367629-1=107367628 by norm_num]
    reduce_mod_char
  · have e : 107367629-1 = [2^2, 29^1, 113^1, 8191^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629-1)/2=53683814 by norm_num]
      have h2 : (3:ZMod 107367629)^53683814 = ((107367628:ℕ):ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime29).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629-1)/29=3702332 by norm_num]
      have h2 : (3:ZMod 107367629)^3702332 = ((105270605:ℕ):ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime113).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629-1)/113=950156 by norm_num]
      have h2 : (3:ZMod 107367629)^950156 = ((85379517:ℕ):ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime8191).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629-1)/8191=13108 by norm_num]
      have h2 : (3:ZMod 107367629)^13108 = ((97781882:ℕ):ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ (fun q hq hd => ?_)
  · rw [show 715827883-1=715827882 by norm_num]
    reduce_mod_char
  · have e : 715827883-1 = [2^1, 3^1, 7^1, 11^1, 31^1, 151^1, 331^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/2=357913941 by norm_num]
      have h2 : (5:ZMod 715827883)^357913941 = ((715827882:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/3=238609294 by norm_num]
      have h2 : (5:ZMod 715827883)^238609294 = ((151888732:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/7=102261126 by norm_num]
      have h2 : (5:ZMod 715827883)^102261126 = ((131416656:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/11=65075262 by norm_num]
      have h2 : (5:ZMod 715827883)^65075262 = ((423957234:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime31).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/31=23091222 by norm_num]
      have h2 : (5:ZMod 715827883)^23091222 = ((4096:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime151).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/151=4740582 by norm_num]
      have h2 : (5:ZMod 715827883)^4740582 = ((451339760:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime331).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883-1)/331=2162622 by norm_num]
      have h2 : (5:ZMod 715827883)^2162622 = ((446444286:ℕ):ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2139127681 : Nat.Prime 2139127681 := by
  refine lucas_primality 2139127681 (14 : ZMod 2139127681) ?_ (fun q hq hd => ?_)
  · rw [show 2139127681-1=2139127680 by norm_num]
    reduce_mod_char
  · have e : 2139127681-1 = [2^7, 3^1, 5^1, 17^1, 65537^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681-1)/2=1069563840 by norm_num]
      have h2 : (14:ZMod 2139127681)^1069563840 = ((2139127680:ℕ):ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681-1)/3=713042560 by norm_num]
      have h2 : (14:ZMod 2139127681)^713042560 = ((1280083319:ℕ):ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681-1)/5=427825536 by norm_num]
      have h2 : (14:ZMod 2139127681)^427825536 = ((1177214020:ℕ):ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681-1)/17=125831040 by norm_num]
      have h2 : (14:ZMod 2139127681)^125831040 = ((1566319278:ℕ):ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime65537).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681-1)/65537=32640 by norm_num]
      have h2 : (14:ZMod 2139127681)^32640 = ((574960972:ℕ):ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2931542417 : Nat.Prime 2931542417 := by
  refine lucas_primality 2931542417 (3 : ZMod 2931542417) ?_ (fun q hq hd => ?_)
  · rw [show 2931542417-1=2931542416 by norm_num]
    reduce_mod_char
  · have e : 2931542417-1 = [2^4, 11^1, 1913^1, 8707^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2931542417-1)/2=1465771208 by norm_num]
      have h2 : (3:ZMod 2931542417)^1465771208 = ((2931542416:ℕ):ZMod 2931542417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2931542417-1)/11=266503856 by norm_num]
      have h2 : (3:ZMod 2931542417)^266503856 = ((1363424879:ℕ):ZMod 2931542417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1913).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2931542417-1)/1913=1532432 by norm_num]
      have h2 : (3:ZMod 2931542417)^1532432 = ((1273031522:ℕ):ZMod 2931542417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime8707).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2931542417-1)/8707=336688 by norm_num]
      have h2 : (3:ZMod 2931542417)^336688 = ((1179572524:ℕ):ZMod 2931542417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime4278255361 : Nat.Prime 4278255361 := by
  refine lucas_primality 4278255361 (23 : ZMod 4278255361) ?_ (fun q hq hd => ?_)
  · rw [show 4278255361-1=4278255360 by norm_num]
    reduce_mod_char
  · have e : 4278255361-1 = [2^8, 3^1, 5^1, 17^1, 65537^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361-1)/2=2139127680 by norm_num]
      have h2 : (23:ZMod 4278255361)^2139127680 = ((4278255360:ℕ):ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361-1)/3=1426085120 by norm_num]
      have h2 : (23:ZMod 4278255361)^1426085120 = ((265752886:ℕ):ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361-1)/5=855651072 by norm_num]
      have h2 : (23:ZMod 4278255361)^855651072 = ((65536:ℕ):ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361-1)/17=251662080 by norm_num]
      have h2 : (23:ZMod 4278255361)^251662080 = ((2887654611:ℕ):ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime65537).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361-1)/65537=65280 by norm_num]
      have h2 : (23:ZMod 4278255361)^65280 = ((1936053211:ℕ):ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 (15 : ZMod 8831418697) ?_ (fun q hq hd => ?_)
  · rw [show 8831418697-1=8831418696 by norm_num]
    reduce_mod_char
  · have e : 8831418697-1 = [2^3, 3^2, 41^1, 2991673^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697-1)/2=4415709348 by norm_num]
      have h2 : (15:ZMod 8831418697)^4415709348 = ((8831418696:ℕ):ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697-1)/3=2943806232 by norm_num]
      have h2 : (15:ZMod 8831418697)^2943806232 = ((5431831338:ℕ):ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime41).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697-1)/41=215400456 by norm_num]
      have h2 : (15:ZMod 8831418697)^215400456 = ((8831287625:ℕ):ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2991673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697-1)/2991673=2952 by norm_num]
      have h2 : (15:ZMod 8831418697)^2952 = ((2310795530:ℕ):ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) ?_ (fun q hq hd => ?_)
  · rw [show 165768537521-1=165768537520 by norm_num]
    reduce_mod_char
  · have e : 165768537521-1 = [2^4, 5^1, 47^1, 2887^1, 15271^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521-1)/2=82884268760 by norm_num]
      have h2 : (3:ZMod 165768537521)^82884268760 = ((165768537520:ℕ):ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521-1)/5=33153707504 by norm_num]
      have h2 : (3:ZMod 165768537521)^33153707504 = ((68616265392:ℕ):ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime47).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521-1)/47=3526990160 by norm_num]
      have h2 : (3:ZMod 165768537521)^3526990160 = ((165734983089:ℕ):ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2887).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521-1)/2887=57418960 by norm_num]
      have h2 : (3:ZMod 165768537521)^57418960 = ((6910349427:ℕ):ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime15271).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521-1)/15271=10855120 by norm_num]
      have h2 : (3:ZMod 165768537521)^10855120 = ((78255376458:ℕ):ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime1275445943747 : Nat.Prime 1275445943747 := by
  refine lucas_primality 1275445943747 (2 : ZMod 1275445943747) ?_ (fun q hq hd => ?_)
  · rw [show 1275445943747-1=1275445943746 by norm_num]
    reduce_mod_char
  · have e : 1275445943747-1 = [2^1, 13^1, 227^1, 12239^1, 17657^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747-1)/2=637722971873 by norm_num]
      have h2 : (2:ZMod 1275445943747)^637722971873 = ((1275445943746:ℕ):ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747-1)/13=98111226442 by norm_num]
      have h2 : (2:ZMod 1275445943747)^98111226442 = ((315239952175:ℕ):ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime227).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747-1)/227=5618704598 by norm_num]
      have h2 : (2:ZMod 1275445943747)^5618704598 = ((537351048113:ℕ):ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime12239).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747-1)/12239=104211614 by norm_num]
      have h2 : (2:ZMod 1275445943747)^104211614 = ((804237427832:ℕ):ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime17657).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747-1)/17657=72234578 by norm_num]
      have h2 : (2:ZMod 1275445943747)^72234578 = ((1261028853167:ℕ):ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_primality 2932031007403 (3 : ZMod 2932031007403) ?_ (fun q hq hd => ?_)
  · rw [show 2932031007403-1=2932031007402 by norm_num]
    reduce_mod_char
  · have e : 2932031007403-1 = [2^1, 3^1, 7^2, 43^1, 127^1, 337^1, 5419^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/2=1466015503701 by norm_num]
      have h2 : (3:ZMod 2932031007403)^1466015503701 = ((2932031007402:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/3=977343669134 by norm_num]
      have h2 : (3:ZMod 2932031007403)^977343669134 = ((1616581872411:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/7=418861572486 by norm_num]
      have h2 : (3:ZMod 2932031007403)^418861572486 = ((622869028911:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime43).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/43=68186767614 by norm_num]
      have h2 : (3:ZMod 2932031007403)^68186767614 = ((2931494136491:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime127).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/127=23086858326 by norm_num]
      have h2 : (3:ZMod 2932031007403)^23086858326 = ((1610672779439:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime337).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/337=8700388746 by norm_num]
      have h2 : (3:ZMod 2932031007403)^8700388746 = ((1777987394008:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5419).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403-1)/5419=541064958 by norm_num]
      have h2 : (3:ZMod 2932031007403)^541064958 = ((2145654789947:ℕ):ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_primality 4363953127297 (5 : ZMod 4363953127297) ?_ (fun q hq hd => ?_)
  · rw [show 4363953127297-1=4363953127296 by norm_num]
    reduce_mod_char
  · have e : 4363953127297-1 = [2^7, 3^1, 7^2, 127^1, 337^1, 5419^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/2=2181976563648 by norm_num]
      have h2 : (5:ZMod 4363953127297)^2181976563648 = ((4363953127296:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/3=1454651042432 by norm_num]
      have h2 : (5:ZMod 4363953127297)^1454651042432 = ((3735730723197:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/7=623421875328 by norm_num]
      have h2 : (5:ZMod 4363953127297)^623421875328 = ((4329593388929:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime127).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/127=34361835648 by norm_num]
      have h2 : (5:ZMod 4363953127297)^34361835648 = ((741582913463:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime337).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/337=12949415808 by norm_num]
      have h2 : (5:ZMod 4363953127297)^12949415808 = ((551396850060:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5419).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297-1)/5419=805305984 by norm_num]
      have h2 : (5:ZMod 4363953127297)^805305984 = ((603965658536:ℕ):ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime28059810762433 : Nat.Prime 28059810762433 := by
  refine lucas_primality 28059810762433 (5 : ZMod 28059810762433) ?_ (fun q hq hd => ?_)
  · rw [show 28059810762433-1=28059810762432 by norm_num]
    reduce_mod_char
  · have e : 28059810762433-1 = [2^6, 3^1, 41^1, 53^1, 67254877^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433-1)/2=14029905381216 by norm_num]
      have h2 : (5:ZMod 28059810762433)^14029905381216 = ((28059810762432:ℕ):ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433-1)/3=9353270254144 by norm_num]
      have h2 : (5:ZMod 28059810762433)^9353270254144 = ((25962592041197:ℕ):ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime41).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433-1)/41=684385628352 by norm_num]
      have h2 : (5:ZMod 28059810762433)^684385628352 = ((2428815610770:ℕ):ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime53).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433-1)/53=529430391744 by norm_num]
      have h2 : (5:ZMod 28059810762433)^529430391744 = ((28059810762305:ℕ):ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime67254877).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433-1)/67254877=417216 by norm_num]
      have h2 : (5:ZMod 28059810762433)^417216 = ((27349741008203:ℕ):ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime768614336404564651 : Nat.Prime 768614336404564651 := by
  refine lucas_primality 768614336404564651 (3 : ZMod 768614336404564651) ?_ (fun q hq hd => ?_)
  · rw [show 768614336404564651-1=768614336404564650 by norm_num]
    reduce_mod_char
  · have e : 768614336404564651-1 = [2^1, 3^1, 5^2, 7^1, 11^1, 13^1, 31^1, 41^1, 61^1, 151^1, 331^1, 1321^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/2=384307168202282325 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^384307168202282325 = ((768614336404564650:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime3).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/3=256204778801521550 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^256204778801521550 = ((243065045915817725:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/5=153722867280912930 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^153722867280912930 = ((754529885435533861:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime7).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/7=109802048057794950 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^109802048057794950 = ((3782361620868430:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime11).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/11=69874030582233150 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^69874030582233150 = ((258177292182522579:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime13).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/13=59124179723428050 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^59124179723428050 = ((89030510150922805:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime31).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/31=24794010851760150 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^24794010851760150 = ((478446363355159889:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime41).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/41=18746691131818650 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^18746691131818650 = ((16212047901619696:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime61).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/61=12600235023025650 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^12600235023025650 = ((759607137149823659:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime151).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/151=5090161168242150 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^5090161168242150 = ((273041510166617890:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime331).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/331=2322097693065150 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^2322097693065150 = ((106391769181428972:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime1321).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (768614336404564651-1)/1321=581842798186650 by norm_num]
      have h2 : (3:ZMod 768614336404564651)^581842798186650 = ((348054768387184126:ℕ):ZMod 768614336404564651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
end OMA.FiveCopies
#print axioms OMA.FiveCopies.prime768614336404564651
