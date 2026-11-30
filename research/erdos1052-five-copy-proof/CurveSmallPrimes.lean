import NightCurveSound
namespace OMA.CurveCounts
set_option maxRecDepth 30000
set_option maxHeartbeats 6500000
private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq)
theorem pr_2056247 : Nat.Prime 2056247 := by
  refine lucas_primality 2056247 (5 : ZMod 2056247) ?_ (fun q hq hd => ?_)
  · rw [show 2056247-1=2056246 by norm_num]
    reduce_mod_char
  · have e : 2056247-1 = [2^1, 23^1, 44701^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2056247-1)/2=1028123 by norm_num]
      have value : (5:ZMod 2056247)^1028123=((2056246:ℕ):ZMod 2056247) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2056247-1)/23=89402 by norm_num]
      have value : (5:ZMod 2056247)^89402=((1253868:ℕ):ZMod 2056247) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2056247-1)/44701=46 by norm_num]
      have value : (5:ZMod 2056247)^46=((20745:ℕ):ZMod 2056247) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_37408771 : Nat.Prime 37408771 := by
  refine lucas_primality 37408771 (2 : ZMod 37408771) ?_ (fun q hq hd => ?_)
  · rw [show 37408771-1=37408770 by norm_num]
    reduce_mod_char
  · have e : 37408771-1 = [2^1, 3^3, 5^1, 7^1, 19793^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37408771-1)/2=18704385 by norm_num]
      have value : (2:ZMod 37408771)^18704385=((37408770:ℕ):ZMod 37408771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37408771-1)/3=12469590 by norm_num]
      have value : (2:ZMod 37408771)^12469590=((221962:ℕ):ZMod 37408771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37408771-1)/5=7481754 by norm_num]
      have value : (2:ZMod 37408771)^7481754=((34959236:ℕ):ZMod 37408771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37408771-1)/7=5344110 by norm_num]
      have value : (2:ZMod 37408771)^5344110=((24396899:ℕ):ZMod 37408771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (37408771-1)/19793=1890 by norm_num]
      have value : (2:ZMod 37408771)^1890=((18720176:ℕ):ZMod 37408771) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_648668089141 : Nat.Prime 648668089141 := by
  refine lucas_primality 648668089141 (10 : ZMod 648668089141) ?_ (fun q hq hd => ?_)
  · rw [show 648668089141-1=648668089140 by norm_num]
    reduce_mod_char
  · have e : 648668089141-1 = [2^2, 3^1, 5^1, 17^2, 37408771^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (648668089141-1)/2=324334044570 by norm_num]
      have value : (10:ZMod 648668089141)^324334044570=((648668089140:ℕ):ZMod 648668089141) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (648668089141-1)/3=216222696380 by norm_num]
      have value : (10:ZMod 648668089141)^216222696380=((583957947912:ℕ):ZMod 648668089141) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (648668089141-1)/5=129733617828 by norm_num]
      have value : (10:ZMod 648668089141)^129733617828=((161592688097:ℕ):ZMod 648668089141) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (648668089141-1)/17=38156946420 by norm_num]
      have value : (10:ZMod 648668089141)^38156946420=((461675118801:ℕ):ZMod 648668089141) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_37408771).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (648668089141-1)/37408771=17340 by norm_num]
      have value : (10:ZMod 648668089141)^17340=((380113963852:ℕ):ZMod 648668089141) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_2656410885379681 : Nat.Prime 2656410885379681 := by
  refine lucas_primality 2656410885379681 (7 : ZMod 2656410885379681) ?_ (fun q hq hd => ?_)
  · rw [show 2656410885379681-1=2656410885379680 by norm_num]
    reduce_mod_char
  · have e : 2656410885379681-1 = [2^5, 3^1, 5^1, 11^2, 13^1, 29^1, 59^1, 2056247^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/2=1328205442689840 by norm_num]
      have value : (7:ZMod 2656410885379681)^1328205442689840=((2656410885379680:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/3=885470295126560 by norm_num]
      have value : (7:ZMod 2656410885379681)^885470295126560=((1059034700530903:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/5=531282177075936 by norm_num]
      have value : (7:ZMod 2656410885379681)^531282177075936=((2602259985965915:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/11=241491898670880 by norm_num]
      have value : (7:ZMod 2656410885379681)^241491898670880=((2429351430497856:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/13=204339298875360 by norm_num]
      have value : (7:ZMod 2656410885379681)^204339298875360=((2256941223678439:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/29=91600375357920 by norm_num]
      have value : (7:ZMod 2656410885379681)^91600375357920=((1475823214459135:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/59=45023913311520 by norm_num]
      have value : (7:ZMod 2656410885379681)^45023913311520=((1924358479316946:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2056247).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2656410885379681-1)/2056247=1291873440 by norm_num]
      have value : (7:ZMod 2656410885379681)^1291873440=((1851613193573832:ℕ):ZMod 2656410885379681) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4657436880032381 : Nat.Prime 4657436880032381 := by
  refine lucas_primality 4657436880032381 (2 : ZMod 4657436880032381) ?_ (fun q hq hd => ?_)
  · rw [show 4657436880032381-1=4657436880032380 by norm_num]
    reduce_mod_char
  · have e : 4657436880032381-1 = [2^2, 5^1, 359^1, 648668089141^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4657436880032381-1)/2=2328718440016190 by norm_num]
      have value : (2:ZMod 4657436880032381)^2328718440016190=((4657436880032380:ℕ):ZMod 4657436880032381) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4657436880032381-1)/5=931487376006476 by norm_num]
      have value : (2:ZMod 4657436880032381)^931487376006476=((567678347457946:ℕ):ZMod 4657436880032381) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4657436880032381-1)/359=12973361782820 by norm_num]
      have value : (2:ZMod 4657436880032381)^12973361782820=((566355449983818:ℕ):ZMod 4657436880032381) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_648668089141).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4657436880032381-1)/648668089141=7180 by norm_num]
      have value : (2:ZMod 4657436880032381)^7180=((475277981012241:ℕ):ZMod 4657436880032381) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_5047180682221393901 : Nat.Prime 5047180682221393901 := by
  refine lucas_primality 5047180682221393901 (2 : ZMod 5047180682221393901) ?_ (fun q hq hd => ?_)
  · rw [show 5047180682221393901-1=5047180682221393900 by norm_num]
    reduce_mod_char
  · have e : 5047180682221393901-1 = [2^2, 5^2, 19^1, 2656410885379681^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5047180682221393901-1)/2=2523590341110696950 by norm_num]
      have value : (2:ZMod 5047180682221393901)^2523590341110696950=((5047180682221393900:ℕ):ZMod 5047180682221393901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5047180682221393901-1)/5=1009436136444278780 by norm_num]
      have value : (2:ZMod 5047180682221393901)^1009436136444278780=((276712769849543437:ℕ):ZMod 5047180682221393901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5047180682221393901-1)/19=265641088537968100 by norm_num]
      have value : (2:ZMod 5047180682221393901)^265641088537968100=((742366571505935167:ℕ):ZMod 5047180682221393901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2656410885379681).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5047180682221393901-1)/2656410885379681=1900 by norm_num]
      have value : (2:ZMod 5047180682221393901)^1900=((3546629663353754822:ℕ):ZMod 5047180682221393901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
end OMA.CurveCounts
#print axioms OMA.CurveCounts.pr_5047180682221393901
#print axioms OMA.CurveCounts.pr_4657436880032381
