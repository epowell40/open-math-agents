import NightCurveSound
namespace OMA.CurveCounts
set_option maxRecDepth 30000
set_option maxHeartbeats 6500000
private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq)

theorem pr_9946901 : Nat.Prime 9946901 := by
  refine lucas_primality 9946901 (2 : ZMod 9946901) ?_ (fun q hq hd => ?_)
  · rw [show 9946901-1=9946900 by norm_num]
    reduce_mod_char
  · have e : 9946901-1 = [2^2, 5^2, 99469^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9946901-1)/2=4973450 by norm_num]
      have value : (2:ZMod 9946901)^4973450=((9946900:ℕ):ZMod 9946901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9946901-1)/5=1989380 by norm_num]
      have value : (2:ZMod 9946901)^1989380=((8311771:ℕ):ZMod 9946901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9946901-1)/99469=100 by norm_num]
      have value : (2:ZMod 9946901)^100=((1046711:ℕ):ZMod 9946901) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_13013921 : Nat.Prime 13013921 := by
  refine lucas_primality 13013921 (3 : ZMod 13013921) ?_ (fun q hq hd => ?_)
  · rw [show 13013921-1=13013920 by norm_num]
    reduce_mod_char
  · have e : 13013921-1 = [2^5, 5^1, 163^1, 499^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13013921-1)/2=6506960 by norm_num]
      have value : (3:ZMod 13013921)^6506960=((13013920:ℕ):ZMod 13013921) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13013921-1)/5=2602784 by norm_num]
      have value : (3:ZMod 13013921)^2602784=((1862964:ℕ):ZMod 13013921) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13013921-1)/163=79840 by norm_num]
      have value : (3:ZMod 13013921)^79840=((2426468:ℕ):ZMod 13013921) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13013921-1)/499=26080 by norm_num]
      have value : (3:ZMod 13013921)^26080=((3113827:ℕ):ZMod 13013921) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_954902497 : Nat.Prime 954902497 := by
  refine lucas_primality 954902497 (11 : ZMod 954902497) ?_ (fun q hq hd => ?_)
  · rw [show 954902497-1=954902496 by norm_num]
    reduce_mod_char
  · have e : 954902497-1 = [2^5, 3^1, 9946901^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (954902497-1)/2=477451248 by norm_num]
      have value : (11:ZMod 954902497)^477451248=((954902496:ℕ):ZMod 954902497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (954902497-1)/3=318300832 by norm_num]
      have value : (11:ZMod 954902497)^318300832=((227364151:ℕ):ZMod 954902497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_9946901).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (954902497-1)/9946901=96 by norm_num]
      have value : (11:ZMod 954902497)^96=((392337601:ℕ):ZMod 954902497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_828716610763 : Nat.Prime 828716610763 := by
  refine lucas_primality 828716610763 (2 : ZMod 828716610763) ?_ (fun q hq hd => ?_)
  · rw [show 828716610763-1=828716610762 by norm_num]
    reduce_mod_char
  · have e : 828716610763-1 = [2^1, 3^3, 24733^1, 620491^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (828716610763-1)/2=414358305381 by norm_num]
      have value : (2:ZMod 828716610763)^414358305381=((828716610762:ℕ):ZMod 828716610763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (828716610763-1)/3=276238870254 by norm_num]
      have value : (2:ZMod 828716610763)^276238870254=((396591869555:ℕ):ZMod 828716610763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (828716610763-1)/24733=33506514 by norm_num]
      have value : (2:ZMod 828716610763)^33506514=((537514048013:ℕ):ZMod 828716610763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (828716610763-1)/620491=1335582 by norm_num]
      have value : (2:ZMod 828716610763)^1335582=((652890989132:ℕ):ZMod 828716610763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_4496129760049591 : Nat.Prime 4496129760049591 := by
  refine lucas_primality 4496129760049591 (11 : ZMod 4496129760049591) ?_ (fun q hq hd => ?_)
  · rw [show 4496129760049591-1=4496129760049590 by norm_num]
    reduce_mod_char
  · have e : 4496129760049591-1 = [2^1, 3^1, 5^1, 13^1, 12073^1, 954902497^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/2=2248064880024795 by norm_num]
      have value : (11:ZMod 4496129760049591)^2248064880024795=((4496129760049590:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/3=1498709920016530 by norm_num]
      have value : (11:ZMod 4496129760049591)^1498709920016530=((358070810186525:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/5=899225952009918 by norm_num]
      have value : (11:ZMod 4496129760049591)^899225952009918=((369454997447653:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/13=345856135388430 by norm_num]
      have value : (11:ZMod 4496129760049591)^345856135388430=((1105908145368160:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/12073=372411973830 by norm_num]
      have value : (11:ZMod 4496129760049591)^372411973830=((1708405178882284:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_954902497).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4496129760049591-1)/954902497=4708470 by norm_num]
      have value : (11:ZMod 4496129760049591)^4708470=((531225858694874:ℕ):ZMod 4496129760049591) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
theorem pr_59979242621958763 : Nat.Prime 59979242621958763 := by
  refine lucas_primality 59979242621958763 (2 : ZMod 59979242621958763) ?_ (fun q hq hd => ?_)
  · rw [show 59979242621958763-1=59979242621958762 by norm_num]
    reduce_mod_char
  · have e : 59979242621958763-1 = [2^1, 3^1, 31^1, 4871^1, 5087^1, 13013921^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/2=29989621310979381 by norm_num]
      have value : (2:ZMod 59979242621958763)^29989621310979381=((59979242621958762:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/3=19993080873986254 by norm_num]
      have value : (2:ZMod 59979242621958763)^19993080873986254=((31020350573378918:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/31=1934814278127702 by norm_num]
      have value : (2:ZMod 59979242621958763)^1934814278127702=((2649371524433150:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/4871=12313537799622 by norm_num]
      have value : (2:ZMod 59979242621958763)^12313537799622=((57141741308278766:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/5087=11790690509526 by norm_num]
      have value : (2:ZMod 59979242621958763)^11790690509526=((48856042145919416:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_13013921).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (59979242621958763-1)/13013921=4608852522 by norm_num]
      have value : (2:ZMod 59979242621958763)^4608852522=((3811737329840555:ℕ):ZMod 59979242621958763) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
end OMA.CurveCounts
#print axioms OMA.CurveCounts.pr_828716610763
#print axioms OMA.CurveCounts.pr_4496129760049591
#print axioms OMA.CurveCounts.pr_59979242621958763
