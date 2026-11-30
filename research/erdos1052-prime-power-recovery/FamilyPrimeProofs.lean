import FamilyPrimeList
import FivePrimes
namespace OMA.FamilyProfiles
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
private theorem prime21523361 : Nat.Prime 21523361 := by
  refine lucas_primality 21523361 (6 : ZMod 21523361) ?_ (fun q hq hd => ?_)
  · rw [show 21523361-1=21523360 by norm_num]
    reduce_mod_char
  · have e : 21523361-1 = [2^5, 5^1, 17^1, 41^1, 193^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq OMA.FiveCopies.prime2).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21523361-1)/2=10761680 by norm_num]
      have residue : (6:ZMod 21523361)^10761680 = ((21523360:ℕ):ZMod 21523361) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq OMA.FiveCopies.prime5).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21523361-1)/5=4304672 by norm_num]
      have residue : (6:ZMod 21523361)^4304672 = ((19301987:ℕ):ZMod 21523361) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq OMA.FiveCopies.prime17).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21523361-1)/17=1266080 by norm_num]
      have residue : (6:ZMod 21523361)^1266080 = ((21122002:ℕ):ZMod 21523361) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq OMA.FiveCopies.prime41).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21523361-1)/41=524960 by norm_num]
      have residue : (6:ZMod 21523361)^524960 = ((17891:ℕ):ZMod 21523361) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq OMA.FiveCopies.prime193).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21523361-1)/193=111520 by norm_num]
      have residue : (6:ZMod 21523361)^111520 = ((19356814:ℕ):ZMod 21523361) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact zmod_ne_one (by norm_num)
theorem listed_prime_sound {p : ℕ} (h : listedPrime p=true) : p.Prime := by
  have mem : p∈primeList := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  simp only [primeList,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OMA.FiveCopies.prime10589741
  · exact OMA.FiveCopies.prime15790321
  · exact prime21523361
  · exact OMA.FiveCopies.prime22366891
  · exact OMA.FiveCopies.prime25781083
  · exact OMA.FiveCopies.prime715827883
  · exact OMA.FiveCopies.prime2139127681
  · exact OMA.FiveCopies.prime2931542417
  · exact OMA.FiveCopies.prime4278255361
  · exact OMA.FiveCopies.prime8831418697
  · exact OMA.FiveCopies.prime165768537521
  · exact OMA.FiveCopies.prime2932031007403
end OMA.FamilyProfiles
#print axioms OMA.FamilyProfiles.listed_prime_sound
