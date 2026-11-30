import NightKiloPrimes

/-! An odd multiple of each listed exponent forces a repeated odd prime other than 3. -/
namespace OMA.KiloCounts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def Balance (m e : ℕ) (P : Finset ℕ) : Prop :=
  (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p
def Obstructs (d : ℕ) : Prop := ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
  Balance m e P → 1+3^d ∣ 1+3^e → False

theorem excludes_802 : Obstructs 802 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member182857 : 182857∈P := seed 182857 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 182857∣1+3^802).trans shift)
  exact square 13 (by norm_num) (by decide) (outside (by decide)) 182857 member182857 (by decide +kernel)

theorem excludes_809 : Obstructs 809 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member305803 : 305803∈P := seed 305803 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 305803∣1+3^809).trans shift)
  have member859 : 859∈P := child 859 (by norm_num) (by decide) (outside (by decide)) 305803 member305803 (by decide +kernel)
  have member89 : 89∈P := child 89 (by norm_num) (by decide) (outside (by decide)) 305803 member305803 (by decide +kernel)
  exact (by decide : 859≠89) (unique 5 (by norm_num) (by decide) (outside (by decide)) 859 member859 89 member89 (by decide +kernel) (by decide +kernel))

theorem excludes_818 : Obstructs 818 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1637 : 1637∈P := seed 1637 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1637∣1+3^818).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 1637 member1637 (by decide +kernel)
  exact (by decide : 13≠1637) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 1637 member1637 (by decide +kernel) (by decide +kernel))

theorem excludes_821 : Obstructs 821 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1787694661 : 1787694661∈P := seed 1787694661 pr_1787694661 (by decide) (outside (by decide)) ((by decide +kernel : 1787694661∣1+3^821).trans shift)
  have member68757487 : 68757487∈P := child 68757487 pr_68757487 (by decide) (outside (by decide)) 1787694661 member1787694661 (by decide +kernel)
  have member186841 : 186841∈P := child 186841 (by norm_num) (by decide) (outside (by decide)) 68757487 member68757487 (by decide +kernel)
  have member103 : 103∈P := child 103 (by norm_num) (by decide) (outside (by decide)) 186841 member186841 (by decide +kernel)
  exact (by decide : 103≠1787694661) (unique 13 (by norm_num) (by decide) (outside (by decide)) 103 member103 1787694661 member1787694661 (by decide +kernel) (by decide +kernel))

theorem excludes_823 : Obstructs 823 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5990268049 : 5990268049∈P := seed 5990268049 pr_5990268049 (by decide) (outside (by decide)) ((by decide +kernel : 5990268049∣1+3^823).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 5990268049 member5990268049 (by decide +kernel)

theorem excludes_829 : Obstructs 829 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member9949 : 9949∈P := seed 9949 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 9949∣1+3^829).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 9949 member9949 (by decide +kernel)

theorem excludes_838 : Obstructs 838 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member60337 : 60337∈P := seed 60337 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 60337∣1+3^838).trans shift)
  have member30169 : 30169∈P := child 30169 (by norm_num) (by decide) (outside (by decide)) 60337 member60337 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^838).trans shift) 30169 member30169 (by decide +kernel)

theorem excludes_839 : Obstructs 839 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member512582017 : 512582017∈P := seed 512582017 pr_512582017 (by decide) (outside (by decide)) ((by decide +kernel : 512582017∣1+3^839).trans shift)
  have member1109 : 1109∈P := child 1109 (by norm_num) (by decide) (outside (by decide)) 512582017 member512582017 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 512582017 member512582017 (by decide +kernel)
  exact (by decide : 1109≠29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1109 member1109 29 member29 (by decide +kernel) (by decide +kernel))

theorem excludes_842 : Obstructs 842 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member112511331655039793882136856493 : 112511331655039793882136856493∈P := seed 112511331655039793882136856493 pr_112511331655039793882136856493 (by decide) (outside (by decide)) ((by decide +kernel : 112511331655039793882136856493∣1+3^842).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 112511331655039793882136856493 member112511331655039793882136856493 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^842).trans shift) 19 member19 (by decide +kernel)

theorem excludes_844 : Obstructs 844 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member11910917294481528189013988185708193473 : 11910917294481528189013988185708193473∈P := seed 11910917294481528189013988185708193473 pr_11910917294481528189013988185708193473 (by decide) (outside (by decide)) ((by decide +kernel : 11910917294481528189013988185708193473∣1+3^844).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^844).trans shift)
  exact (by decide : 11910917294481528189013988185708193473≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 11910917294481528189013988185708193473 member11910917294481528189013988185708193473 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_853 : Obstructs 853 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member99938469872158492354510033237033246753 : 99938469872158492354510033237033246753∈P := seed 99938469872158492354510033237033246753 pr_99938469872158492354510033237033246753 (by decide) (outside (by decide)) ((by decide +kernel : 99938469872158492354510033237033246753∣1+3^853).trans shift)
  have member49969234936079246177255016618516623377 : 49969234936079246177255016618516623377∈P := child 49969234936079246177255016618516623377 pr_49969234936079246177255016618516623377 (by decide) (outside (by decide)) 99938469872158492354510033237033246753 member99938469872158492354510033237033246753 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 49969234936079246177255016618516623377 member49969234936079246177255016618516623377 (by decide +kernel)

theorem excludes_857 : Obstructs 857 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member77864943890864034301254882369931862721764026866840598708249 : 77864943890864034301254882369931862721764026866840598708249∈P := seed 77864943890864034301254882369931862721764026866840598708249 pr_77864943890864034301254882369931862721764026866840598708249 (by decide) (outside (by decide)) ((by decide +kernel : 77864943890864034301254882369931862721764026866840598708249∣1+3^857).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 77864943890864034301254882369931862721764026866840598708249 member77864943890864034301254882369931862721764026866840598708249 (by decide +kernel)

theorem excludes_859 : Obstructs 859 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member254267437 : 254267437∈P := seed 254267437 pr_254267437 (by decide) (outside (by decide)) ((by decide +kernel : 254267437∣1+3^859).trans shift)
  have member733 : 733∈P := child 733 (by norm_num) (by decide) (outside (by decide)) 254267437 member254267437 (by decide +kernel)
  have member367 : 367∈P := child 367 (by norm_num) (by decide) (outside (by decide)) 733 member733 (by decide +kernel)
  exact (by decide : 367≠254267437) (unique 23 (by norm_num) (by decide) (outside (by decide)) 367 member367 254267437 member254267437 (by decide +kernel) (by decide +kernel))

theorem excludes_862 : Obstructs 862 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member10875319561 : 10875319561∈P := seed 10875319561 pr_10875319561 (by decide) (outside (by decide)) ((by decide +kernel : 10875319561∣1+3^862).trans shift)
  have member1399 : 1399∈P := child 1399 (by norm_num) (by decide) (outside (by decide)) 10875319561 member10875319561 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1399 member1399 (by decide +kernel)

theorem excludes_863 : Obstructs 863 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5179 : 5179∈P := seed 5179 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5179∣1+3^863).trans shift)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 5179 member5179 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact (by decide : 19≠5179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 5179 member5179 (by decide +kernel) (by decide +kernel))

theorem excludes_866 : Obstructs 866 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1733 : 1733∈P := seed 1733 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1733∣1+3^866).trans shift)
  exact square 17 (by norm_num) (by decide) (outside (by decide)) 1733 member1733 (by decide +kernel)

theorem excludes_878 : Obstructs 878 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member162811001027713798229 : 162811001027713798229∈P := seed 162811001027713798229 pr_162811001027713798229 (by decide) (outside (by decide)) ((by decide +kernel : 162811001027713798229∣1+3^878).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^878).trans shift) 162811001027713798229 member162811001027713798229 (by decide +kernel)

theorem excludes_881 : Obstructs 881 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member121579 : 121579∈P := seed 121579 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 121579∣1+3^881).trans shift)
  have member6079 : 6079∈P := child 6079 (by norm_num) (by decide) (outside (by decide)) 121579 member121579 (by decide +kernel)
  exact (by decide : 6079≠121579) (unique 5 (by norm_num) (by decide) (outside (by decide)) 6079 member6079 121579 member121579 (by decide +kernel) (by decide +kernel))

theorem excludes_883 : Obstructs 883 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member498013 : 498013∈P := seed 498013 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 498013∣1+3^883).trans shift)
  have member22637 : 22637∈P := child 22637 (by norm_num) (by decide) (outside (by decide)) 498013 member498013 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 22637 member22637 (by decide +kernel)

theorem excludes_886 : Obstructs 886 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member435913 : 435913∈P := seed 435913 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 435913∣1+3^886).trans shift)
  have member12821 : 12821∈P := child 12821 (by norm_num) (by decide) (outside (by decide)) 435913 member435913 (by decide +kernel)
  have member2137 : 2137∈P := child 2137 (by norm_num) (by decide) (outside (by decide)) 12821 member12821 (by decide +kernel)
  have member1069 : 1069∈P := child 1069 (by norm_num) (by decide) (outside (by decide)) 2137 member2137 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^886).trans shift) 1069 member1069 (by decide +kernel)

theorem excludes_887 : Obstructs 887 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5323 : 5323∈P := seed 5323 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5323∣1+3^887).trans shift)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 5323 member5323 (by decide +kernel)

theorem excludes_892 : Obstructs 892 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member31721710753 : 31721710753∈P := seed 31721710753 pr_31721710753 (by decide) (outside (by decide)) ((by decide +kernel : 31721710753∣1+3^892).trans shift)
  have member15860855377 : 15860855377∈P := child 15860855377 pr_15860855377 (by decide) (outside (by decide)) 31721710753 member31721710753 (by decide +kernel)
  have member259733 : 259733∈P := child 259733 (by norm_num) (by decide) (outside (by decide)) 15860855377 member15860855377 (by decide +kernel)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 259733 member259733 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 (by decide +kernel)
  exact (by decide : 37≠15860855377) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 15860855377 member15860855377 (by decide +kernel) (by decide +kernel))

theorem excludes_898 : Obstructs 898 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member353813 : 353813∈P := seed 353813 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 353813∣1+3^898).trans shift)
  have member109 : 109∈P := child 109 (by norm_num) (by decide) (outside (by decide)) 353813 member353813 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^898).trans shift) 109 member109 (by decide +kernel)

theorem excludes_907 : Obstructs 907 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member100377691 : 100377691∈P := seed 100377691 pr_100377691 (by decide) (outside (by decide)) ((by decide +kernel : 100377691∣1+3^907).trans shift)
  have member25094423 : 25094423∈P := child 25094423 pr_25094423 (by decide) (outside (by decide)) 100377691 member100377691 (by decide +kernel)
  exact square 61 (by norm_num) (by decide) (outside (by decide)) 25094423 member25094423 (by decide +kernel)

theorem excludes_908 : Obstructs 908 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7465501948118706854066491869052409 : 7465501948118706854066491869052409∈P := seed 7465501948118706854066491869052409 pr_7465501948118706854066491869052409 (by decide) (outside (by decide)) ((by decide +kernel : 7465501948118706854066491869052409∣1+3^908).trans shift)
  have member23609 : 23609∈P := seed 23609 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 23609∣1+3^908).trans shift)
  exact (by decide : 7465501948118706854066491869052409≠23609) (unique 5 (by norm_num) (by decide) (outside (by decide)) 7465501948118706854066491869052409 member7465501948118706854066491869052409 23609 member23609 (by decide +kernel) (by decide +kernel))

theorem excludes_911 : Obstructs 911 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member32797 : 32797∈P := seed 32797 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 32797∣1+3^911).trans shift)
  exact square 23 (by norm_num) (by decide) (outside (by decide)) 32797 member32797 (by decide +kernel)

theorem excludes_916 : Obstructs 916 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member108089 : 108089∈P := seed 108089 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 108089∣1+3^916).trans shift)
  have member1201 : 1201∈P := child 1201 (by norm_num) (by decide) (outside (by decide)) 108089 member108089 (by decide +kernel)
  have member601 : 601∈P := child 601 (by norm_num) (by decide) (outside (by decide)) 1201 member1201 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^916).trans shift)
  exact (by decide : 601≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 601 member601 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_919 : Obstructs 919 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1003549 : 1003549∈P := seed 1003549 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1003549∣1+3^919).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1003549 member1003549 (by decide +kernel)

theorem excludes_922 : Obstructs 922 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member9221 : 9221∈P := seed 9221 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 9221∣1+3^922).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 9221 member9221 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^922).trans shift) 29 member29 (by decide +kernel)

theorem excludes_926 : Obstructs 926 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member649320461 : 649320461∈P := seed 649320461 pr_649320461 (by decide) (outside (by decide)) ((by decide +kernel : 649320461∣1+3^926).trans shift)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 649320461 member649320461 (by decide +kernel)

theorem excludes_929 : Obstructs 929 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2137413706128446325775080043858046917 : 2137413706128446325775080043858046917∈P := seed 2137413706128446325775080043858046917 pr_2137413706128446325775080043858046917 (by decide) (outside (by decide)) ((by decide +kernel : 2137413706128446325775080043858046917∣1+3^929).trans shift)
  have member241 : 241∈P := child 241 (by norm_num) (by decide) (outside (by decide)) 2137413706128446325775080043858046917 member2137413706128446325775080043858046917 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 member241 (by decide +kernel)

theorem excludes_932 : Obstructs 932 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member359753 : 359753∈P := seed 359753 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 359753∣1+3^932).trans shift)
  have member3527 : 3527∈P := child 3527 (by norm_num) (by decide) (outside (by decide)) 359753 member359753 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 3527 member3527 (by decide +kernel)

theorem excludes_934 : Obstructs 934 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member9341 : 9341∈P := seed 9341 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 9341∣1+3^934).trans shift)
  have member173 : 173∈P := child 173 (by norm_num) (by decide) (outside (by decide)) 9341 member9341 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 173 member173 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^934).trans shift) 29 member29 (by decide +kernel)

theorem excludes_937 : Obstructs 937 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5623 : 5623∈P := seed 5623 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5623∣1+3^937).trans shift)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 5623 member5623 (by decide +kernel)
  exact (by decide : 37≠5623) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 5623 member5623 (by decide +kernel) (by decide +kernel))

theorem excludes_941 : Obstructs 941 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member14160592749608169310105968617929382962471 : 14160592749608169310105968617929382962471∈P := seed 14160592749608169310105968617929382962471 pr_14160592749608169310105968617929382962471 (by decide) (outside (by decide)) ((by decide +kernel : 14160592749608169310105968617929382962471∣1+3^941).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 14160592749608169310105968617929382962471 member14160592749608169310105968617929382962471 (by decide +kernel)
  exact (by decide : 13≠14160592749608169310105968617929382962471) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 14160592749608169310105968617929382962471 member14160592749608169310105968617929382962471 (by decide +kernel) (by decide +kernel))

theorem excludes_947 : Obstructs 947 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member101261676940429 : 101261676940429∈P := seed 101261676940429 pr_101261676940429 (by decide) (outside (by decide)) ((by decide +kernel : 101261676940429∣1+3^947).trans shift)
  have member149 : 149∈P := child 149 (by norm_num) (by decide) (outside (by decide)) 101261676940429 member101261676940429 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 member149 (by decide +kernel)

theorem excludes_956 : Obstructs 956 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1913 : 1913∈P := seed 1913 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1913∣1+3^956).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 1913 member1913 (by decide +kernel)
  have member152623520554541809 : 152623520554541809∈P := seed 152623520554541809 pr_152623520554541809 (by decide) (outside (by decide)) ((by decide +kernel : 152623520554541809∣1+3^956).trans shift)
  exact (by decide : 29≠152623520554541809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 member29 152623520554541809 member152623520554541809 (by decide +kernel) (by decide +kernel))

theorem excludes_958 : Obstructs 958 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6677261 : 6677261∈P := seed 6677261 pr_6677261 (by decide) (outside (by decide)) ((by decide +kernel : 6677261∣1+3^958).trans shift)
  have member123653 : 123653∈P := child 123653 (by norm_num) (by decide) (outside (by decide)) 6677261 member6677261 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 123653 member123653 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^958).trans shift) 19 member19 (by decide +kernel)

theorem excludes_964 : Obstructs 964 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member20323049 : 20323049∈P := seed 20323049 pr_20323049 (by decide) (outside (by decide)) ((by decide +kernel : 20323049∣1+3^964).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 20323049 member20323049 (by decide +kernel)

theorem excludes_967 : Obstructs 967 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member133447 : 133447∈P := seed 133447 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 133447∣1+3^967).trans shift)
  have member2383 : 2383∈P := child 2383 (by norm_num) (by decide) (outside (by decide)) 133447 member133447 (by decide +kernel)
  have member149 : 149∈P := child 149 (by norm_num) (by decide) (outside (by decide)) 2383 member2383 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 member149 (by decide +kernel)

theorem excludes_971 : Obstructs 971 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member13265451714546481 : 13265451714546481∈P := seed 13265451714546481 pr_13265451714546481 (by decide) (outside (by decide)) ((by decide +kernel : 13265451714546481∣1+3^971).trans shift)
  have member17486154857 : 17486154857∈P := child 17486154857 pr_17486154857 (by decide) (outside (by decide)) 13265451714546481 member13265451714546481 (by decide +kernel)
  have member416873 : 416873∈P := child 416873 (by norm_num) (by decide) (outside (by decide)) 17486154857 member17486154857 (by decide +kernel)
  have member67 : 67∈P := child 67 (by norm_num) (by decide) (outside (by decide)) 416873 member416873 (by decide +kernel)
  exact (by decide : 67≠416873) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 member67 416873 member416873 (by decide +kernel) (by decide +kernel))

theorem excludes_974 : Obstructs 974 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1949 : 1949∈P := seed 1949 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1949∣1+3^974).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1949 member1949 (by decide +kernel)

theorem excludes_977 : Obstructs 977 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member580339 : 580339∈P := seed 580339 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 580339∣1+3^977).trans shift)
  have member29017 : 29017∈P := child 29017 (by norm_num) (by decide) (outside (by decide)) 580339 member580339 (by decide +kernel)
  have member1319 : 1319∈P := child 1319 (by norm_num) (by decide) (outside (by decide)) 29017 member29017 (by decide +kernel)
  exact (by decide : 1319≠580339) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1319 member1319 580339 member580339 (by decide +kernel) (by decide +kernel))

theorem excludes_982 : Obstructs 982 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member24175997754313 : 24175997754313∈P := seed 24175997754313 pr_24175997754313 (by decide) (outside (by decide)) ((by decide +kernel : 24175997754313∣1+3^982).trans shift)
  have member1726856982451 : 1726856982451∈P := child 1726856982451 pr_1726856982451 (by decide) (outside (by decide)) 24175997754313 member24175997754313 (by decide +kernel)
  exact (by decide : 1726856982451≠24175997754313) (unique 7 (by norm_num) (by decide) (outside (by decide)) 1726856982451 member1726856982451 24175997754313 member24175997754313 (by decide +kernel) (by decide +kernel))

theorem excludes_991 : Obstructs 991 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7518505459159 : 7518505459159∈P := seed 7518505459159 pr_7518505459159 (by decide) (outside (by decide)) ((by decide +kernel : 7518505459159∣1+3^991).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 7518505459159 member7518505459159 (by decide +kernel)
  exact (by decide : 19≠7518505459159) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 7518505459159 member7518505459159 (by decide +kernel) (by decide +kernel))

theorem excludes_997 : Obstructs 997 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member13902169 : 13902169∈P := seed 13902169 pr_13902169 (by decide) (outside (by decide)) ((by decide +kernel : 13902169∣1+3^997).trans shift)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 13902169 member13902169 (by decide +kernel)
  exact (by decide : 59≠13902169) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 member59 13902169 member13902169 (by decide +kernel) (by decide +kernel))

theorem excludes_998 : Obstructs 998 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1997 : 1997∈P := seed 1997 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1997∣1+3^998).trans shift)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 1997 member1997 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^998).trans shift) 19 member19 (by decide +kernel)

def excluded : List ℕ := [802,809,818,821,823,829,838,839,842,844,853,857,859,862,863,866,878,881,883,886,887,892,898,907,908,911,916,919,922,926,929,932,934,937,941,947,956,958,964,967,971,974,977,982,991,997,998]

theorem table_sound {d : ℕ} (member : d∈excluded) : Obstructs d := by
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_802
  · exact excludes_809
  · exact excludes_818
  · exact excludes_821
  · exact excludes_823
  · exact excludes_829
  · exact excludes_838
  · exact excludes_839
  · exact excludes_842
  · exact excludes_844
  · exact excludes_853
  · exact excludes_857
  · exact excludes_859
  · exact excludes_862
  · exact excludes_863
  · exact excludes_866
  · exact excludes_878
  · exact excludes_881
  · exact excludes_883
  · exact excludes_886
  · exact excludes_887
  · exact excludes_892
  · exact excludes_898
  · exact excludes_907
  · exact excludes_908
  · exact excludes_911
  · exact excludes_916
  · exact excludes_919
  · exact excludes_922
  · exact excludes_926
  · exact excludes_929
  · exact excludes_932
  · exact excludes_934
  · exact excludes_937
  · exact excludes_941
  · exact excludes_947
  · exact excludes_956
  · exact excludes_958
  · exact excludes_964
  · exact excludes_967
  · exact excludes_971
  · exact excludes_974
  · exact excludes_977
  · exact excludes_982
  · exact excludes_991
  · exact excludes_997
  · exact excludes_998

end OMA.KiloCounts
#print axioms OMA.KiloCounts.table_sound
