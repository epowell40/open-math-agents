import NightDoublePrimes
import NightKiloArithmetic

namespace OMA.DoubleCounts
open OMA.KiloCounts (Obstructs)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
theorem excludes_1004 : Obstructs 1004 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member27965417 : 27965417∈P := seed 27965417 pr_27965417 (by decide) (outside (by decide)) ((by decide +kernel : 27965417∣1+3^1004).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 27965417 member27965417 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1004).trans shift)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1006 : Obstructs 1006 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2955629 : 2955629∈P := seed 2955629 pr_2955629 (by decide) (outside (by decide)) ((by decide +kernel : 2955629∣1+3^1006).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1006).trans shift) 2955629 member2955629 (by decide +kernel)

theorem excludes_1013 : Obstructs 1013 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6079 : 6079∈P := seed 6079 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 6079∣1+3^1013).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 6079 member6079 (by decide +kernel)
  exact (by decide : 19≠6079) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 6079 member6079 (by decide +kernel) (by decide +kernel))

theorem excludes_1018 : Obstructs 1018 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member100344347549 : 100344347549∈P := seed 100344347549 pr_100344347549 (by decide) (outside (by decide)) ((by decide +kernel : 100344347549∣1+3^1018).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 100344347549 member100344347549 (by decide +kernel)

theorem excludes_1019 : Obstructs 1019 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member21900349 : 21900349∈P := seed 21900349 pr_21900349 (by decide) (outside (by decide)) ((by decide +kernel : 21900349∣1+3^1019).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 21900349 member21900349 (by decide +kernel)

theorem excludes_1021 : Obstructs 1021 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member29680471 : 29680471∈P := seed 29680471 pr_29680471 (by decide) (outside (by decide)) ((by decide +kernel : 29680471∣1+3^1021).trans shift)
  have member15923 : 15923∈P := child 15923 (by norm_num) (by decide) (outside (by decide)) 29680471 member29680471 (by decide +kernel)
  have member1327 : 1327∈P := child 1327 (by norm_num) (by decide) (outside (by decide)) 15923 member15923 (by decide +kernel)
  have member83 : 83∈P := child 83 (by norm_num) (by decide) (outside (by decide)) 1327 member1327 (by decide +kernel)
  have member233 : 233∈P := child 233 (by norm_num) (by decide) (outside (by decide)) 29680471 member29680471 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 233 member233 (by decide +kernel)
  exact (by decide : 83≠13) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 member83 13 member13 (by decide +kernel) (by decide +kernel))

theorem excludes_1024 : Obstructs 1024 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member59393 : 59393∈P := seed 59393 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 59393∣1+3^1024).trans shift)
  have member521 : 521∈P := child 521 (by norm_num) (by decide) (outside (by decide)) 59393 member59393 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 521 member521 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 59393 member59393 (by decide +kernel)
  exact (by decide : 29≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 member29 19 member19 (by decide +kernel) (by decide +kernel))

theorem excludes_1028 : Obstructs 1028 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member518113 : 518113∈P := seed 518113 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 518113∣1+3^1028).trans shift)
  have member8933 : 8933∈P := child 8933 (by norm_num) (by decide) (outside (by decide)) 518113 member518113 (by decide +kernel)
  have member1489 : 1489∈P := child 1489 (by norm_num) (by decide) (outside (by decide)) 8933 member8933 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 518113 member518113 (by decide +kernel)
  exact (by decide : 1489≠29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1489 member1489 29 member29 (by decide +kernel) (by decide +kernel))

theorem excludes_1031 : Obstructs 1031 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4345168537466551 : 4345168537466551∈P := seed 4345168537466551 pr_4345168537466551 (by decide) (outside (by decide)) ((by decide +kernel : 4345168537466551∣1+3^1031).trans shift)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 4345168537466551 member4345168537466551 (by decide +kernel)
  exact (by decide : 73≠4345168537466551) (unique 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 4345168537466551 member4345168537466551 (by decide +kernel) (by decide +kernel))

theorem excludes_1033 : Obstructs 1033 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member278111906819689 : 278111906819689∈P := seed 278111906819689 pr_278111906819689 (by decide) (outside (by decide)) ((by decide +kernel : 278111906819689∣1+3^1033).trans shift)
  have member1635952393057 : 1635952393057∈P := child 1635952393057 pr_1635952393057 (by decide) (outside (by decide)) 278111906819689 member278111906819689 (by decide +kernel)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 1635952393057 member1635952393057 (by decide +kernel)
  exact (by decide : 59≠278111906819689) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 member59 278111906819689 member278111906819689 (by decide +kernel) (by decide +kernel))

theorem excludes_1039 : Obstructs 1039 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member451434024459734287 : 451434024459734287∈P := seed 451434024459734287 pr_451434024459734287 (by decide) (outside (by decide)) ((by decide +kernel : 451434024459734287∣1+3^1039).trans shift)
  have member212140049088221 : 212140049088221∈P := child 212140049088221 pr_212140049088221 (by decide) (outside (by decide)) 451434024459734287 member451434024459734287 (by decide +kernel)
  have member11785558282679 : 11785558282679∈P := child 11785558282679 pr_11785558282679 (by decide) (outside (by decide)) 212140049088221 member212140049088221 (by decide +kernel)
  exact (by decide : 11785558282679≠451434024459734287) (unique 7 (by norm_num) (by decide) (outside (by decide)) 11785558282679 member11785558282679 451434024459734287 member451434024459734287 (by decide +kernel) (by decide +kernel))

theorem excludes_1042 : Obstructs 1042 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member9425664721994083170070495369 : 9425664721994083170070495369∈P := seed 9425664721994083170070495369 pr_9425664721994083170070495369 (by decide) (outside (by decide)) ((by decide +kernel : 9425664721994083170070495369∣1+3^1042).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1042).trans shift) 9425664721994083170070495369 member9425664721994083170070495369 (by decide +kernel)

theorem excludes_1046 : Obstructs 1046 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member37657 : 37657∈P := seed 37657 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 37657∣1+3^1046).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37657 member37657 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1046).trans shift) 19 member19 (by decide +kernel)

theorem excludes_1049 : Obstructs 1049 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member8352139 : 8352139∈P := seed 8352139 pr_8352139 (by decide) (outside (by decide)) ((by decide +kernel : 8352139∣1+3^1049).trans shift)
  have member179 : 179∈P := child 179 (by norm_num) (by decide) (outside (by decide)) 8352139 member8352139 (by decide +kernel)
  exact (by decide : 179≠8352139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 179 member179 8352139 member8352139 (by decide +kernel) (by decide +kernel))

theorem excludes_1051 : Obstructs 1051 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member806442811 : 806442811∈P := seed 806442811 pr_806442811 (by decide) (outside (by decide)) ((by decide +kernel : 806442811∣1+3^1051).trans shift)
  have member131 : 131∈P := child 131 (by norm_num) (by decide) (outside (by decide)) 806442811 member806442811 (by decide +kernel)
  have member43 : 43∈P := child 43 (by norm_num) (by decide) (outside (by decide)) 806442811 member806442811 (by decide +kernel)
  exact (by decide : 131≠43) (unique 11 (by norm_num) (by decide) (outside (by decide)) 131 member131 43 member43 (by decide +kernel) (by decide +kernel))

theorem excludes_1052 : Obstructs 1052 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member27547673 : 27547673∈P := seed 27547673 pr_27547673 (by decide) (outside (by decide)) ((by decide +kernel : 27547673∣1+3^1052).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1052).trans shift)
  exact (by decide : 27547673≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 27547673 member27547673 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1061 : Obstructs 1061 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member827581 : 827581∈P := seed 827581 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 827581∣1+3^1061).trans shift)
  have member59113 : 59113∈P := child 59113 (by norm_num) (by decide) (outside (by decide)) 827581 member827581 (by decide +kernel)
  have member2687 : 2687∈P := child 2687 (by norm_num) (by decide) (outside (by decide)) 59113 member59113 (by decide +kernel)
  exact (by decide : 2687≠827581) (unique 7 (by norm_num) (by decide) (outside (by decide)) 2687 member2687 827581 member827581 (by decide +kernel) (by decide +kernel))

theorem excludes_1069 : Obstructs 1069 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member96211 : 96211∈P := seed 96211 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 96211∣1+3^1069).trans shift)
  have member359 : 359∈P := child 359 (by norm_num) (by decide) (outside (by decide)) 96211 member96211 (by decide +kernel)
  have member11878729 : 11878729∈P := seed 11878729 pr_11878729 (by decide) (outside (by decide)) ((by decide +kernel : 11878729∣1+3^1069).trans shift)
  exact (by decide : 359≠11878729) (unique 5 (by norm_num) (by decide) (outside (by decide)) 359 member359 11878729 member11878729 (by decide +kernel) (by decide +kernel))

theorem excludes_1076 : Obstructs 1076 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member90631481 : 90631481∈P := seed 90631481 pr_90631481 (by decide) (outside (by decide)) ((by decide +kernel : 90631481∣1+3^1076).trans shift)
  have member13033 : 13033∈P := child 13033 (by norm_num) (by decide) (outside (by decide)) 90631481 member90631481 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 13033 member13033 (by decide +kernel)

theorem excludes_1077 : Obstructs 1077 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member318793 : 318793∈P := seed 318793 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 318793∣1+3^1077).trans shift)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 318793 member318793 (by decide +kernel)

theorem excludes_1082 : Obstructs 1082 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member131164871075947060375997 : 131164871075947060375997∈P := seed 131164871075947060375997 pr_131164871075947060375997 (by decide) (outside (by decide)) ((by decide +kernel : 131164871075947060375997∣1+3^1082).trans shift)
  exact square 13 (by norm_num) (by decide) (outside (by decide)) 131164871075947060375997 member131164871075947060375997 (by decide +kernel)

theorem excludes_1084 : Obstructs 1084 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member153929 : 153929∈P := seed 153929 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 153929∣1+3^1084).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1084).trans shift)
  exact (by decide : 153929≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 153929 member153929 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1087 : Obstructs 1087 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member304586922121 : 304586922121∈P := seed 304586922121 pr_304586922121 (by decide) (outside (by decide)) ((by decide +kernel : 304586922121∣1+3^1087).trans shift)
  have member607 : 607∈P := child 607 (by norm_num) (by decide) (outside (by decide)) 304586922121 member304586922121 (by decide +kernel)
  exact (by decide : 607≠304586922121) (unique 19 (by norm_num) (by decide) (outside (by decide)) 607 member607 304586922121 member304586922121 (by decide +kernel) (by decide +kernel))

theorem excludes_1091 : Obstructs 1091 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member473457692973532185395563485086713 : 473457692973532185395563485086713∈P := seed 473457692973532185395563485086713 pr_473457692973532185395563485086713 (by decide) (outside (by decide)) ((by decide +kernel : 473457692973532185395563485086713∣1+3^1091).trans shift)
  have member31194391 : 31194391∈P := child 31194391 pr_31194391 (by decide) (outside (by decide)) 473457692973532185395563485086713 member473457692973532185395563485086713 (by decide +kernel)
  have member3899299 : 3899299∈P := child 3899299 pr_3899299 (by decide) (outside (by decide)) 31194391 member31194391 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 3899299 member3899299 (by decide +kernel)

theorem excludes_1093 : Obstructs 1093 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member21107625882240663397 : 21107625882240663397∈P := seed 21107625882240663397 pr_21107625882240663397 (by decide) (outside (by decide)) ((by decide +kernel : 21107625882240663397∣1+3^1093).trans shift)
  have member21145067 : 21145067∈P := child 21145067 pr_21145067 (by decide) (outside (by decide)) 21107625882240663397 member21107625882240663397 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 21145067 member21145067 (by decide +kernel)

theorem excludes_1103 : Obstructs 1103 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member30118519 : 30118519∈P := seed 30118519 pr_30118519 (by decide) (outside (by decide)) ((by decide +kernel : 30118519∣1+3^1103).trans shift)
  have member139 : 139∈P := child 139 (by norm_num) (by decide) (outside (by decide)) 30118519 member30118519 (by decide +kernel)
  exact (by decide : 139≠30118519) (unique 5 (by norm_num) (by decide) (outside (by decide)) 139 member139 30118519 member30118519 (by decide +kernel) (by decide +kernel))

theorem excludes_1108 : Obstructs 1108 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1555633 : 1555633∈P := seed 1555633 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1555633∣1+3^1108).trans shift)
  have member777817 : 777817∈P := child 777817 (by norm_num) (by decide) (outside (by decide)) 1555633 member1555633 (by decide +kernel)
  have member22877 : 22877∈P := child 22877 (by norm_num) (by decide) (outside (by decide)) 777817 member777817 (by decide +kernel)
  exact mixed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1108).trans shift) 22877 member22877 (by decide +kernel)

theorem excludes_1109 : Obstructs 1109 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1641889897357 : 1641889897357∈P := seed 1641889897357 pr_1641889897357 (by decide) (outside (by decide)) ((by decide +kernel : 1641889897357∣1+3^1109).trans shift)
  have member72673 : 72673∈P := child 72673 (by norm_num) (by decide) (outside (by decide)) 1641889897357 member1641889897357 (by decide +kernel)
  have member179 : 179∈P := child 179 (by norm_num) (by decide) (outside (by decide)) 72673 member72673 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 72673 member72673 (by decide +kernel)
  exact (by decide : 179≠29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 179 member179 29 member29 (by decide +kernel) (by decide +kernel))

theorem excludes_1114 : Obstructs 1114 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member86102831261 : 86102831261∈P := seed 86102831261 pr_86102831261 (by decide) (outside (by decide)) ((by decide +kernel : 86102831261∣1+3^1114).trans shift)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 86102831261 member86102831261 (by decide +kernel)

theorem excludes_1117 : Obstructs 1117 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member56181324541 : 56181324541∈P := seed 56181324541 pr_56181324541 (by decide) (outside (by decide)) ((by decide +kernel : 56181324541∣1+3^1117).trans shift)
  have member4049 : 4049∈P := child 4049 (by norm_num) (by decide) (outside (by decide)) 56181324541 member56181324541 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 4049 member4049 (by decide +kernel)

theorem excludes_1123 : Obstructs 1123 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member44834653 : 44834653∈P := seed 44834653 pr_44834653 (by decide) (outside (by decide)) ((by decide +kernel : 44834653∣1+3^1123).trans shift)
  exact square 71 (by norm_num) (by decide) (outside (by decide)) 44834653 member44834653 (by decide +kernel)

theorem excludes_1124 : Obstructs 1124 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member276214678002708474605252460569 : 276214678002708474605252460569∈P := seed 276214678002708474605252460569 pr_276214678002708474605252460569 (by decide) (outside (by decide)) ((by decide +kernel : 276214678002708474605252460569∣1+3^1124).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 276214678002708474605252460569 member276214678002708474605252460569 (by decide +kernel)
  exact (by decide : 19≠276214678002708474605252460569) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 276214678002708474605252460569 member276214678002708474605252460569 (by decide +kernel) (by decide +kernel))

theorem excludes_1126 : Obstructs 1126 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1045210488629 : 1045210488629∈P := seed 1045210488629 pr_1045210488629 (by decide) (outside (by decide)) ((by decide +kernel : 1045210488629∣1+3^1126).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1126).trans shift) 1045210488629 member1045210488629 (by decide +kernel)

theorem excludes_1129 : Obstructs 1129 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member223543 : 223543∈P := seed 223543 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 223543∣1+3^1129).trans shift)
  have member27943 : 27943∈P := child 27943 (by norm_num) (by decide) (outside (by decide)) 223543 member223543 (by decide +kernel)
  have member499 : 499∈P := child 499 (by norm_num) (by decide) (outside (by decide)) 27943 member27943 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 499 member499 (by decide +kernel)

theorem excludes_1138 : Obstructs 1138 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2688552313 : 2688552313∈P := seed 2688552313 pr_2688552313 (by decide) (outside (by decide)) ((by decide +kernel : 2688552313∣1+3^1138).trans shift)
  have member87251 : 87251∈P := child 87251 (by norm_num) (by decide) (outside (by decide)) 2688552313 member2688552313 (by decide +kernel)
  have member661 : 661∈P := child 661 (by norm_num) (by decide) (outside (by decide)) 87251 member87251 (by decide +kernel)
  have member331 : 331∈P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 member661 (by decide +kernel)
  have member83 : 83∈P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 member331 (by decide +kernel)
  exact (by decide : 83≠2688552313) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 member83 2688552313 member2688552313 (by decide +kernel) (by decide +kernel))

theorem excludes_1142 : Obstructs 1142 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member716472870601 : 716472870601∈P := seed 716472870601 pr_716472870601 (by decide) (outside (by decide)) ((by decide +kernel : 716472870601∣1+3^1142).trans shift)
  have member4990547 : 4990547∈P := child 4990547 pr_4990547 (by decide) (outside (by decide)) 716472870601 member716472870601 (by decide +kernel)
  have member415879 : 415879∈P := child 415879 (by norm_num) (by decide) (outside (by decide)) 4990547 member4990547 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1142).trans shift) 415879 member415879 (by decide +kernel)

theorem excludes_1151 : Obstructs 1151 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member883969 : 883969∈P := seed 883969 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 883969∣1+3^1151).trans shift)
  have member88397 : 88397∈P := child 88397 (by norm_num) (by decide) (outside (by decide)) 883969 member883969 (by decide +kernel)
  have member1637 : 1637∈P := child 1637 (by norm_num) (by decide) (outside (by decide)) 88397 member88397 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 1637 member1637 (by decide +kernel)
  exact (by decide : 13≠1637) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 1637 member1637 (by decide +kernel) (by decide +kernel))

theorem excludes_1154 : Obstructs 1154 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2309 : 2309∈P := seed 2309 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2309∣1+3^1154).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1154).trans shift) 2309 member2309 (by decide +kernel)

theorem excludes_1163 : Obstructs 1163 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member19356973 : 19356973∈P := seed 19356973 pr_19356973 (by decide) (outside (by decide)) ((by decide +kernel : 19356973∣1+3^1163).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 19356973 member19356973 (by decide +kernel)
  exact (by decide : 13≠19356973) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 19356973 member19356973 (by decide +kernel) (by decide +kernel))

theorem excludes_1171 : Obstructs 1171 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7027 : 7027∈P := seed 7027 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 7027∣1+3^1171).trans shift)
  have member251 : 251∈P := child 251 (by norm_num) (by decide) (outside (by decide)) 7027 member7027 (by decide +kernel)
  exact (by decide : 251≠7027) (unique 7 (by norm_num) (by decide) (outside (by decide)) 251 member251 7027 member7027 (by decide +kernel) (by decide +kernel))

theorem excludes_1174 : Obstructs 1174 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2232731563709 : 2232731563709∈P := seed 2232731563709 pr_2232731563709 (by decide) (outside (by decide)) ((by decide +kernel : 2232731563709∣1+3^1174).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1174).trans shift) 2232731563709 member2232731563709 (by decide +kernel)

theorem excludes_1181 : Obstructs 1181 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1697011549927 : 1697011549927∈P := seed 1697011549927 pr_1697011549927 (by decide) (outside (by decide)) ((by decide +kernel : 1697011549927∣1+3^1181).trans shift)
  have member3958543 : 3958543∈P := child 3958543 pr_3958543 (by decide) (outside (by decide)) 1697011549927 member1697011549927 (by decide +kernel)
  have member247409 : 247409∈P := child 247409 (by norm_num) (by decide) (outside (by decide)) 3958543 member3958543 (by decide +kernel)
  have member2749 : 2749∈P := child 2749 (by norm_num) (by decide) (outside (by decide)) 247409 member247409 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 2749 member2749 (by decide +kernel)

theorem excludes_1186 : Obstructs 1186 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6161787097 : 6161787097∈P := seed 6161787097 pr_6161787097 (by decide) (outside (by decide)) ((by decide +kernel : 6161787097∣1+3^1186).trans shift)
  have member3611833 : 3611833∈P := child 3611833 pr_3611833 (by decide) (outside (by decide)) 6161787097 member6161787097 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 3611833 member3611833 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1186).trans shift) 29 member29 (by decide +kernel)

theorem excludes_1187 : Obstructs 1187 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6428896180932322631868319 : 6428896180932322631868319∈P := seed 6428896180932322631868319 pr_6428896180932322631868319 (by decide) (outside (by decide)) ((by decide +kernel : 6428896180932322631868319∣1+3^1187).trans shift)
  have member241 : 241∈P := child 241 (by norm_num) (by decide) (outside (by decide)) 6428896180932322631868319 member6428896180932322631868319 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 member241 (by decide +kernel)

theorem excludes_1193 : Obstructs 1193 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member26713657 : 26713657∈P := seed 26713657 pr_26713657 (by decide) (outside (by decide)) ((by decide +kernel : 26713657∣1+3^1193).trans shift)
  have member702991 : 702991∈P := child 702991 (by norm_num) (by decide) (outside (by decide)) 26713657 member26713657 (by decide +kernel)
  have member829 : 829∈P := child 829 (by norm_num) (by decide) (outside (by decide)) 702991 member702991 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 26713657 member26713657 (by decide +kernel)
  exact (by decide : 829≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 829 member829 19 member19 (by decide +kernel) (by decide +kernel))

theorem excludes_1198 : Obstructs 1198 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member494431373 : 494431373∈P := seed 494431373 pr_494431373 (by decide) (outside (by decide)) ((by decide +kernel : 494431373∣1+3^1198).trans shift)
  have member1237 : 1237∈P := child 1237 (by norm_num) (by decide) (outside (by decide)) 494431373 member494431373 (by decide +kernel)
  have member619 : 619∈P := child 619 (by norm_num) (by decide) (outside (by decide)) 1237 member1237 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1198).trans shift) 619 member619 (by decide +kernel)

theorem excludes_1201 : Obstructs 1201 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member104241997 : 104241997∈P := seed 104241997 pr_104241997 (by decide) (outside (by decide)) ((by decide +kernel : 104241997∣1+3^1201).trans shift)
  have member7445857 : 7445857∈P := child 7445857 pr_7445857 (by decide) (outside (by decide)) 104241997 member104241997 (by decide +kernel)
  exact (by decide : 7445857≠104241997) (unique 7 (by norm_num) (by decide) (outside (by decide)) 7445857 member7445857 104241997 member104241997 (by decide +kernel) (by decide +kernel))

theorem excludes_1202 : Obstructs 1202 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member461569 : 461569∈P := seed 461569 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 461569∣1+3^1202).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1202).trans shift) 461569 member461569 (by decide +kernel)

theorem excludes_1213 : Obstructs 1213 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member38345380261 : 38345380261∈P := seed 38345380261 pr_38345380261 (by decide) (outside (by decide)) ((by decide +kernel : 38345380261∣1+3^1213).trans shift)
  have member13901 : 13901∈P := child 13901 (by norm_num) (by decide) (outside (by decide)) 38345380261 member38345380261 (by decide +kernel)
  exact (by decide : 13901≠38345380261) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13901 member13901 38345380261 member38345380261 (by decide +kernel) (by decide +kernel))

theorem excludes_1214 : Obstructs 1214 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1346364828577 : 1346364828577∈P := seed 1346364828577 pr_1346364828577 (by decide) (outside (by decide)) ((by decide +kernel : 1346364828577∣1+3^1214).trans shift)
  have member8822027 : 8822027∈P := child 8822027 pr_8822027 (by decide) (outside (by decide)) 1346364828577 member1346364828577 (by decide +kernel)
  have member735169 : 735169∈P := child 735169 (by norm_num) (by decide) (outside (by decide)) 8822027 member8822027 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1214).trans shift) 735169 member735169 (by decide +kernel)

theorem excludes_1217 : Obstructs 1217 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1752481 : 1752481∈P := seed 1752481 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1752481∣1+3^1217).trans shift)
  have member3491 : 3491∈P := child 3491 (by norm_num) (by decide) (outside (by decide)) 1752481 member1752481 (by decide +kernel)
  have member97 : 97∈P := child 97 (by norm_num) (by decide) (outside (by decide)) 3491 member3491 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 member97 (by decide +kernel)

theorem excludes_1226 : Obstructs 1226 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4767070513 : 4767070513∈P := seed 4767070513 pr_4767070513 (by decide) (outside (by decide)) ((by decide +kernel : 4767070513∣1+3^1226).trans shift)
  have member7789 : 7789∈P := child 7789 (by norm_num) (by decide) (outside (by decide)) 4767070513 member4767070513 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1226).trans shift) 7789 member7789 (by decide +kernel)

theorem excludes_1228 : Obstructs 1228 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member27017 : 27017∈P := seed 27017 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 27017∣1+3^1228).trans shift)
  have member79 : 79∈P := child 79 (by norm_num) (by decide) (outside (by decide)) 27017 member27017 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 27017 member27017 (by decide +kernel)
  exact (by decide : 79≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 member79 19 member19 (by decide +kernel) (by decide +kernel))

theorem excludes_1229 : Obstructs 1229 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member698596918188385944388559344951 : 698596918188385944388559344951∈P := seed 698596918188385944388559344951 pr_698596918188385944388559344951 (by decide) (outside (by decide)) ((by decide +kernel : 698596918188385944388559344951∣1+3^1229).trans shift)
  have member542093 : 542093∈P := child 542093 (by norm_num) (by decide) (outside (by decide)) 698596918188385944388559344951 member698596918188385944388559344951 (by decide +kernel)
  have member12907 : 12907∈P := child 12907 (by norm_num) (by decide) (outside (by decide)) 542093 member542093 (by decide +kernel)
  have member461 : 461∈P := child 461 (by norm_num) (by decide) (outside (by decide)) 12907 member12907 (by decide +kernel)
  exact (by decide : 461≠698596918188385944388559344951) (unique 11 (by norm_num) (by decide) (outside (by decide)) 461 member461 698596918188385944388559344951 member698596918188385944388559344951 (by decide +kernel) (by decide +kernel))

theorem excludes_1231 : Obstructs 1231 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6099372765807893641129 : 6099372765807893641129∈P := seed 6099372765807893641129 pr_6099372765807893641129 (by decide) (outside (by decide)) ((by decide +kernel : 6099372765807893641129∣1+3^1231).trans shift)
  have member1709 : 1709∈P := child 1709 (by norm_num) (by decide) (outside (by decide)) 6099372765807893641129 member6099372765807893641129 (by decide +kernel)
  exact (by decide : 1709≠6099372765807893641129) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1709 member1709 6099372765807893641129 member6099372765807893641129 (by decide +kernel) (by decide +kernel))

theorem excludes_1234 : Obstructs 1234 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member829249 : 829249∈P := seed 829249 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 829249∣1+3^1234).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 829249 member829249 (by decide +kernel)

theorem excludes_1237 : Obstructs 1237 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member113771839 : 113771839∈P := seed 113771839 pr_113771839 (by decide) (outside (by decide)) ((by decide +kernel : 113771839∣1+3^1237).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 113771839 member113771839 (by decide +kernel)
  exact (by decide : 13≠113771839) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 113771839 member113771839 (by decide +kernel) (by decide +kernel))

theorem excludes_1238 : Obstructs 1238 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2477 : 2477∈P := seed 2477 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2477∣1+3^1238).trans shift)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 2477 member2477 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1238).trans shift) 59 member59 (by decide +kernel)

theorem excludes_1249 : Obstructs 1249 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member30867787 : 30867787∈P := seed 30867787 pr_30867787 (by decide) (outside (by decide)) ((by decide +kernel : 30867787∣1+3^1249).trans shift)
  have member22483 : 22483∈P := seed 22483 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 22483∣1+3^1249).trans shift)
  exact (by decide : 30867787≠22483) (unique 7 (by norm_num) (by decide) (outside (by decide)) 30867787 member30867787 22483 member22483 (by decide +kernel) (by decide +kernel))

theorem excludes_1252 : Obstructs 1252 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member28635951833 : 28635951833∈P := seed 28635951833 pr_28635951833 (by decide) (outside (by decide)) ((by decide +kernel : 28635951833∣1+3^1252).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1252).trans shift)
  exact (by decide : 28635951833≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 28635951833 member28635951833 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1259 : Obstructs 1259 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member350864626440168759037393 : 350864626440168759037393∈P := seed 350864626440168759037393 pr_350864626440168759037393 (by decide) (outside (by decide)) ((by decide +kernel : 350864626440168759037393∣1+3^1259).trans shift)
  have member761807 : 761807∈P := child 761807 (by norm_num) (by decide) (outside (by decide)) 350864626440168759037393 member350864626440168759037393 (by decide +kernel)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 761807 member761807 (by decide +kernel)
  have member589213 : 589213∈P := seed 589213 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 589213∣1+3^1259).trans shift)
  have member12809 : 12809∈P := child 12809 (by norm_num) (by decide) (outside (by decide)) 589213 member589213 (by decide +kernel)
  exact (by decide : 59≠12809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 member59 12809 member12809 (by decide +kernel) (by decide +kernel))

theorem excludes_1262 : Obstructs 1262 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member484609 : 484609∈P := seed 484609 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 484609∣1+3^1262).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1262).trans shift) 484609 member484609 (by decide +kernel)

theorem excludes_1268 : Obstructs 1268 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member704087872752028285850393 : 704087872752028285850393∈P := seed 704087872752028285850393 pr_704087872752028285850393 (by decide) (outside (by decide)) ((by decide +kernel : 704087872752028285850393∣1+3^1268).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 704087872752028285850393 member704087872752028285850393 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1268).trans shift)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1277 : Obstructs 1277 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member30649 : 30649∈P := seed 30649 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 30649∣1+3^1277).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 30649 member30649 (by decide +kernel)

theorem excludes_1279 : Obstructs 1279 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member53719 : 53719∈P := seed 53719 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 53719∣1+3^1279).trans shift)
  have member79 : 79∈P := child 79 (by norm_num) (by decide) (outside (by decide)) 53719 member53719 (by decide +kernel)
  exact (by decide : 79≠53719) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 member79 53719 member53719 (by decide +kernel) (by decide +kernel))

theorem excludes_1282 : Obstructs 1282 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member382037 : 382037∈P := seed 382037 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 382037∣1+3^1282).trans shift)
  have member1553 : 1553∈P := child 1553 (by norm_num) (by decide) (outside (by decide)) 382037 member382037 (by decide +kernel)
  have member41 : 41∈P := child 41 (by norm_num) (by decide) (outside (by decide)) 382037 member382037 (by decide +kernel)
  exact (by decide : 1553≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 1553 member1553 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1283 : Obstructs 1283 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member585049 : 585049∈P := seed 585049 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 585049∣1+3^1283).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 585049 member585049 (by decide +kernel)

theorem excludes_1286 : Obstructs 1286 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member540121 : 540121∈P := seed 540121 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 540121∣1+3^1286).trans shift)
  have member24551 : 24551∈P := child 24551 (by norm_num) (by decide) (outside (by decide)) 540121 member540121 (by decide +kernel)
  exact (by decide : 24551≠540121) (unique 11 (by norm_num) (by decide) (outside (by decide)) 24551 member24551 540121 member540121 (by decide +kernel) (by decide +kernel))

theorem excludes_1289 : Obstructs 1289 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member83788111263695161224852038971261 : 83788111263695161224852038971261∈P := seed 83788111263695161224852038971261 pr_83788111263695161224852038971261 (by decide) (outside (by decide)) ((by decide +kernel : 83788111263695161224852038971261∣1+3^1289).trans shift)
  have member451207 : 451207∈P := child 451207 (by norm_num) (by decide) (outside (by decide)) 83788111263695161224852038971261 member83788111263695161224852038971261 (by decide +kernel)
  have member56401 : 56401∈P := child 56401 (by norm_num) (by decide) (outside (by decide)) 451207 member451207 (by decide +kernel)
  have member28201 : 28201∈P := child 28201 (by norm_num) (by decide) (outside (by decide)) 56401 member56401 (by decide +kernel)
  have member239 : 239∈P := child 239 (by norm_num) (by decide) (outside (by decide)) 28201 member28201 (by decide +kernel)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 28201 member28201 (by decide +kernel)
  exact (by decide : 239≠59) (unique 5 (by norm_num) (by decide) (outside (by decide)) 239 member239 59 member59 (by decide +kernel) (by decide +kernel))

theorem excludes_1291 : Obstructs 1291 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3896239 : 3896239∈P := seed 3896239 pr_3896239 (by decide) (outside (by decide)) ((by decide +kernel : 3896239∣1+3^1291).trans shift)
  have member113 : 113∈P := child 113 (by norm_num) (by decide) (outside (by decide)) 3896239 member3896239 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 113 member113 (by decide +kernel)
  exact (by decide : 19≠3896239) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 3896239 member3896239 (by decide +kernel) (by decide +kernel))

theorem excludes_1294 : Obstructs 1294 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member213924906379924549637 : 213924906379924549637∈P := seed 213924906379924549637 pr_213924906379924549637 (by decide) (outside (by decide)) ((by decide +kernel : 213924906379924549637∣1+3^1294).trans shift)
  have member458309 : 458309∈P := child 458309 (by norm_num) (by decide) (outside (by decide)) 213924906379924549637 member213924906379924549637 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1294).trans shift) 458309 member458309 (by decide +kernel)

theorem excludes_1297 : Obstructs 1297 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member178987 : 178987∈P := seed 178987 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 178987∣1+3^1297).trans shift)
  have member1543 : 1543∈P := child 1543 (by norm_num) (by decide) (outside (by decide)) 178987 member178987 (by decide +kernel)
  have member193 : 193∈P := child 193 (by norm_num) (by decide) (outside (by decide)) 1543 member1543 (by decide +kernel)
  have member97 : 97∈P := child 97 (by norm_num) (by decide) (outside (by decide)) 193 member193 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 member97 (by decide +kernel)

theorem excludes_1303 : Obstructs 1303 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member131772523484533 : 131772523484533∈P := seed 131772523484533 pr_131772523484533 (by decide) (outside (by decide)) ((by decide +kernel : 131772523484533∣1+3^1303).trans shift)
  have member1201 : 1201∈P := child 1201 (by norm_num) (by decide) (outside (by decide)) 131772523484533 member131772523484533 (by decide +kernel)
  have member601 : 601∈P := child 601 (by norm_num) (by decide) (outside (by decide)) 1201 member1201 (by decide +kernel)
  exact (by decide : 601≠131772523484533) (unique 43 (by norm_num) (by decide) (outside (by decide)) 601 member601 131772523484533 member131772523484533 (by decide +kernel) (by decide +kernel))

theorem excludes_1307 : Obstructs 1307 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member56885869 : 56885869∈P := seed 56885869 pr_56885869 (by decide) (outside (by decide)) ((by decide +kernel : 56885869∣1+3^1307).trans shift)
  have member55229 : 55229∈P := child 55229 (by norm_num) (by decide) (outside (by decide)) 56885869 member56885869 (by decide +kernel)
  exact (by decide : 55229≠56885869) (unique 5 (by norm_num) (by decide) (outside (by decide)) 55229 member55229 56885869 member56885869 (by decide +kernel) (by decide +kernel))

theorem excludes_1318 : Obstructs 1318 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member15817 : 15817∈P := seed 15817 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 15817∣1+3^1318).trans shift)
  have member719 : 719∈P := child 719 (by norm_num) (by decide) (outside (by decide)) 15817 member15817 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1318).trans shift) 719 member719 (by decide +kernel)

theorem excludes_1319 : Obstructs 1319 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1938920305351 : 1938920305351∈P := seed 1938920305351 pr_1938920305351 (by decide) (outside (by decide)) ((by decide +kernel : 1938920305351∣1+3^1319).trans shift)
  have member683 : 683∈P := child 683 (by norm_num) (by decide) (outside (by decide)) 1938920305351 member1938920305351 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 1938920305351 member1938920305351 (by decide +kernel)
  exact (by decide : 683≠37) (unique 19 (by norm_num) (by decide) (outside (by decide)) 683 member683 37 member37 (by decide +kernel) (by decide +kernel))

theorem excludes_1321 : Obstructs 1321 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member71468743 : 71468743∈P := seed 71468743 pr_71468743 (by decide) (outside (by decide)) ((by decide +kernel : 71468743∣1+3^1321).trans shift)
  have member149 : 149∈P := child 149 (by norm_num) (by decide) (outside (by decide)) 71468743 member71468743 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 member149 (by decide +kernel)

theorem excludes_1322 : Obstructs 1322 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member346911635857 : 346911635857∈P := seed 346911635857 pr_346911635857 (by decide) (outside (by decide)) ((by decide +kernel : 346911635857∣1+3^1322).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 346911635857 member346911635857 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1322).trans shift) 29 member29 (by decide +kernel)

theorem excludes_1327 : Obstructs 1327 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7963 : 7963∈P := seed 7963 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 7963∣1+3^1327).trans shift)
  have member181 : 181∈P := child 181 (by norm_num) (by decide) (outside (by decide)) 7963 member7963 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 181 member181 (by decide +kernel)
  exact (by decide : 13≠181) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 181 member181 (by decide +kernel) (by decide +kernel))

theorem excludes_1346 : Obstructs 1346 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2693 : 2693∈P := seed 2693 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2693∣1+3^1346).trans shift)
  have member449 : 449∈P := child 449 (by norm_num) (by decide) (outside (by decide)) 2693 member2693 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 449 member449 (by decide +kernel)

theorem excludes_1348 : Obstructs 1348 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member50980748009 : 50980748009∈P := seed 50980748009 pr_50980748009 (by decide) (outside (by decide)) ((by decide +kernel : 50980748009∣1+3^1348).trans shift)
  have member1303 : 1303∈P := child 1303 (by norm_num) (by decide) (outside (by decide)) 50980748009 member50980748009 (by decide +kernel)
  have member163 : 163∈P := child 163 (by norm_num) (by decide) (outside (by decide)) 1303 member1303 (by decide +kernel)
  exact mixed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1348).trans shift) 163 member163 (by decide +kernel)

theorem excludes_1361 : Obstructs 1361 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7435680320517208605889337432108461 : 7435680320517208605889337432108461∈P := seed 7435680320517208605889337432108461 pr_7435680320517208605889337432108461 (by decide) (outside (by decide)) ((by decide +kernel : 7435680320517208605889337432108461∣1+3^1361).trans shift)
  have member1163 : 1163∈P := child 1163 (by norm_num) (by decide) (outside (by decide)) 7435680320517208605889337432108461 member7435680320517208605889337432108461 (by decide +kernel)
  have member97 : 97∈P := child 97 (by norm_num) (by decide) (outside (by decide)) 1163 member1163 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 member97 (by decide +kernel)

theorem excludes_1367 : Obstructs 1367 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member123031 : 123031∈P := seed 123031 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 123031∣1+3^1367).trans shift)
  exact square 13 (by norm_num) (by decide) (outside (by decide)) 123031 member123031 (by decide +kernel)

theorem excludes_1373 : Obstructs 1373 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member49429 : 49429∈P := seed 49429 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 49429∣1+3^1373).trans shift)
  have member4943 : 4943∈P := child 4943 (by norm_num) (by decide) (outside (by decide)) 49429 member49429 (by decide +kernel)
  have member103 : 103∈P := child 103 (by norm_num) (by decide) (outside (by decide)) 4943 member4943 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 103 member103 (by decide +kernel)
  have member16477 : 16477∈P := seed 16477 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 16477∣1+3^1373).trans shift)
  exact (by decide : 13≠16477) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 16477 member16477 (by decide +kernel) (by decide +kernel))

theorem excludes_1381 : Obstructs 1381 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1026513968671 : 1026513968671∈P := seed 1026513968671 pr_1026513968671 (by decide) (outside (by decide)) ((by decide +kernel : 1026513968671∣1+3^1381).trans shift)
  have member102487417 : 102487417∈P := child 102487417 pr_102487417 (by decide) (outside (by decide)) 1026513968671 member1026513968671 (by decide +kernel)
  have member263 : 263∈P := child 263 (by norm_num) (by decide) (outside (by decide)) 102487417 member102487417 (by decide +kernel)
  exact (by decide : 263≠102487417) (unique 11 (by norm_num) (by decide) (outside (by decide)) 263 member263 102487417 member102487417 (by decide +kernel) (by decide +kernel))

theorem excludes_1382 : Obstructs 1382 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member649541 : 649541∈P := seed 649541 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 649541∣1+3^1382).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 649541 member649541 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1382).trans shift) 29 member29 (by decide +kernel)

theorem excludes_1388 : Obstructs 1388 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member16657 : 16657∈P := seed 16657 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 16657∣1+3^1388).trans shift)
  have member8329 : 8329∈P := child 8329 (by norm_num) (by decide) (outside (by decide)) 16657 member16657 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 8329 member8329 (by decide +kernel)

theorem excludes_1396 : Obstructs 1396 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member184273 : 184273∈P := seed 184273 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 184273∣1+3^1396).trans shift)
  have member199 : 199∈P := child 199 (by norm_num) (by decide) (outside (by decide)) 184273 member184273 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 member199 (by decide +kernel)

theorem excludes_1399 : Obstructs 1399 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2255190799 : 2255190799∈P := seed 2255190799 pr_2255190799 (by decide) (outside (by decide)) ((by decide +kernel : 2255190799∣1+3^1399).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 2255190799 member2255190799 (by decide +kernel)

theorem excludes_1402 : Obstructs 1402 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member38023970069 : 38023970069∈P := seed 38023970069 pr_38023970069 (by decide) (outside (by decide)) ((by decide +kernel : 38023970069∣1+3^1402).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1402).trans shift) 38023970069 member38023970069 (by decide +kernel)

theorem excludes_1409 : Obstructs 1409 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member193047936293453023863433 : 193047936293453023863433∈P := seed 193047936293453023863433 pr_193047936293453023863433 (by decide) (outside (by decide)) ((by decide +kernel : 193047936293453023863433∣1+3^1409).trans shift)
  have member11358469 : 11358469∈P := child 11358469 pr_11358469 (by decide) (outside (by decide)) 193047936293453023863433 member193047936293453023863433 (by decide +kernel)
  have member1135847 : 1135847∈P := child 1135847 (by norm_num) (by decide) (outside (by decide)) 11358469 member11358469 (by decide +kernel)
  have member6761 : 6761∈P := child 6761 (by norm_num) (by decide) (outside (by decide)) 1135847 member1135847 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 6761 member6761 (by decide +kernel)

theorem excludes_1412 : Obstructs 1412 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member443369 : 443369∈P := seed 443369 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 443369∣1+3^1412).trans shift)
  have member14779 : 14779∈P := child 14779 (by norm_num) (by decide) (outside (by decide)) 443369 member443369 (by decide +kernel)
  exact (by decide : 14779≠443369) (unique 5 (by norm_num) (by decide) (outside (by decide)) 14779 member14779 443369 member443369 (by decide +kernel) (by decide +kernel))

theorem excludes_1418 : Obstructs 1418 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2837 : 2837∈P := seed 2837 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2837∣1+3^1418).trans shift)
  have member43 : 43∈P := child 43 (by norm_num) (by decide) (outside (by decide)) 2837 member2837 (by decide +kernel)
  exact (by decide : 43≠2837) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 member43 2837 member2837 (by decide +kernel) (by decide +kernel))

theorem excludes_1427 : Obstructs 1427 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member70559443 : 70559443∈P := seed 70559443 pr_70559443 (by decide) (outside (by decide)) ((by decide +kernel : 70559443∣1+3^1427).trans shift)
  have member476753 : 476753∈P := child 476753 (by norm_num) (by decide) (outside (by decide)) 70559443 member70559443 (by decide +kernel)
  have member181 : 181∈P := child 181 (by norm_num) (by decide) (outside (by decide)) 476753 member476753 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 181 member181 (by decide +kernel)
  exact (by decide : 13≠181) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 181 member181 (by decide +kernel) (by decide +kernel))

theorem excludes_1429 : Obstructs 1429 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member334387 : 334387∈P := seed 334387 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 334387∣1+3^1429).trans shift)
  have member83597 : 83597∈P := child 83597 (by norm_num) (by decide) (outside (by decide)) 334387 member334387 (by decide +kernel)
  have member13933 : 13933∈P := child 13933 (by norm_num) (by decide) (outside (by decide)) 83597 member83597 (by decide +kernel)
  have member6967 : 6967∈P := child 6967 (by norm_num) (by decide) (outside (by decide)) 13933 member13933 (by decide +kernel)
  have member67 : 67∈P := child 67 (by norm_num) (by decide) (outside (by decide)) 6967 member6967 (by decide +kernel)
  have member11633331811 : 11633331811∈P := seed 11633331811 pr_11633331811 (by decide) (outside (by decide)) ((by decide +kernel : 11633331811∣1+3^1429).trans shift)
  exact (by decide : 67≠11633331811) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 member67 11633331811 member11633331811 (by decide +kernel) (by decide +kernel))

theorem excludes_1433 : Obstructs 1433 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member452217346112939028007 : 452217346112939028007∈P := seed 452217346112939028007 pr_452217346112939028007 (by decide) (outside (by decide)) ((by decide +kernel : 452217346112939028007∣1+3^1433).trans shift)
  have member56527168264117378501 : 56527168264117378501∈P := child 56527168264117378501 pr_56527168264117378501 (by decide) (outside (by decide)) 452217346112939028007 member452217346112939028007 (by decide +kernel)
  have member14323747 : 14323747∈P := child 14323747 pr_14323747 (by decide) (outside (by decide)) 56527168264117378501 member56527168264117378501 (by decide +kernel)
  have member14983 : 14983∈P := child 14983 (by norm_num) (by decide) (outside (by decide)) 14323747 member14323747 (by decide +kernel)
  have member1873 : 1873∈P := child 1873 (by norm_num) (by decide) (outside (by decide)) 14983 member14983 (by decide +kernel)
  have member937 : 937∈P := child 937 (by norm_num) (by decide) (outside (by decide)) 1873 member1873 (by decide +kernel)
  have member67 : 67∈P := child 67 (by norm_num) (by decide) (outside (by decide)) 937 member937 (by decide +kernel)
  have member1396963 : 1396963∈P := child 1396963 (by norm_num) (by decide) (outside (by decide)) 56527168264117378501 member56527168264117378501 (by decide +kernel)
  have member349241 : 349241∈P := child 349241 (by norm_num) (by decide) (outside (by decide)) 1396963 member1396963 (by decide +kernel)
  have member58207 : 58207∈P := child 58207 (by norm_num) (by decide) (outside (by decide)) 349241 member349241 (by decide +kernel)
  exact (by decide : 67≠58207) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 member67 58207 member58207 (by decide +kernel) (by decide +kernel))

theorem excludes_1436 : Obstructs 1436 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member52321128298429854433 : 52321128298429854433∈P := seed 52321128298429854433 pr_52321128298429854433 (by decide) (outside (by decide)) ((by decide +kernel : 52321128298429854433∣1+3^1436).trans shift)
  have member756853 : 756853∈P := child 756853 (by norm_num) (by decide) (outside (by decide)) 52321128298429854433 member52321128298429854433 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 756853 member756853 (by decide +kernel)

theorem excludes_1438 : Obstructs 1438 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member41029332361 : 41029332361∈P := seed 41029332361 pr_41029332361 (by decide) (outside (by decide)) ((by decide +kernel : 41029332361∣1+3^1438).trans shift)
  have member19301 : 19301∈P := child 19301 (by norm_num) (by decide) (outside (by decide)) 41029332361 member41029332361 (by decide +kernel)
  have member3217 : 3217∈P := child 3217 (by norm_num) (by decide) (outside (by decide)) 19301 member19301 (by decide +kernel)
  have member1609 : 1609∈P := child 1609 (by norm_num) (by decide) (outside (by decide)) 3217 member3217 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1438).trans shift) 1609 member1609 (by decide +kernel)

theorem excludes_1439 : Obstructs 1439 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member987924988197061 : 987924988197061∈P := seed 987924988197061 pr_987924988197061 (by decide) (outside (by decide)) ((by decide +kernel : 987924988197061∣1+3^1439).trans shift)
  have member3352627 : 3352627∈P := child 3352627 pr_3352627 (by decide) (outside (by decide)) 987924988197061 member987924988197061 (by decide +kernel)
  have member838157 : 838157∈P := child 838157 (by norm_num) (by decide) (outside (by decide)) 3352627 member3352627 (by decide +kernel)
  have member4817 : 4817∈P := child 4817 (by norm_num) (by decide) (outside (by decide)) 838157 member838157 (by decide +kernel)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 4817 member4817 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 838157 member838157 (by decide +kernel)
  exact (by decide : 19≠29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 29 member29 (by decide +kernel) (by decide +kernel))

theorem excludes_1447 : Obstructs 1447 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member78346369 : 78346369∈P := seed 78346369 pr_78346369 (by decide) (outside (by decide)) ((by decide +kernel : 78346369∣1+3^1447).trans shift)
  have member6491 : 6491∈P := child 6491 (by norm_num) (by decide) (outside (by decide)) 78346369 member78346369 (by decide +kernel)
  have member541 : 541∈P := child 541 (by norm_num) (by decide) (outside (by decide)) 6491 member6491 (by decide +kernel)
  have member271 : 271∈P := child 271 (by norm_num) (by decide) (outside (by decide)) 541 member541 (by decide +kernel)
  exact (by decide : 271≠78346369) (unique 17 (by norm_num) (by decide) (outside (by decide)) 271 member271 78346369 member78346369 (by decide +kernel) (by decide +kernel))

theorem excludes_1451 : Obstructs 1451 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member8707 : 8707∈P := seed 8707 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 8707∣1+3^1451).trans shift)
  have member311 : 311∈P := child 311 (by norm_num) (by decide) (outside (by decide)) 8707 member8707 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 311 member311 (by decide +kernel)
  exact (by decide : 13≠8707) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 8707 member8707 (by decide +kernel) (by decide +kernel))

theorem excludes_1453 : Obstructs 1453 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member46590046879 : 46590046879∈P := seed 46590046879 pr_46590046879 (by decide) (outside (by decide)) ((by decide +kernel : 46590046879∣1+3^1453).trans shift)
  have member883 : 883∈P := child 883 (by norm_num) (by decide) (outside (by decide)) 46590046879 member46590046879 (by decide +kernel)
  exact (by decide : 883≠46590046879) (unique 13 (by norm_num) (by decide) (outside (by decide)) 883 member883 46590046879 member46590046879 (by decide +kernel) (by decide +kernel))

theorem excludes_1454 : Obstructs 1454 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2909 : 2909∈P := seed 2909 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2909∣1+3^1454).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1454).trans shift) 2909 member2909 (by decide +kernel)

theorem excludes_1461 : Obstructs 1461 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member11689 : 11689∈P := seed 11689 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 11689∣1+3^1461).trans shift)
  exact mixed 7 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 7∣1+3^1461).trans shift) 11689 member11689 (by decide +kernel)

theorem excludes_1468 : Obstructs 1468 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member155609 : 155609∈P := seed 155609 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 155609∣1+3^1468).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1468).trans shift)
  exact (by decide : 155609≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 155609 member155609 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1471 : Obstructs 1471 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member135505324721501415991 : 135505324721501415991∈P := seed 135505324721501415991 pr_135505324721501415991 (by decide) (outside (by decide)) ((by decide +kernel : 135505324721501415991∣1+3^1471).trans shift)
  have member68153928977 : 68153928977∈P := child 68153928977 pr_68153928977 (by decide) (outside (by decide)) 135505324721501415991 member135505324721501415991 (by decide +kernel)
  have member12635137 : 12635137∈P := child 12635137 pr_12635137 (by decide) (outside (by decide)) 68153928977 member68153928977 (by decide +kernel)
  have member6317569 : 6317569∈P := child 6317569 pr_6317569 (by decide) (outside (by decide)) 12635137 member12635137 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 6317569 member6317569 (by decide +kernel)

theorem excludes_1478 : Obstructs 1478 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2957 : 2957∈P := seed 2957 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 2957∣1+3^1478).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 2957 member2957 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1478).trans shift) 29 member29 (by decide +kernel)

theorem excludes_1481 : Obstructs 1481 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1244041 : 1244041∈P := seed 1244041 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1244041∣1+3^1481).trans shift)
  have member241 : 241∈P := child 241 (by norm_num) (by decide) (outside (by decide)) 1244041 member1244041 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 member241 (by decide +kernel)

theorem excludes_1486 : Obstructs 1486 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member80710910117 : 80710910117∈P := seed 80710910117 pr_80710910117 (by decide) (outside (by decide)) ((by decide +kernel : 80710910117∣1+3^1486).trans shift)
  have member4483939451 : 4483939451∈P := child 4483939451 pr_4483939451 (by decide) (outside (by decide)) 80710910117 member80710910117 (by decide +kernel)
  have member373661621 : 373661621∈P := child 373661621 pr_373661621 (by decide) (outside (by decide)) 4483939451 member4483939451 (by decide +kernel)
  have member20758979 : 20758979∈P := child 20758979 pr_20758979 (by decide) (outside (by decide)) 373661621 member373661621 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1486).trans shift) 20758979 member20758979 (by decide +kernel)

theorem excludes_1487 : Obstructs 1487 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member14801599 : 14801599∈P := seed 14801599 pr_14801599 (by decide) (outside (by decide)) ((by decide +kernel : 14801599∣1+3^1487).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 14801599 member14801599 (by decide +kernel)

theorem excludes_1492 : Obstructs 1492 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member66820932817 : 66820932817∈P := seed 66820932817 pr_66820932817 (by decide) (outside (by decide)) ((by decide +kernel : 66820932817∣1+3^1492).trans shift)
  have member199 : 199∈P := child 199 (by norm_num) (by decide) (outside (by decide)) 66820932817 member66820932817 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 member199 (by decide +kernel)

theorem excludes_1493 : Obstructs 1493 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member14073019 : 14073019∈P := seed 14073019 pr_14073019 (by decide) (outside (by decide)) ((by decide +kernel : 14073019∣1+3^1493).trans shift)
  have member479 : 479∈P := child 479 (by norm_num) (by decide) (outside (by decide)) 14073019 member14073019 (by decide +kernel)
  exact (by decide : 479≠14073019) (unique 5 (by norm_num) (by decide) (outside (by decide)) 479 member479 14073019 member14073019 (by decide +kernel) (by decide +kernel))

theorem excludes_1497 : Obstructs 1497 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member30622633 : 30622633∈P := seed 30622633 pr_30622633 (by decide) (outside (by decide)) ((by decide +kernel : 30622633∣1+3^1497).trans shift)
  exact mixed 7 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 7∣1+3^1497).trans shift) 30622633 member30622633 (by decide +kernel)

theorem excludes_1499 : Obstructs 1499 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member994637467 : 994637467∈P := seed 994637467 pr_994637467 (by decide) (outside (by decide)) ((by decide +kernel : 994637467∣1+3^1499).trans shift)
  have member673 : 673∈P := child 673 (by norm_num) (by decide) (outside (by decide)) 994637467 member994637467 (by decide +kernel)
  have member337 : 337∈P := child 337 (by norm_num) (by decide) (outside (by decide)) 673 member673 (by decide +kernel)
  exact square 13 (by norm_num) (by decide) (outside (by decide)) 337 member337 (by decide +kernel)

theorem excludes_1502 : Obstructs 1502 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1580200129 : 1580200129∈P := seed 1580200129 pr_1580200129 (by decide) (outside (by decide)) ((by decide +kernel : 1580200129∣1+3^1502).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1502).trans shift) 1580200129 member1580200129 (by decide +kernel)

theorem excludes_1511 : Obstructs 1511 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member526838190432945726217 : 526838190432945726217∈P := seed 526838190432945726217 pr_526838190432945726217 (by decide) (outside (by decide)) ((by decide +kernel : 526838190432945726217∣1+3^1511).trans shift)
  have member22242598599719063 : 22242598599719063∈P := child 22242598599719063 pr_22242598599719063 (by decide) (outside (by decide)) 526838190432945726217 member526838190432945726217 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 22242598599719063 member22242598599719063 (by decide +kernel)

theorem excludes_1514 : Obstructs 1514 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member893261 : 893261∈P := seed 893261 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 893261∣1+3^1514).trans shift)
  exact square 53 (by norm_num) (by decide) (outside (by decide)) 893261 member893261 (by decide +kernel)

theorem excludes_1516 : Obstructs 1516 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1487469458468700174260255129 : 1487469458468700174260255129∈P := seed 1487469458468700174260255129 pr_1487469458468700174260255129 (by decide) (outside (by decide)) ((by decide +kernel : 1487469458468700174260255129∣1+3^1516).trans shift)
  have member28309 : 28309∈P := child 28309 (by norm_num) (by decide) (outside (by decide)) 1487469458468700174260255129 member1487469458468700174260255129 (by decide +kernel)
  exact (by decide : 28309≠1487469458468700174260255129) (unique 5 (by norm_num) (by decide) (outside (by decide)) 28309 member28309 1487469458468700174260255129 member1487469458468700174260255129 (by decide +kernel) (by decide +kernel))

theorem excludes_1522 : Obstructs 1522 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member51749 : 51749∈P := seed 51749 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 51749∣1+3^1522).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 51749 member51749 (by decide +kernel)

theorem excludes_1523 : Obstructs 1523 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4193560353757 : 4193560353757∈P := seed 4193560353757 pr_4193560353757 (by decide) (outside (by decide)) ((by decide +kernel : 4193560353757∣1+3^1523).trans shift)
  have member2286797 : 2286797∈P := child 2286797 pr_2286797 (by decide) (outside (by decide)) 4193560353757 member4193560353757 (by decide +kernel)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 2286797 member2286797 (by decide +kernel)
  have member795007 : 795007∈P := seed 795007 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 795007∣1+3^1523).trans shift)
  have member6211 : 6211∈P := child 6211 (by norm_num) (by decide) (outside (by decide)) 795007 member795007 (by decide +kernel)
  have member1553 : 1553∈P := child 1553 (by norm_num) (by decide) (outside (by decide)) 6211 member6211 (by decide +kernel)
  exact (by decide : 73≠1553) (unique 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 1553 member1553 (by decide +kernel) (by decide +kernel))

theorem excludes_1531 : Obstructs 1531 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member64303 : 64303∈P := seed 64303 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 64303∣1+3^1531).trans shift)
  have member4019 : 4019∈P := child 4019 (by norm_num) (by decide) (outside (by decide)) 64303 member64303 (by decide +kernel)
  have member67 : 67∈P := child 67 (by norm_num) (by decide) (outside (by decide)) 4019 member4019 (by decide +kernel)
  have member9831592081 : 9831592081∈P := seed 9831592081 pr_9831592081 (by decide) (outside (by decide)) ((by decide +kernel : 9831592081∣1+3^1531).trans shift)
  exact (by decide : 67≠9831592081) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 member67 9831592081 member9831592081 (by decide +kernel) (by decide +kernel))

theorem excludes_1532 : Obstructs 1532 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member680209 : 680209∈P := seed 680209 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 680209∣1+3^1532).trans shift)
  have member251 : 251∈P := child 251 (by norm_num) (by decide) (outside (by decide)) 680209 member680209 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1532).trans shift)
  exact (by decide : 251≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 251 member251 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1538 : Obstructs 1538 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member628782170281 : 628782170281∈P := seed 628782170281 pr_628782170281 (by decide) (outside (by decide)) ((by decide +kernel : 628782170281∣1+3^1538).trans shift)
  have member44913012163 : 44913012163∈P := child 44913012163 pr_44913012163 (by decide) (outside (by decide)) 628782170281 member628782170281 (by decide +kernel)
  have member21305983 : 21305983∈P := child 21305983 pr_21305983 (by decide) (outside (by decide)) 44913012163 member44913012163 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 21305983 member21305983 (by decide +kernel)

theorem excludes_1543 : Obstructs 1543 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member85580682523570190171339114580943 : 85580682523570190171339114580943∈P := seed 85580682523570190171339114580943 pr_85580682523570190171339114580943 (by decide) (outside (by decide)) ((by decide +kernel : 85580682523570190171339114580943∣1+3^1543).trans shift)
  have member689879 : 689879∈P := child 689879 (by norm_num) (by decide) (outside (by decide)) 85580682523570190171339114580943 member85580682523570190171339114580943 (by decide +kernel)
  have member5749 : 5749∈P := child 5749 (by norm_num) (by decide) (outside (by decide)) 689879 member689879 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 5749 member5749 (by decide +kernel)

theorem excludes_1549 : Obstructs 1549 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member15362983 : 15362983∈P := seed 15362983 pr_15362983 (by decide) (outside (by decide)) ((by decide +kernel : 15362983∣1+3^1549).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 15362983 member15362983 (by decide +kernel)
  exact (by decide : 13≠15362983) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 15362983 member15362983 (by decide +kernel) (by decide +kernel))

theorem excludes_1553 : Obstructs 1553 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member42345464641 : 42345464641∈P := seed 42345464641 pr_42345464641 (by decide) (outside (by decide)) ((by decide +kernel : 42345464641∣1+3^1553).trans shift)
  have member15221231 : 15221231∈P := child 15221231 pr_15221231 (by decide) (outside (by decide)) 42345464641 member42345464641 (by decide +kernel)
  exact (by decide : 15221231≠42345464641) (unique 13 (by norm_num) (by decide) (outside (by decide)) 15221231 member15221231 42345464641 member42345464641 (by decide +kernel) (by decide +kernel))

theorem excludes_1559 : Obstructs 1559 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member375376021 : 375376021∈P := seed 375376021 pr_375376021 (by decide) (outside (by decide)) ((by decide +kernel : 375376021∣1+3^1559).trans shift)
  have member251 : 251∈P := child 251 (by norm_num) (by decide) (outside (by decide)) 375376021 member375376021 (by decide +kernel)
  exact (by decide : 251≠375376021) (unique 7 (by norm_num) (by decide) (outside (by decide)) 251 member251 375376021 member375376021 (by decide +kernel) (by decide +kernel))

theorem excludes_1567 : Obstructs 1567 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1653802399 : 1653802399∈P := seed 1653802399 pr_1653802399 (by decide) (outside (by decide)) ((by decide +kernel : 1653802399∣1+3^1567).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1653802399 member1653802399 (by decide +kernel)

theorem excludes_1574 : Obstructs 1574 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7290769 : 7290769∈P := seed 7290769 pr_7290769 (by decide) (outside (by decide)) ((by decide +kernel : 7290769∣1+3^1574).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1574).trans shift) 7290769 member7290769 (by decide +kernel)

theorem excludes_1583 : Obstructs 1583 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member37954229165720344974463 : 37954229165720344974463∈P := seed 37954229165720344974463 pr_37954229165720344974463 (by decide) (outside (by decide)) ((by decide +kernel : 37954229165720344974463∣1+3^1583).trans shift)
  have member282143 : 282143∈P := child 282143 (by norm_num) (by decide) (outside (by decide)) 37954229165720344974463 member37954229165720344974463 (by decide +kernel)
  have member2939 : 2939∈P := child 2939 (by norm_num) (by decide) (outside (by decide)) 282143 member282143 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 2939 member2939 (by decide +kernel)

theorem excludes_1588 : Obstructs 1588 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3882945841 : 3882945841∈P := seed 3882945841 pr_3882945841 (by decide) (outside (by decide)) ((by decide +kernel : 3882945841∣1+3^1588).trans shift)
  have member634261 : 634261∈P := child 634261 (by norm_num) (by decide) (outside (by decide)) 3882945841 member3882945841 (by decide +kernel)
  have member307 : 307∈P := child 307 (by norm_num) (by decide) (outside (by decide)) 634261 member634261 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1588).trans shift)
  exact (by decide : 307≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 307 member307 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1594 : Obstructs 1594 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member45429001 : 45429001∈P := seed 45429001 pr_45429001 (by decide) (outside (by decide)) ((by decide +kernel : 45429001∣1+3^1594).trans shift)
  have member987587 : 987587∈P := child 987587 (by norm_num) (by decide) (outside (by decide)) 45429001 member45429001 (by decide +kernel)
  have member3919 : 3919∈P := child 3919 (by norm_num) (by decide) (outside (by decide)) 987587 member987587 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1594).trans shift) 3919 member3919 (by decide +kernel)

theorem excludes_1604 : Obstructs 1604 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member692929 : 692929∈P := seed 692929 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 692929∣1+3^1604).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1604).trans shift)
  exact (by decide : 692929≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 692929 member692929 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1607 : Obstructs 1607 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member70903209371751129597097298983 : 70903209371751129597097298983∈P := seed 70903209371751129597097298983 pr_70903209371751129597097298983 (by decide) (outside (by decide)) ((by decide +kernel : 70903209371751129597097298983∣1+3^1607).trans shift)
  have member3643 : 3643∈P := child 3643 (by norm_num) (by decide) (outside (by decide)) 70903209371751129597097298983 member70903209371751129597097298983 (by decide +kernel)
  have member911 : 911∈P := child 911 (by norm_num) (by decide) (outside (by decide)) 3643 member3643 (by decide +kernel)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 70903209371751129597097298983 member70903209371751129597097298983 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 (by decide +kernel)
  exact (by decide : 911≠37) (unique 19 (by norm_num) (by decide) (outside (by decide)) 911 member911 37 member37 (by decide +kernel) (by decide +kernel))

theorem excludes_1609 : Obstructs 1609 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member308929 : 308929∈P := seed 308929 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 308929∣1+3^1609).trans shift)
  have member30893 : 30893∈P := child 30893 (by norm_num) (by decide) (outside (by decide)) 308929 member308929 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 30893 member30893 (by decide +kernel)
  exact (by decide : 19≠308929) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 308929 member308929 (by decide +kernel) (by decide +kernel))

theorem excludes_1613 : Obstructs 1613 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member11969169721 : 11969169721∈P := seed 11969169721 pr_11969169721 (by decide) (outside (by decide)) ((by decide +kernel : 11969169721∣1+3^1613).trans shift)
  have member246899 : 246899∈P := child 246899 (by norm_num) (by decide) (outside (by decide)) 11969169721 member11969169721 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 246899 member246899 (by decide +kernel)

theorem excludes_1618 : Obstructs 1618 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4601593 : 4601593∈P := seed 4601593 pr_4601593 (by decide) (outside (by decide)) ((by decide +kernel : 4601593∣1+3^1618).trans shift)
  have member3301 : 3301∈P := child 3301 (by norm_num) (by decide) (outside (by decide)) 4601593 member4601593 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 3301 member3301 (by decide +kernel)
  have member41 : 41∈P := child 41 (by norm_num) (by decide) (outside (by decide)) 4601593 member4601593 (by decide +kernel)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1619 : Obstructs 1619 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member13522222156816311559 : 13522222156816311559∈P := seed 13522222156816311559 pr_13522222156816311559 (by decide) (outside (by decide)) ((by decide +kernel : 13522222156816311559∣1+3^1619).trans shift)
  have member444529 : 444529∈P := child 444529 (by norm_num) (by decide) (outside (by decide)) 13522222156816311559 member13522222156816311559 (by decide +kernel)
  exact (by decide : 444529≠13522222156816311559) (unique 5 (by norm_num) (by decide) (outside (by decide)) 444529 member444529 13522222156816311559 member13522222156816311559 (by decide +kernel) (by decide +kernel))

theorem excludes_1621 : Obstructs 1621 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member29179 : 29179∈P := seed 29179 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 29179∣1+3^1621).trans shift)
  have member1459 : 1459∈P := child 1459 (by norm_num) (by decide) (outside (by decide)) 29179 member29179 (by decide +kernel)
  exact (by decide : 1459≠29179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1459 member1459 29179 member29179 (by decide +kernel) (by decide +kernel))

theorem excludes_1622 : Obstructs 1622 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member22709 : 22709∈P := seed 22709 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 22709∣1+3^1622).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1622).trans shift) 22709 member22709 (by decide +kernel)

theorem excludes_1627 : Obstructs 1627 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member397518403 : 397518403∈P := seed 397518403 pr_397518403 (by decide) (outside (by decide)) ((by decide +kernel : 397518403∣1+3^1627).trans shift)
  have member99379601 : 99379601∈P := child 99379601 pr_99379601 (by decide) (outside (by decide)) 397518403 member397518403 (by decide +kernel)
  have member29287 : 29287∈P := seed 29287 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 29287∣1+3^1627).trans shift)
  exact (by decide : 99379601≠29287) (unique 7 (by norm_num) (by decide) (outside (by decide)) 99379601 member99379601 29287 member29287 (by decide +kernel) (by decide +kernel))

theorem excludes_1636 : Obstructs 1636 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member15931266569 : 15931266569∈P := seed 15931266569 pr_15931266569 (by decide) (outside (by decide)) ((by decide +kernel : 15931266569∣1+3^1636).trans shift)
  have member92051 : 92051∈P := child 92051 (by norm_num) (by decide) (outside (by decide)) 15931266569 member15931266569 (by decide +kernel)
  have member2557 : 2557∈P := child 2557 (by norm_num) (by decide) (outside (by decide)) 92051 member92051 (by decide +kernel)
  have member1279 : 1279∈P := child 1279 (by norm_num) (by decide) (outside (by decide)) 2557 member2557 (by decide +kernel)
  exact (by decide : 1279≠15931266569) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1279 member1279 15931266569 member15931266569 (by decide +kernel) (by decide +kernel))

theorem excludes_1642 : Obstructs 1642 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1242416017 : 1242416017∈P := seed 1242416017 pr_1242416017 (by decide) (outside (by decide)) ((by decide +kernel : 1242416017∣1+3^1642).trans shift)
  have member577 : 577∈P := child 577 (by norm_num) (by decide) (outside (by decide)) 1242416017 member1242416017 (by decide +kernel)
  exact square 17 (by norm_num) (by decide) (outside (by decide)) 577 member577 (by decide +kernel)

theorem excludes_1654 : Obstructs 1654 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member314261 : 314261∈P := seed 314261 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 314261∣1+3^1654).trans shift)
  have member79 : 79∈P := child 79 (by norm_num) (by decide) (outside (by decide)) 314261 member314261 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1654).trans shift) 79 member79 (by decide +kernel)

theorem excludes_1657 : Obstructs 1657 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2292774331 : 2292774331∈P := seed 2292774331 pr_2292774331 (by decide) (outside (by decide)) ((by decide +kernel : 2292774331∣1+3^1657).trans shift)
  have member1861 : 1861∈P := child 1861 (by norm_num) (by decide) (outside (by decide)) 2292774331 member2292774331 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 1861 member1861 (by decide +kernel)

theorem excludes_1658 : Obstructs 1658 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member935113 : 935113∈P := seed 935113 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 935113∣1+3^1658).trans shift)
  have member467557 : 467557∈P := child 467557 (by norm_num) (by decide) (outside (by decide)) 935113 member935113 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 467557 member467557 (by decide +kernel)

theorem excludes_1667 : Obstructs 1667 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member90019 : 90019∈P := seed 90019 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 90019∣1+3^1667).trans shift)
  have member643 : 643∈P := child 643 (by norm_num) (by decide) (outside (by decide)) 90019 member90019 (by decide +kernel)
  exact (by decide : 643≠90019) (unique 7 (by norm_num) (by decide) (outside (by decide)) 643 member643 90019 member90019 (by decide +kernel) (by decide +kernel))

theorem excludes_1669 : Obstructs 1669 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5277379 : 5277379∈P := seed 5277379 pr_5277379 (by decide) (outside (by decide)) ((by decide +kernel : 5277379∣1+3^1669).trans shift)
  have member263869 : 263869∈P := child 263869 (by norm_num) (by decide) (outside (by decide)) 5277379 member5277379 (by decide +kernel)
  exact (by decide : 263869≠5277379) (unique 5 (by norm_num) (by decide) (outside (by decide)) 263869 member263869 5277379 member5277379 (by decide +kernel) (by decide +kernel))

theorem excludes_1678 : Obstructs 1678 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member202923140987257 : 202923140987257∈P := seed 202923140987257 pr_202923140987257 (by decide) (outside (by decide)) ((by decide +kernel : 202923140987257∣1+3^1678).trans shift)
  have member101461570493629 : 101461570493629∈P := child 101461570493629 pr_101461570493629 (by decide) (outside (by decide)) 202923140987257 member202923140987257 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1678).trans shift) 101461570493629 member101461570493629 (by decide +kernel)

theorem excludes_1684 : Obstructs 1684 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member37049 : 37049∈P := seed 37049 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 37049∣1+3^1684).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 37049 member37049 (by decide +kernel)

theorem excludes_1693 : Obstructs 1693 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1797967 : 1797967∈P := seed 1797967 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1797967∣1+3^1693).trans shift)
  have member1091 : 1091∈P := child 1091 (by norm_num) (by decide) (outside (by decide)) 1797967 member1797967 (by decide +kernel)
  have member103 : 103∈P := child 103 (by norm_num) (by decide) (outside (by decide)) 1797967 member1797967 (by decide +kernel)
  exact (by decide : 1091≠103) (unique 13 (by norm_num) (by decide) (outside (by decide)) 1091 member1091 103 member103 (by decide +kernel) (by decide +kernel))

theorem excludes_1697 : Obstructs 1697 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member541566400231159 : 541566400231159∈P := seed 541566400231159 pr_541566400231159 (by decide) (outside (by decide)) ((by decide +kernel : 541566400231159∣1+3^1697).trans shift)
  have member1458489713 : 1458489713∈P := child 1458489713 pr_1458489713 (by decide) (outside (by decide)) 541566400231159 member541566400231159 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 1458489713 member1458489713 (by decide +kernel)

theorem excludes_1699 : Obstructs 1699 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1053433433551 : 1053433433551∈P := seed 1053433433551 pr_1053433433551 (by decide) (outside (by decide)) ((by decide +kernel : 1053433433551∣1+3^1699).trans shift)
  have member8761 : 8761∈P := child 8761 (by norm_num) (by decide) (outside (by decide)) 1053433433551 member1053433433551 (by decide +kernel)
  have member337 : 337∈P := child 337 (by norm_num) (by decide) (outside (by decide)) 8761 member8761 (by decide +kernel)
  exact square 13 (by norm_num) (by decide) (outside (by decide)) 337 member337 (by decide +kernel)

theorem excludes_1706 : Obstructs 1706 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3413 : 3413∈P := seed 3413 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3413∣1+3^1706).trans shift)
  have member569 : 569∈P := child 569 (by norm_num) (by decide) (outside (by decide)) 3413 member3413 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1706).trans shift) 569 member569 (by decide +kernel)

theorem excludes_1709 : Obstructs 1709 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3199249 : 3199249∈P := seed 3199249 pr_3199249 (by decide) (outside (by decide)) ((by decide +kernel : 3199249∣1+3^1709).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 3199249 member3199249 (by decide +kernel)

theorem excludes_1714 : Obstructs 1714 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member452497 : 452497∈P := seed 452497 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 452497∣1+3^1714).trans shift)
  have member3709 : 3709∈P := child 3709 (by norm_num) (by decide) (outside (by decide)) 452497 member452497 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1714).trans shift) 3709 member3709 (by decide +kernel)

theorem excludes_1721 : Obstructs 1721 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member49805934796549 : 49805934796549∈P := seed 49805934796549 pr_49805934796549 (by decide) (outside (by decide)) ((by decide +kernel : 49805934796549∣1+3^1721).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 49805934796549 member49805934796549 (by decide +kernel)

theorem excludes_1723 : Obstructs 1723 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member6987247925887 : 6987247925887∈P := seed 6987247925887 pr_6987247925887 (by decide) (outside (by decide)) ((by decide +kernel : 6987247925887∣1+3^1723).trans shift)
  have member669371 : 669371∈P := child 669371 (by norm_num) (by decide) (outside (by decide)) 6987247925887 member6987247925887 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 669371 member669371 (by decide +kernel)

theorem excludes_1724 : Obstructs 1724 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3449 : 3449∈P := seed 3449 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3449∣1+3^1724).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 3449 member3449 (by decide +kernel)

theorem excludes_1726 : Obstructs 1726 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member636632347558157 : 636632347558157∈P := seed 636632347558157 pr_636632347558157 (by decide) (outside (by decide)) ((by decide +kernel : 636632347558157∣1+3^1726).trans shift)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 636632347558157 member636632347558157 (by decide +kernel)

theorem excludes_1731 : Obstructs 1731 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3463 : 3463∈P := seed 3463 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3463∣1+3^1731).trans shift)
  have member433 : 433∈P := child 433 (by norm_num) (by decide) (outside (by decide)) 3463 member3463 (by decide +kernel)
  exact mixed 7 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 7∣1+3^1731).trans shift) 433 member433 (by decide +kernel)

theorem excludes_1732 : Obstructs 1732 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member329081 : 329081∈P := seed 329081 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 329081∣1+3^1732).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 329081 member329081 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1732).trans shift)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1733 : Obstructs 1733 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member10399 : 10399∈P := seed 10399 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 10399∣1+3^1733).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 10399 member10399 (by decide +kernel)

theorem excludes_1753 : Obstructs 1753 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member656366176549 : 656366176549∈P := seed 656366176549 pr_656366176549 (by decide) (outside (by decide)) ((by decide +kernel : 656366176549∣1+3^1753).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 656366176549 member656366176549 (by decide +kernel)

theorem excludes_1754 : Obstructs 1754 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member52430569 : 52430569∈P := seed 52430569 pr_52430569 (by decide) (outside (by decide)) ((by decide +kernel : 52430569∣1+3^1754).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1754).trans shift) 52430569 member52430569 (by decide +kernel)

theorem excludes_1762 : Obstructs 1762 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1409964484596848034116453549 : 1409964484596848034116453549∈P := seed 1409964484596848034116453549 pr_1409964484596848034116453549 (by decide) (outside (by decide)) ((by decide +kernel : 1409964484596848034116453549∣1+3^1762).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1409964484596848034116453549 member1409964484596848034116453549 (by decide +kernel)

theorem excludes_1766 : Obstructs 1766 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3533 : 3533∈P := seed 3533 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3533∣1+3^1766).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 3533 member3533 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1766).trans shift) 19 member19 (by decide +kernel)

theorem excludes_1772 : Obstructs 1772 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member46073 : 46073∈P := seed 46073 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 46073∣1+3^1772).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1772).trans shift)
  exact (by decide : 46073≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 46073 member46073 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1774 : Obstructs 1774 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member160000609 : 160000609∈P := seed 160000609 pr_160000609 (by decide) (outside (by decide)) ((by decide +kernel : 160000609∣1+3^1774).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1774).trans shift) 160000609 member160000609 (by decide +kernel)

theorem excludes_1783 : Obstructs 1783 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member42793 : 42793∈P := seed 42793 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 42793∣1+3^1783).trans shift)
  have member21397 : 21397∈P := child 21397 (by norm_num) (by decide) (outside (by decide)) 42793 member42793 (by decide +kernel)
  have member823 : 823∈P := child 823 (by norm_num) (by decide) (outside (by decide)) 21397 member21397 (by decide +kernel)
  have member103 : 103∈P := child 103 (by norm_num) (by decide) (outside (by decide)) 823 member823 (by decide +kernel)
  exact (by decide : 103≠21397) (unique 13 (by norm_num) (by decide) (outside (by decide)) 103 member103 21397 member21397 (by decide +kernel) (by decide +kernel))

theorem excludes_1787 : Obstructs 1787 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member248693871246439 : 248693871246439∈P := seed 248693871246439 pr_248693871246439 (by decide) (outside (by decide)) ((by decide +kernel : 248693871246439∣1+3^1787).trans shift)
  have member29453 : 29453∈P := child 29453 (by norm_num) (by decide) (outside (by decide)) 248693871246439 member248693871246439 (by decide +kernel)
  have member4909 : 4909∈P := child 4909 (by norm_num) (by decide) (outside (by decide)) 29453 member29453 (by decide +kernel)
  exact (by decide : 4909≠248693871246439) (unique 5 (by norm_num) (by decide) (outside (by decide)) 4909 member4909 248693871246439 member248693871246439 (by decide +kernel) (by decide +kernel))

theorem excludes_1789 : Obstructs 1789 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member726298635724247560213 : 726298635724247560213∈P := seed 726298635724247560213 pr_726298635724247560213 (by decide) (outside (by decide)) ((by decide +kernel : 726298635724247560213∣1+3^1789).trans shift)
  have member691 : 691∈P := child 691 (by norm_num) (by decide) (outside (by decide)) 726298635724247560213 member726298635724247560213 (by decide +kernel)
  have member173 : 173∈P := child 173 (by norm_num) (by decide) (outside (by decide)) 691 member691 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 173 member173 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 726298635724247560213 member726298635724247560213 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact (by decide : 29≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 member29 19 member19 (by decide +kernel) (by decide +kernel))

theorem excludes_1796 : Obstructs 1796 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3593 : 3593∈P := seed 3593 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3593∣1+3^1796).trans shift)
  have member599 : 599∈P := child 599 (by norm_num) (by decide) (outside (by decide)) 3593 member3593 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 599 member599 (by decide +kernel)

theorem excludes_1801 : Obstructs 1801 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member57821512027 : 57821512027∈P := seed 57821512027 pr_57821512027 (by decide) (outside (by decide)) ((by decide +kernel : 57821512027∣1+3^1801).trans shift)
  have member5987 : 5987∈P := child 5987 (by norm_num) (by decide) (outside (by decide)) 57821512027 member57821512027 (by decide +kernel)
  have member499 : 499∈P := child 499 (by norm_num) (by decide) (outside (by decide)) 5987 member5987 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 499 member499 (by decide +kernel)

theorem excludes_1814 : Obstructs 1814 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4596677 : 4596677∈P := seed 4596677 pr_4596677 (by decide) (outside (by decide)) ((by decide +kernel : 4596677∣1+3^1814).trans shift)
  have member255371 : 255371∈P := child 255371 (by norm_num) (by decide) (outside (by decide)) 4596677 member4596677 (by decide +kernel)
  have member1637 : 1637∈P := child 1637 (by norm_num) (by decide) (outside (by decide)) 255371 member255371 (by decide +kernel)
  exact (by decide : 1637≠255371) (unique 13 (by norm_num) (by decide) (outside (by decide)) 1637 member1637 255371 member255371 (by decide +kernel) (by decide +kernel))

theorem excludes_1822 : Obstructs 1822 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member167587561 : 167587561∈P := seed 167587561 pr_167587561 (by decide) (outside (by decide)) ((by decide +kernel : 167587561∣1+3^1822).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 167587561 member167587561 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1822).trans shift) 19 member19 (by decide +kernel)

theorem excludes_1828 : Obstructs 1828 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member21937 : 21937∈P := seed 21937 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 21937∣1+3^1828).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1828).trans shift)
  exact (by decide : 21937≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 21937 member21937 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1831 : Obstructs 1831 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member967552023902948327226541 : 967552023902948327226541∈P := seed 967552023902948327226541 pr_967552023902948327226541 (by decide) (outside (by decide)) ((by decide +kernel : 967552023902948327226541∣1+3^1831).trans shift)
  have member17144587 : 17144587∈P := child 17144587 pr_17144587 (by decide) (outside (by decide)) 967552023902948327226541 member967552023902948327226541 (by decide +kernel)
  have member4286147 : 4286147∈P := child 4286147 pr_4286147 (by decide) (outside (by decide)) 17144587 member17144587 (by decide +kernel)
  have member357179 : 357179∈P := child 357179 (by norm_num) (by decide) (outside (by decide)) 4286147 member4286147 (by decide +kernel)
  have member5953 : 5953∈P := child 5953 (by norm_num) (by decide) (outside (by decide)) 357179 member357179 (by decide +kernel)
  have member229 : 229∈P := child 229 (by norm_num) (by decide) (outside (by decide)) 5953 member5953 (by decide +kernel)
  exact (by decide : 229≠357179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 229 member229 357179 member357179 (by decide +kernel) (by decide +kernel))

theorem excludes_1838 : Obstructs 1838 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3677 : 3677∈P := seed 3677 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3677∣1+3^1838).trans shift)
  have member613 : 613∈P := child 613 (by norm_num) (by decide) (outside (by decide)) 3677 member3677 (by decide +kernel)
  have member307 : 307∈P := child 307 (by norm_num) (by decide) (outside (by decide)) 613 member613 (by decide +kernel)
  have member113957 : 113957∈P := seed 113957 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 113957∣1+3^1838).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 113957 member113957 (by decide +kernel)
  exact (by decide : 307≠13) (unique 7 (by norm_num) (by decide) (outside (by decide)) 307 member307 13 member13 (by decide +kernel) (by decide +kernel))

theorem excludes_1844 : Obstructs 1844 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member367811617 : 367811617∈P := seed 367811617 pr_367811617 (by decide) (outside (by decide)) ((by decide +kernel : 367811617∣1+3^1844).trans shift)
  have member12781 : 12781∈P := child 12781 (by norm_num) (by decide) (outside (by decide)) 367811617 member367811617 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1844).trans shift)
  exact (by decide : 12781≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 12781 member12781 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1847 : Obstructs 1847 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member33247 : 33247∈P := seed 33247 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 33247∣1+3^1847).trans shift)
  have member1039 : 1039∈P := child 1039 (by norm_num) (by decide) (outside (by decide)) 33247 member33247 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 1039 member1039 (by decide +kernel)
  have member11083 : 11083∈P := seed 11083 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 11083∣1+3^1847).trans shift)
  have member163 : 163∈P := child 163 (by norm_num) (by decide) (outside (by decide)) 11083 member11083 (by decide +kernel)
  have member41 : 41∈P := child 41 (by norm_num) (by decide) (outside (by decide)) 163 member163 (by decide +kernel)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1852 : Obstructs 1852 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member14141348065551419616688753 : 14141348065551419616688753∈P := seed 14141348065551419616688753 pr_14141348065551419616688753 (by decide) (outside (by decide)) ((by decide +kernel : 14141348065551419616688753∣1+3^1852).trans shift)
  have member13069637768531811105997 : 13069637768531811105997∈P := child 13069637768531811105997 pr_13069637768531811105997 (by decide) (outside (by decide)) 14141348065551419616688753 member14141348065551419616688753 (by decide +kernel)
  have member587 : 587∈P := child 587 (by norm_num) (by decide) (outside (by decide)) 13069637768531811105997 member13069637768531811105997 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 587 member587 (by decide +kernel)

theorem excludes_1861 : Obstructs 1861 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member176018423311 : 176018423311∈P := seed 176018423311 pr_176018423311 (by decide) (outside (by decide)) ((by decide +kernel : 176018423311∣1+3^1861).trans shift)
  have member14897 : 14897∈P := child 14897 (by norm_num) (by decide) (outside (by decide)) 176018423311 member176018423311 (by decide +kernel)
  have member40979221 : 40979221∈P := seed 40979221 pr_40979221 (by decide) (outside (by decide)) ((by decide +kernel : 40979221∣1+3^1861).trans shift)
  have member20489611 : 20489611∈P := child 20489611 pr_20489611 (by decide) (outside (by decide)) 40979221 member40979221 (by decide +kernel)
  exact (by decide : 14897≠20489611) (unique 13 (by norm_num) (by decide) (outside (by decide)) 14897 member14897 20489611 member20489611 (by decide +kernel) (by decide +kernel))

theorem excludes_1867 : Obstructs 1867 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member46867050823 : 46867050823∈P := seed 46867050823 pr_46867050823 (by decide) (outside (by decide)) ((by decide +kernel : 46867050823∣1+3^1867).trans shift)
  have member231859 : 231859∈P := child 231859 (by norm_num) (by decide) (outside (by decide)) 46867050823 member46867050823 (by decide +kernel)
  have member11593 : 11593∈P := child 11593 (by norm_num) (by decide) (outside (by decide)) 231859 member231859 (by decide +kernel)
  exact (by decide : 11593≠46867050823) (unique 11 (by norm_num) (by decide) (outside (by decide)) 11593 member11593 46867050823 member46867050823 (by decide +kernel) (by decide +kernel))

theorem excludes_1868 : Obstructs 1868 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1188049 : 1188049∈P := seed 1188049 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1188049∣1+3^1868).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1188049 member1188049 (by decide +kernel)

theorem excludes_1873 : Obstructs 1873 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member123619 : 123619∈P := seed 123619 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 123619∣1+3^1873).trans shift)
  have member883 : 883∈P := child 883 (by norm_num) (by decide) (outside (by decide)) 123619 member123619 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 883 member883 (by decide +kernel)
  exact (by decide : 13≠123619) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 123619 member123619 (by decide +kernel) (by decide +kernel))

theorem excludes_1874 : Obstructs 1874 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member57411324816786581 : 57411324816786581∈P := seed 57411324816786581 pr_57411324816786581 (by decide) (outside (by decide)) ((by decide +kernel : 57411324816786581∣1+3^1874).trans shift)
  have member9568554136131097 : 9568554136131097∈P := child 9568554136131097 pr_9568554136131097 (by decide) (outside (by decide)) 57411324816786581 member57411324816786581 (by decide +kernel)
  have member4784277068065549 : 4784277068065549∈P := child 4784277068065549 pr_4784277068065549 (by decide) (outside (by decide)) 9568554136131097 member9568554136131097 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 4784277068065549 member4784277068065549 (by decide +kernel)

theorem excludes_1877 : Obstructs 1877 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member11061323243799403 : 11061323243799403∈P := seed 11061323243799403 pr_11061323243799403 (by decide) (outside (by decide)) ((by decide +kernel : 11061323243799403∣1+3^1877).trans shift)
  have member186456126421 : 186456126421∈P := child 186456126421 pr_186456126421 (by decide) (outside (by decide)) 11061323243799403 member11061323243799403 (by decide +kernel)
  have member340061 : 340061∈P := child 340061 (by norm_num) (by decide) (outside (by decide)) 186456126421 member186456126421 (by decide +kernel)
  exact square 19 (by norm_num) (by decide) (outside (by decide)) 340061 member340061 (by decide +kernel)

theorem excludes_1879 : Obstructs 1879 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member110103502551811 : 110103502551811∈P := seed 110103502551811 pr_110103502551811 (by decide) (outside (by decide)) ((by decide +kernel : 110103502551811∣1+3^1879).trans shift)
  have member1483 : 1483∈P := child 1483 (by norm_num) (by decide) (outside (by decide)) 110103502551811 member110103502551811 (by decide +kernel)
  exact (by decide : 1483≠110103502551811) (unique 7 (by norm_num) (by decide) (outside (by decide)) 1483 member1483 110103502551811 member110103502551811 (by decide +kernel) (by decide +kernel))

theorem excludes_1882 : Obstructs 1882 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member406513 : 406513∈P := seed 406513 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 406513∣1+3^1882).trans shift)
  have member439 : 439∈P := child 439 (by norm_num) (by decide) (outside (by decide)) 406513 member406513 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1882).trans shift) 439 member439 (by decide +kernel)

theorem excludes_1889 : Obstructs 1889 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member4889566939 : 4889566939∈P := seed 4889566939 pr_4889566939 (by decide) (outside (by decide)) ((by decide +kernel : 4889566939∣1+3^1889).trans shift)
  have member22669 : 22669∈P := seed 22669 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 22669∣1+3^1889).trans shift)
  exact (by decide : 4889566939≠22669) (unique 5 (by norm_num) (by decide) (outside (by decide)) 4889566939 member4889566939 22669 member22669 (by decide +kernel) (by decide +kernel))

theorem excludes_1906 : Obstructs 1906 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member72317467784668609 : 72317467784668609∈P := seed 72317467784668609 pr_72317467784668609 (by decide) (outside (by decide)) ((by decide +kernel : 72317467784668609∣1+3^1906).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1906).trans shift) 72317467784668609 member72317467784668609 (by decide +kernel)

theorem excludes_1907 : Obstructs 1907 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member768980089280629 : 768980089280629∈P := seed 768980089280629 pr_768980089280629 (by decide) (outside (by decide)) ((by decide +kernel : 768980089280629∣1+3^1907).trans shift)
  have member6868427 : 6868427∈P := child 6868427 pr_6868427 (by decide) (outside (by decide)) 768980089280629 member768980089280629 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 6868427 member6868427 (by decide +kernel)

theorem excludes_1913 : Obstructs 1913 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member137737 : 137737∈P := seed 137737 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 137737∣1+3^1913).trans shift)
  have member1129 : 1129∈P := child 1129 (by norm_num) (by decide) (outside (by decide)) 137737 member137737 (by decide +kernel)
  have member113 : 113∈P := child 113 (by norm_num) (by decide) (outside (by decide)) 1129 member1129 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 113 member113 (by decide +kernel)
  exact (by decide : 19≠1129) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 1129 member1129 (by decide +kernel) (by decide +kernel))

theorem excludes_1916 : Obstructs 1916 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2358286520017 : 2358286520017∈P := seed 2358286520017 pr_2358286520017 (by decide) (outside (by decide)) ((by decide +kernel : 2358286520017∣1+3^1916).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 2358286520017 member2358286520017 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1916).trans shift)
  exact (by decide : 13≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1931 : Obstructs 1931 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member557356117 : 557356117∈P := seed 557356117 pr_557356117 (by decide) (outside (by decide)) ((by decide +kernel : 557356117∣1+3^1931).trans shift)
  have member1490257 : 1490257∈P := child 1490257 (by norm_num) (by decide) (outside (by decide)) 557356117 member557356117 (by decide +kernel)
  exact (by decide : 1490257≠557356117) (unique 11 (by norm_num) (by decide) (outside (by decide)) 1490257 member1490257 557356117 member557356117 (by decide +kernel) (by decide +kernel))

theorem excludes_1933 : Obstructs 1933 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member23197 : 23197∈P := seed 23197 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 23197∣1+3^1933).trans shift)
  have member1657 : 1657∈P := child 1657 (by norm_num) (by decide) (outside (by decide)) 23197 member23197 (by decide +kernel)
  have member829 : 829∈P := child 829 (by norm_num) (by decide) (outside (by decide)) 1657 member1657 (by decide +kernel)
  have member83 : 83∈P := child 83 (by norm_num) (by decide) (outside (by decide)) 829 member829 (by decide +kernel)
  exact (by decide : 83≠23197) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 member83 23197 member23197 (by decide +kernel) (by decide +kernel))

theorem excludes_1934 : Obstructs 1934 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member23209 : 23209∈P := seed 23209 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 23209∣1+3^1934).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1934).trans shift) 23209 member23209 (by decide +kernel)

theorem excludes_1942 : Obstructs 1942 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member182549 : 182549∈P := seed 182549 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 182549∣1+3^1942).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 182549 member182549 (by decide +kernel)

theorem excludes_1948 : Obstructs 1948 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member72839617 : 72839617∈P := seed 72839617 pr_72839617 (by decide) (outside (by decide)) ((by decide +kernel : 72839617∣1+3^1948).trans shift)
  have member3313 : 3313∈P := child 3313 (by norm_num) (by decide) (outside (by decide)) 72839617 member72839617 (by decide +kernel)
  have member1657 : 1657∈P := child 1657 (by norm_num) (by decide) (outside (by decide)) 3313 member3313 (by decide +kernel)
  have member829 : 829∈P := child 829 (by norm_num) (by decide) (outside (by decide)) 1657 member1657 (by decide +kernel)
  have member83 : 83∈P := child 83 (by norm_num) (by decide) (outside (by decide)) 829 member829 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1948).trans shift)
  exact (by decide : 83≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 member83 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1949 : Obstructs 1949 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member297921103326430807 : 297921103326430807∈P := seed 297921103326430807 pr_297921103326430807 (by decide) (outside (by decide)) ((by decide +kernel : 297921103326430807∣1+3^1949).trans shift)
  have member57139 : 57139∈P := child 57139 (by norm_num) (by decide) (outside (by decide)) 297921103326430807 member297921103326430807 (by decide +kernel)
  have member2857 : 2857∈P := child 2857 (by norm_num) (by decide) (outside (by decide)) 57139 member57139 (by decide +kernel)
  have member1429 : 1429∈P := child 1429 (by norm_num) (by decide) (outside (by decide)) 2857 member2857 (by decide +kernel)
  exact (by decide : 1429≠57139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1429 member1429 57139 member57139 (by decide +kernel) (by decide +kernel))

theorem excludes_1954 : Obstructs 1954 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member19541 : 19541∈P := seed 19541 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 19541∣1+3^1954).trans shift)
  have member3257 : 3257∈P := child 3257 (by norm_num) (by decide) (outside (by decide)) 19541 member19541 (by decide +kernel)
  have member181 : 181∈P := child 181 (by norm_num) (by decide) (outside (by decide)) 3257 member3257 (by decide +kernel)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 181 member181 (by decide +kernel)
  exact (by decide : 13≠181) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 181 member181 (by decide +kernel) (by decide +kernel))

theorem excludes_1964 : Obstructs 1964 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1512281 : 1512281∈P := seed 1512281 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1512281∣1+3^1964).trans shift)
  have member307 : 307∈P := child 307 (by norm_num) (by decide) (outside (by decide)) 1512281 member1512281 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^1964).trans shift)
  exact (by decide : 307≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 307 member307 41 member41 (by decide +kernel) (by decide +kernel))

theorem excludes_1966 : Obstructs 1966 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member19661 : 19661∈P := seed 19661 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 19661∣1+3^1966).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 19661 member19661 (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1966).trans shift) 29 member29 (by decide +kernel)

theorem excludes_1973 : Obstructs 1973 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member93638581 : 93638581∈P := seed 93638581 pr_93638581 (by decide) (outside (by decide)) ((by decide +kernel : 93638581∣1+3^1973).trans shift)
  have member193 : 193∈P := child 193 (by norm_num) (by decide) (outside (by decide)) 93638581 member93638581 (by decide +kernel)
  have member97 : 97∈P := child 97 (by norm_num) (by decide) (outside (by decide)) 193 member193 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 member97 (by decide +kernel)

theorem excludes_1979 : Obstructs 1979 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member62896579 : 62896579∈P := seed 62896579 pr_62896579 (by decide) (outside (by decide)) ((by decide +kernel : 62896579∣1+3^1979).trans shift)
  have member3144829 : 3144829∈P := child 3144829 pr_3144829 (by decide) (outside (by decide)) 62896579 member62896579 (by decide +kernel)
  exact (by decide : 3144829≠62896579) (unique 5 (by norm_num) (by decide) (outside (by decide)) 3144829 member3144829 62896579 member62896579 (by decide +kernel) (by decide +kernel))

theorem excludes_1982 : Obstructs 1982 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member32530922761 : 32530922761∈P := seed 32530922761 pr_32530922761 (by decide) (outside (by decide)) ((by decide +kernel : 32530922761∣1+3^1982).trans shift)
  have member241 : 241∈P := child 241 (by norm_num) (by decide) (outside (by decide)) 32530922761 member32530922761 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 member241 (by decide +kernel)

theorem excludes_1987 : Obstructs 1987 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member88257028063 : 88257028063∈P := seed 88257028063 pr_88257028063 (by decide) (outside (by decide)) ((by decide +kernel : 88257028063∣1+3^1987).trans shift)
  have member1259 : 1259∈P := child 1259 (by norm_num) (by decide) (outside (by decide)) 88257028063 member88257028063 (by decide +kernel)
  have member166909 : 166909∈P := seed 166909 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 166909∣1+3^1987).trans shift)
  exact (by decide : 1259≠166909) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1259 member1259 166909 member166909 (by decide +kernel) (by decide +kernel))

theorem excludes_1993 : Obstructs 1993 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member486764200222453 : 486764200222453∈P := seed 486764200222453 pr_486764200222453 (by decide) (outside (by decide)) ((by decide +kernel : 486764200222453∣1+3^1993).trans shift)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 486764200222453 member486764200222453 (by decide +kernel)

theorem excludes_1994 : Obstructs 1994 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member3989 : 3989∈P := seed 3989 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 3989∣1+3^1994).trans shift)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1994).trans shift) 3989 member3989 (by decide +kernel)

theorem excludes_1996 : Obstructs 1996 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member19961 : 19961∈P := seed 19961 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 19961∣1+3^1996).trans shift)
  have member1109 : 1109∈P := child 1109 (by norm_num) (by decide) (outside (by decide)) 19961 member19961 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 1109 member1109 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact (by decide : 19≠1109) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 1109 member1109 (by decide +kernel) (by decide +kernel))

theorem excludes_1997 : Obstructs 1997 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member42224123781440833 : 42224123781440833∈P := seed 42224123781440833 pr_42224123781440833 (by decide) (outside (by decide)) ((by decide +kernel : 42224123781440833∣1+3^1997).trans shift)
  have member443 : 443∈P := child 443 (by norm_num) (by decide) (outside (by decide)) 42224123781440833 member42224123781440833 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 443 member443 (by decide +kernel)
  have member1643345675311 : 1643345675311∈P := child 1643345675311 pr_1643345675311 (by decide) (outside (by decide)) 42224123781440833 member42224123781440833 (by decide +kernel)
  exact (by decide : 37≠1643345675311) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 1643345675311 member1643345675311 (by decide +kernel) (by decide +kernel))

theorem excludes_1999 : Obstructs 1999 := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member10602811969987 : 10602811969987∈P := seed 10602811969987 pr_10602811969987 (by decide) (outside (by decide)) ((by decide +kernel : 10602811969987∣1+3^1999).trans shift)
  exact square 17 (by norm_num) (by decide) (outside (by decide)) 10602811969987 member10602811969987 (by decide +kernel)

def excluded : List ℕ := [1004,1006,1013,1018,1019,1021,1024,1028,1031,1033,1039,1042,1046,1049,1051,1052,1061,1069,1076,1077,1082,1084,1087,1091,1093,1103,1108,1109,1114,1117,1123,1124,1126,1129,1138,1142,1151,1154,1163,1171,1174,1181,1186,1187,1193,1198,1201,1202,1213,1214,1217,1226,1228,1229,1231,1234,1237,1238,1249,1252,1259,1262,1268,1277,1279,1282,1283,1286,1289,1291,1294,1297,1303,1307,1318,1319,1321,1322,1327,1346,1348,1361,1367,1373,1381,1382,1388,1396,1399,1402,1409,1412,1418,1427,1429,1433,1436,1438,1439,1447,1451,1453,1454,1461,1468,1471,1478,1481,1486,1487,1492,1493,1497,1499,1502,1511,1514,1516,1522,1523,1531,1532,1538,1543,1549,1553,1559,1567,1574,1583,1588,1594,1604,1607,1609,1613,1618,1619,1621,1622,1627,1636,1642,1654,1657,1658,1667,1669,1678,1684,1693,1697,1699,1706,1709,1714,1721,1723,1724,1726,1731,1732,1733,1753,1754,1762,1766,1772,1774,1783,1787,1789,1796,1801,1814,1822,1828,1831,1838,1844,1847,1852,1861,1867,1868,1873,1874,1877,1879,1882,1889,1906,1907,1913,1916,1931,1933,1934,1942,1948,1949,1954,1964,1966,1973,1979,1982,1987,1993,1994,1996,1997,1999]

theorem table_sound {d : ℕ} (member : d∈excluded) : Obstructs d := by
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_1004
  · exact excludes_1006
  · exact excludes_1013
  · exact excludes_1018
  · exact excludes_1019
  · exact excludes_1021
  · exact excludes_1024
  · exact excludes_1028
  · exact excludes_1031
  · exact excludes_1033
  · exact excludes_1039
  · exact excludes_1042
  · exact excludes_1046
  · exact excludes_1049
  · exact excludes_1051
  · exact excludes_1052
  · exact excludes_1061
  · exact excludes_1069
  · exact excludes_1076
  · exact excludes_1077
  · exact excludes_1082
  · exact excludes_1084
  · exact excludes_1087
  · exact excludes_1091
  · exact excludes_1093
  · exact excludes_1103
  · exact excludes_1108
  · exact excludes_1109
  · exact excludes_1114
  · exact excludes_1117
  · exact excludes_1123
  · exact excludes_1124
  · exact excludes_1126
  · exact excludes_1129
  · exact excludes_1138
  · exact excludes_1142
  · exact excludes_1151
  · exact excludes_1154
  · exact excludes_1163
  · exact excludes_1171
  · exact excludes_1174
  · exact excludes_1181
  · exact excludes_1186
  · exact excludes_1187
  · exact excludes_1193
  · exact excludes_1198
  · exact excludes_1201
  · exact excludes_1202
  · exact excludes_1213
  · exact excludes_1214
  · exact excludes_1217
  · exact excludes_1226
  · exact excludes_1228
  · exact excludes_1229
  · exact excludes_1231
  · exact excludes_1234
  · exact excludes_1237
  · exact excludes_1238
  · exact excludes_1249
  · exact excludes_1252
  · exact excludes_1259
  · exact excludes_1262
  · exact excludes_1268
  · exact excludes_1277
  · exact excludes_1279
  · exact excludes_1282
  · exact excludes_1283
  · exact excludes_1286
  · exact excludes_1289
  · exact excludes_1291
  · exact excludes_1294
  · exact excludes_1297
  · exact excludes_1303
  · exact excludes_1307
  · exact excludes_1318
  · exact excludes_1319
  · exact excludes_1321
  · exact excludes_1322
  · exact excludes_1327
  · exact excludes_1346
  · exact excludes_1348
  · exact excludes_1361
  · exact excludes_1367
  · exact excludes_1373
  · exact excludes_1381
  · exact excludes_1382
  · exact excludes_1388
  · exact excludes_1396
  · exact excludes_1399
  · exact excludes_1402
  · exact excludes_1409
  · exact excludes_1412
  · exact excludes_1418
  · exact excludes_1427
  · exact excludes_1429
  · exact excludes_1433
  · exact excludes_1436
  · exact excludes_1438
  · exact excludes_1439
  · exact excludes_1447
  · exact excludes_1451
  · exact excludes_1453
  · exact excludes_1454
  · exact excludes_1461
  · exact excludes_1468
  · exact excludes_1471
  · exact excludes_1478
  · exact excludes_1481
  · exact excludes_1486
  · exact excludes_1487
  · exact excludes_1492
  · exact excludes_1493
  · exact excludes_1497
  · exact excludes_1499
  · exact excludes_1502
  · exact excludes_1511
  · exact excludes_1514
  · exact excludes_1516
  · exact excludes_1522
  · exact excludes_1523
  · exact excludes_1531
  · exact excludes_1532
  · exact excludes_1538
  · exact excludes_1543
  · exact excludes_1549
  · exact excludes_1553
  · exact excludes_1559
  · exact excludes_1567
  · exact excludes_1574
  · exact excludes_1583
  · exact excludes_1588
  · exact excludes_1594
  · exact excludes_1604
  · exact excludes_1607
  · exact excludes_1609
  · exact excludes_1613
  · exact excludes_1618
  · exact excludes_1619
  · exact excludes_1621
  · exact excludes_1622
  · exact excludes_1627
  · exact excludes_1636
  · exact excludes_1642
  · exact excludes_1654
  · exact excludes_1657
  · exact excludes_1658
  · exact excludes_1667
  · exact excludes_1669
  · exact excludes_1678
  · exact excludes_1684
  · exact excludes_1693
  · exact excludes_1697
  · exact excludes_1699
  · exact excludes_1706
  · exact excludes_1709
  · exact excludes_1714
  · exact excludes_1721
  · exact excludes_1723
  · exact excludes_1724
  · exact excludes_1726
  · exact excludes_1731
  · exact excludes_1732
  · exact excludes_1733
  · exact excludes_1753
  · exact excludes_1754
  · exact excludes_1762
  · exact excludes_1766
  · exact excludes_1772
  · exact excludes_1774
  · exact excludes_1783
  · exact excludes_1787
  · exact excludes_1789
  · exact excludes_1796
  · exact excludes_1801
  · exact excludes_1814
  · exact excludes_1822
  · exact excludes_1828
  · exact excludes_1831
  · exact excludes_1838
  · exact excludes_1844
  · exact excludes_1847
  · exact excludes_1852
  · exact excludes_1861
  · exact excludes_1867
  · exact excludes_1868
  · exact excludes_1873
  · exact excludes_1874
  · exact excludes_1877
  · exact excludes_1879
  · exact excludes_1882
  · exact excludes_1889
  · exact excludes_1906
  · exact excludes_1907
  · exact excludes_1913
  · exact excludes_1916
  · exact excludes_1931
  · exact excludes_1933
  · exact excludes_1934
  · exact excludes_1942
  · exact excludes_1948
  · exact excludes_1949
  · exact excludes_1954
  · exact excludes_1964
  · exact excludes_1966
  · exact excludes_1973
  · exact excludes_1979
  · exact excludes_1982
  · exact excludes_1987
  · exact excludes_1993
  · exact excludes_1994
  · exact excludes_1996
  · exact excludes_1997
  · exact excludes_1999
end OMA.DoubleCounts
#print axioms OMA.DoubleCounts.table_sound
