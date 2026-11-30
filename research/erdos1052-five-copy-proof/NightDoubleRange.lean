import NightDoubleGrid
import DoubleCurve1546Part19
import DoubleCurve1579Part18
import DoubleCurve1741Part19

/-! Three additional certified seed primes close the range check through 2,000. -/
namespace OMA.DoubleCounts
open OMA.KiloCounts (Obstructs power_divides)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem exclude_1546 : Obstructs 1546 := by
  intro m e P pr eq shift
  let seedPrime : ℕ := 42604924163169206333202940175874762728391768202522030200237644377766403941464373606508415130398013574960768014224284589462904426986411618564388197689211212449366125894971360438063282804870202120058118516744590369851910931535929924757018191897437446751240063312907617500427127168100036393109712805831115211858547454777422624652893420910782911057832966235381796106782807709137200295134134499947541605423687189416200979488256450990991145318515028466428061333660198248916770155284294556560533792042707577162328441230008838899866998331734326782915369791738323268847749349516229991702157366209538416949609816669422945717688689210456889682482050526350196512383880583828746660108293581369329434960657277397752693032353966187187383333014145016593
  have prime : seedPrime.Prime := OMA.CurveCounts.Curve1546Row00
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,_,seed,mixed⟩ := facts pr fixed eq
  have root : seedPrime∈P := seed seedPrime prime (by decide) (outside (by decide)) ((by decide +kernel : seedPrime∣1+3^1546).trans shift)
  have first : 4889∈P := child 4889 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  exact mixed 5 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5∣1+3^1546).trans shift) 4889 first (by decide +kernel)

theorem exclude_1579 : Obstructs 1579 := by
  intro m e P pr eq shift
  let seedPrime : ℕ := 592108384641406249495805420542005987433329307572043250198929546180248600570728744066515611793904298619452965400378195676026620919697970256495740758174127498793057956331089914665405639794235106019186483917325772979111545988192392433189303404781145609259958975734292972348530772983854861054763787719226136042698263354325335693861093506752555992282263607783752398983616582453134284328316884246880768517923773330681896012824493783818462964048001946117162786986338231113885958745399023238695292900498094234573608149424847137042789133207257242304256307854964101119068970560069833964373187163255558683188658377331441624251024009820020359932897177027335993732234003561911183372456292421511227797389714069801048263920734162190757823743723690583132557369085343967
  have prime : seedPrime.Prime := OMA.CurveCounts.Curve1579Row00
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,_,seed,mixed⟩ := facts pr fixed eq
  have root : seedPrime∈P := seed seedPrime prime (by decide) (outside (by decide)) ((by decide +kernel : seedPrime∣1+3^1579).trans shift)
  have first : 139∈P := child 139 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  have second : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  exact (by decide : 139≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 139 first 19 second (by decide +kernel) (by decide +kernel))

theorem exclude_1741 : Obstructs 1741 := by
  intro m e P pr eq shift
  let seedPrime : ℕ := 116424525233883886183837337362958591485661272269062244833253301391138658843550346793678840759952301525010715028245538494809162986155925300700800354272287550897582964135778509343480121650039277333657716943760163254549628646601027958584667962773622478808451020777529670025438471320240502872089888214312617769625757000733243677431363945688567197876991925469868523486876234103285381942375769086391063411492870970769347424486624050062667097829880662258386686196602940052406735213168785673663725315395301487473242493487238462013379579696260949737608764026292681105126222725404190266256882755865407270408848197505371316927874826313163367073574791768535859937700918519246369710125517485162770659920877519398526366112794910312435835785930270546594423873633628231477014500684026654321402471782369067111262669206070123867555399288438960002101
  have prime : seedPrime.Prime := OMA.CurveCounts.Curve1741Row00
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,_,seed,mixed⟩ := facts pr fixed eq
  have root : seedPrime∈P := seed seedPrime prime (by decide) (outside (by decide)) ((by decide +kernel : seedPrime∣1+3^1741).trans shift)
  have first : 709∈P := child 709 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  have second : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) seedPrime root (by decide +kernel)
  exact (by decide : 709≠19) (unique 5 (by norm_num) (by decide) (outside (by decide)) 709 first 19 second (by decide +kernel) (by decide +kernel))

theorem avoid_three_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    n.factorization 3%3092≠1546 ∧ n.factorization 3%3158≠1579 ∧ n.factorization 3%3482≠1741 := by
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization r := fun k =>
      three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr k⟩)
    omega
  have div : 3∣n := (by decide : 3∣3^2).trans ((only 3).mpr rfl).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div,h.2.ne'⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one h mem (by decide) simple

  exact ⟨fun res => exclude_1546 pr eq (power_divides res), fun res => exclude_1579 pr eq (power_divides res), fun res => exclude_1741 pr eq (power_divides res)⟩

def remainingCounts : List ℕ := [11, 13, 19, 764, 877, 914, 953, 983, 1009, 1063, 1094, 1097, 1132, 1153, 1172, 1223, 1244, 1301, 1306, 1324, 1354, 1366, 1423, 1459, 1466, 1483, 1489, 1556, 1571, 1597, 1601, 1637, 1646, 1663, 1676, 1718, 1747, 1756, 1759, 1777, 1795, 1811, 1823, 1858, 1871, 1894, 1901, 1951]

theorem through_two_thousand {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (other : n≠90) (hi : n.factorization 3≤2000) :
    n.factorization 3∈remainingCounts := by
  obtain ⟨a,b,c⟩ := avoid_three_families h only
  have no1546 : n.factorization 3≠1546 := by omega
  have no1579 : n.factorization 3≠1579 := by omega
  have no1741 : n.factorization 3≠1741 := by omega
  have bound := survivors h only other hi
  simpa only [provisional,remainingCounts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,no1546,no1579,no1741,false_or,or_assoc] using bound

theorem count_length : remainingCounts.length=48 := by decide

end OMA.DoubleCounts
#print axioms OMA.DoubleCounts.avoid_three_families
#print axioms OMA.DoubleCounts.through_two_thousand
