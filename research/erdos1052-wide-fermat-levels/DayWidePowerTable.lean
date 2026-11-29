import DayWidePower55
import DayWidePower58
import DayWidePower61
import DayWidePower62
import DayWidePower65
import DayWidePower71
import DayWidePower73
import DayWidePower75
import DayWidePower77
import DayWidePower81
import DayWidePower83
import DayWidePower88
import DayWidePower93
import DayWidePower103
import DayWidePower107
import DayWidePower116
import DayWidePower117
import DayWidePower125
import DayWidePower144
import DayWidePower147
import DayWidePower160
import DayWidePower178
import DayWidePower184
import DayWidePower215

namespace OMA.FermatPaths.WidePowers

def required : ℕ → ℕ
  | 55 => 4
  | 58 => 1
  | 61 => 4
  | 62 => 6
  | 65 => 3
  | 71 => 2
  | 73 => 1
  | 75 => 2
  | 77 => 4
  | 81 => 4
  | 83 => 2
  | 88 => 2
  | 93 => 3
  | 103 => 1
  | 107 => 1
  | 116 => 3
  | 117 => 4
  | 125 => 1
  | 144 => 5
  | 147 => 1
  | 160 => 4
  | 178 => 8
  | 184 => 4
  | 215 => 2
  | _ => 0

theorem bounds {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (large : 2100≤z) (index : t∈Wide.levels) (level : padicValNat 2 n%(2*2^t)=2^t) :
    2^(required t)∣n.factorization z ∧
    ∃q∈n.primeFactors,(2^(required t+1)+1)*z≤q ∧ 2^(required t+1)∣q-1 := by
  have allowed := Wide.allowed h index level only
  simp only [Wide.levels,Finset.mem_insert,Finset.mem_singleton] at index
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p4179340454199820289 large (by decide) level
    have dv := multiple55 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p4179340454199820289 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p219055085875300925441 large (by decide) level
    have dv := multiple58 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p219055085875300925441 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p4057181540151185357230047233 large (by decide) level
    have dv := multiple61 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p4057181540151185357230047233 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p12857380619375557476353 large (by decide) level
    have dv := multiple62 C
    exact ⟨dv,large_terminal_prime (j:=6) h only OMA.WidePathPrimes.p12857380619375557476353 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p357393347081793620781479724788482049 large (by decide) level
    have dv := multiple65 C
    exact ⟨dv,large_terminal_prime (j:=3) h only OMA.WidePathPrimes.p357393347081793620781479724788482049 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p6450752615599935361908737 large (by decide) level
    have dv := multiple71 C
    exact ⟨dv,large_terminal_prime (j:=2) h only OMA.WidePathPrimes.p6450752615599935361908737 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p188894659314785808547841 large (by decide) level
    have dv := multiple73 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p188894659314785808547841 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p520961043404985083798310879233 large (by decide) level
    have dv := multiple75 C
    exact ⟨dv,large_terminal_prime (j:=2) h only OMA.WidePathPrimes.p520961043404985083798310879233 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p256896736668108699625062401 large (by decide) level
    have dv := multiple77 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p256896736668108699625062401 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p5241902353849032101525979137 large (by decide) level
    have dv := multiple81 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p5241902353849032101525979137 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p246947940268608417020015902258307792897 large (by decide) level
    have dv := multiple83 C
    exact ⟨dv,large_terminal_prime (j:=2) h only OMA.WidePathPrimes.p246947940268608417020015902258307792897 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p148481934042154969241780501829489000449 large (by decide) level
    have dv := multiple88 C
    exact ⟨dv,large_terminal_prime (j:=2) h only OMA.WidePathPrimes.p148481934042154969241780501829489000449 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p7316007754729683197725441917976577 large (by decide) level
    have dv := multiple93 C
    exact ⟨dv,large_terminal_prime (j:=3) h only OMA.WidePathPrimes.p7316007754729683197725441917976577 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p308096120572890968848095925369777111595921440769 large (by decide) level
    have dv := multiple103 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p308096120572890968848095925369777111595921440769 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 large (by decide) level
    have dv := multiple107 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p3346902437331832346018436558958369334886401 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p4563438810603420826872624280490561141381005313 large (by decide) level
    have dv := multiple116 C
    exact ⟨dv,large_terminal_prime (j:=3) h only OMA.WidePathPrimes.p4563438810603420826872624280490561141381005313 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p9304595970494411110326649421962412033 large (by decide) level
    have dv := multiple117 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p9304595970494411110326649421962412033 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p850705917302346158658436518579420528641 large (by decide) level
    have dv := multiple125 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p850705917302346158658436518579420528641 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p3032901347000164747248857685080177164813336577 large (by decide) level
    have dv := multiple144 C
    exact ⟨dv,large_terminal_prime (j:=5) h only OMA.WidePathPrimes.p3032901347000164747248857685080177164813336577 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 large (by decide) level
    have dv := multiple147 C
    exact ⟨dv,large_terminal_prime (j:=1) h only OMA.WidePathPrimes.p2230074519853062314153571827264836150598041600001 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl|rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p1014636747094880794614972066871046493126084253283324393917775873 large (by decide) level
    have dv := multiple160 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p1014636747094880794614972066871046493126084253283324393917775873 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p479744144560996421795040836675707785358665797968769873751310337 large (by decide) level
    have dv := multiple178 C
    exact ⟨dv,large_terminal_prime (j:=8) h only OMA.WidePathPrimes.p479744144560996421795040836675707785358665797968769873751310337 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p22953190542224652377639611826608942557783370967811443134226759681 large (by decide) level
    have dv := multiple184 C
    exact ⟨dv,large_terminal_prime (j:=4) h only OMA.WidePathPrimes.p22953190542224652377639611826608942557783370967811443134226759681 large (by decide) level (by decide) (by decide) dv⟩
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl <;> try omega
  · simp only [Wide.candidates,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at allowed
    rcases allowed with rfl|rfl <;> try omega
    have C := toCase h only OMA.WidePathPrimes.p6763365995538079644113691573900682504384080816814065022974359599316993 large (by decide) level
    have dv := multiple215 C
    exact ⟨dv,large_terminal_prime (j:=2) h only OMA.WidePathPrimes.p6763365995538079644113691573900682504384080816814065022974359599316993 large (by decide) level (by decide) (by decide) dv⟩

end OMA.FermatPaths.WidePowers
#print axioms OMA.FermatPaths.WidePowers.bounds
