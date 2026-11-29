import DayFastP072
import DayFastP074

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate225 : State := ⟨1202743,[43, 1663, 6007, 16381, 131071, 507901, 1202743],0,52420633050029185896979335957259943166971543553193976987038016257004666880,26222314257730175686997799614909861651136117547848644393859266801076918215⟩
theorem qchecked225 : QuickCertified qstate225 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate225 (by decide +kernel)

def qstate226 : State := ⟨150343,[31, 43, 1663, 6007, 16381, 131071, 150343],0,337907243701627733935267812797534908872032328455427194880,169032099063096779721476098176300298194476679491589909755⟩
private def qstop226 (s : State) := decide (s ∈ [qstate218,qstate224,qstate225])
private theorem qsaved226 (s : State) (h : qstop226 s=true) : QuickCertified s := by
  simp only [qstop226, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked218
  · subst s; exact qchecked224
  · subst s; exact qchecked225
theorem qchecked226 : QuickCertified qstate226 := quickReplay qstop226 qsaved226 44 qstate226 (by decide +kernel)

def qstate227 : State := ⟨8191,[31, 37, 43, 127, 1663, 6007, 8191],0,5926248930944557605068596303626240,2965197387083192783030489293147835⟩
private def qstop227 (s : State) := decide (s ∈ [qstate226])
private theorem qsaved227 (s : State) (h : qstop227 s=true) : QuickCertified s := by
  simp only [qstop227, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked226
theorem qchecked227 : QuickCertified qstate227 := quickReplay qstop227 qsaved227 44 qstate227 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked227
