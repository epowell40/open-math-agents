import DayFastP289

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate870 : State := ⟨566911,[31, 16381, 18541, 131071, 524287, 566911],1,1495621216333206030421553318607265782311690604380160,748152562352329594462156250809760120065410913810315⟩
private def qstop870 (s : State) := decide (s ∈ [qstate869])
private theorem qsaved870 (s : State) (h : qstop870 s=true) : QuickCertified s := by
  simp only [qstop870, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked869
theorem qchecked870 : QuickCertified qstate870 := quickReplay qstop870 qsaved870 44 qstate870 (by decide +kernel)

def qstate871 : State := ⟨2373247,[31, 43, 103, 16381, 131071, 524287, 2373247],1,6261077663588614362168891415736580462822545833328640,3131974550052793389206646079835301794576002679375755⟩
theorem qchecked871 : QuickCertified qstate871 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate871 (by decide +kernel)

def qstate872 : State := ⟨9492991,[103, 16381, 1048573, 2729983, 4194271, 9492991],1,300694067651384054587434558410970674953060802006746275611559117056901120,150415798654761408075437700202646183485437595742002216209864727509254335⟩
theorem qchecked872 : QuickCertified qstate872 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate872 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked872
