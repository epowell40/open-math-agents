import DayFastP194
import DayFastP197
import DayFastP198
import DayFastP199
import DayFastP200

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate603 : State := ⟨1048573,[43, 127, 8191, 9343, 131071, 210943, 253951, 1048573],1,4558617970180615615019690816568633193695523589712940892160,2280351442981127885876950046579545954527811228222920112855⟩
private def qstop603 (s : State) := decide (s ∈ [qstate597,qstate598,qstate599,qstate602])
private theorem qsaved603 (s : State) (h : qstop603 s=true) : QuickCertified s := by
  simp only [qstop603, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked597
  · subst s; exact qchecked598
  · subst s; exact qchecked599
  · subst s; exact qchecked602
theorem qchecked603 : QuickCertified qstate603 := quickReplay qstop603 qsaved603 44 qstate603 (by decide +kernel)

def qstate604 : State := ⟨524287,[43, 127, 8191, 9343, 131071, 210943, 253951, 524287],1,4347445168562844029147862541478840018630562640035840,2174718825471500683192252753579909033064756796353635⟩
private def qstop604 (s : State) := decide (s ∈ [qstate583,qstate593,qstate594,qstate595,qstate596,qstate603])
private theorem qsaved604 (s : State) (h : qstop604 s=true) : QuickCertified s := by
  simp only [qstop604, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked583
  · subst s; exact qchecked593
  · subst s; exact qchecked594
  · subst s; exact qchecked595
  · subst s; exact qchecked596
  · subst s; exact qchecked603
theorem qchecked604 : QuickCertified qstate604 := quickReplay qstop604 qsaved604 44 qstate604 (by decide +kernel)

def qstate605 : State := ⟨2096893,[43, 127, 9343, 131071, 210943, 253951, 786431, 2096893],0,14336685056056592188487062352820427520977448889653169824590725120,7171622158233993188731428828142981422017494907227343911466024105⟩
theorem qchecked605 : QuickCertified qstate605 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate605 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked605
