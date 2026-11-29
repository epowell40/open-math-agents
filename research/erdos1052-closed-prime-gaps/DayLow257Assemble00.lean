import DayLow257Part000
import DayLow257Part001
import DayLow257Part002
import DayLow257Part003
import DayLow257Part004
import DayLow257Part005
import DayLow257Part006
import DayLow257Part007

namespace OMA.Low257
open Search
theorem done0000 : Certified R0000.start := by
  apply R0000.localResult
  intro t ht
  simp [R0000.frontier] at ht
theorem done0001 : Certified R0001.start := by
  apply R0001.localResult
  intro t ht
  simp [R0001.frontier] at ht
theorem done0002 : Certified R0002.start := by
  apply R0002.localResult
  intro t ht
  simp only [R0002.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact done0000
  · exact done0001
theorem done0003 : Certified R0003.start := by
  apply R0003.localResult
  intro t ht
  simp [R0003.frontier] at ht
theorem done0004 : Certified R0004.start := by
  apply R0004.localResult
  intro t ht
  simp [R0004.frontier] at ht
theorem done0005 : Certified R0005.start := by
  apply R0005.localResult
  intro t ht
  simp [R0005.frontier] at ht
theorem done0006 : Certified R0006.start := by
  apply R0006.localResult
  intro t ht
  simp only [R0006.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact done0004
  · exact done0005
theorem done0007 : Certified R0007.start := by
  apply R0007.localResult
  intro t ht
  simp only [R0007.frontier,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact done0002
  · exact done0003
  · exact done0006
end OMA.Low257
#print axioms OMA.Low257.done0007
