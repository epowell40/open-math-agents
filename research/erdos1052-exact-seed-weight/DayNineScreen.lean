import DayFermatBound51From30
import DayNineLevel20
import DayNineLevel21
import DayNineLevel22
import DayNineLevel23
import DayNineLevel24
import DayNineLevel25
import DayNineLevel26
import DayNineLevel27
import DayNineLevel28
import DayNineLevel29

namespace OMA.FermatBudgetScreen.Nine
open OMA.FermatBudgetScreen
set_option maxRecDepth 96000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem no_divisor {t k q : ℕ} (low : 20≤t) (size : q≤2^51) (form : q=k*2^(t+2)+1)
    (pr : q.Prime) (shift : 9∣q+1) : ¬q∣2^(2^t)+1 := by
  by_cases high : 30≤t
  · exact OMA.FermatBudgetScreen.DayFermatBound51From30.no_divisor high size form pr shift
  have hi : t≤29 := by omega
  interval_cases t
  · exact level20 size form pr shift
  · exact level21 size form pr shift
  · exact level22 size form pr shift
  · exact level23 size form pr shift
  · exact level24 size form pr shift
  · exact level25 size form pr shift
  · exact level26 size form pr shift
  · exact level27 size form pr shift
  · exact level28 size form pr shift
  · exact level29 size form pr shift


end OMA.FermatBudgetScreen.Nine
#print axioms OMA.FermatBudgetScreen.Nine.no_divisor
