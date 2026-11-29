import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state27 : State := ⟨338581,[8191, 9343, 131071, 210943, 338581],0,11055449985676301290828956914607410012623994880,5530274401946011847172218322482427602619364255⟩
theorem checked27 : impossible state27 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state27 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked27
