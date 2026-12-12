import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br883a0n12:Box:=⟨0,0⟩
theorem br883a0n12ok:runPart (fastPick allFYJActual trialFull 883) 0 12=br883a0n12:=by decide +kernel
def br883a12n12:Box:=⟨0,0⟩
theorem br883a12n12ok:runPart (fastPick allFYJActual trialFull 883) 12 12=br883a12n12:=by decide +kernel
def br883a24n12:Box:=⟨0,18⟩
theorem br883a24n12ok:runPart (fastPick allFYJActual trialFull 883) 24 12=br883a24n12:=by decide +kernel
def br883a36n12:Box:=⟨9050,9092⟩
theorem br883a36n12ok:runPart (fastPick allFYJActual trialFull 883) 36 12=br883a36n12:=by decide +kernel
def br883a48n12:Box:=⟨574121945,574121993⟩
theorem br883a48n12ok:runPart (fastPick allFYJActual trialFull 883) 48 12=br883a48n12:=by decide +kernel
def br883a60n12:Box:=⟨3248739440446,3248739440494⟩
theorem br883a60n12ok:runPart (fastPick allFYJActual trialFull 883) 60 12=br883a60n12:=by decide +kernel
end A344388.FineRun
