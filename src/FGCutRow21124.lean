import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br861a288n12:Box:=⟨0,0⟩
theorem br861a288n12ok:runPart (fastPick allFYJActual trialFull 861) 288 12=br861a288n12:=by decide +kernel
def br861a300n12:Box:=⟨0,0⟩
theorem br861a300n12ok:runPart (fastPick allFYJActual trialFull 861) 300 12=br861a300n12:=by decide +kernel
def br861a312n7:Box:=⟨0,0⟩
theorem br861a312n7ok:runPart (fastPick allFYJActual trialFull 861) 312 7=br861a312n7:=by decide +kernel
end A344388.FineRun
