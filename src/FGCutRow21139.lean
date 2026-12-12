import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br864a288n12:Box:=⟨0,0⟩
theorem br864a288n12ok:runPart (fastPick allFYJActual trialFull 864) 288 12=br864a288n12:=by decide +kernel
def br864a300n12:Box:=⟨0,0⟩
theorem br864a300n12ok:runPart (fastPick allFYJActual trialFull 864) 300 12=br864a300n12:=by decide +kernel
def br864a312n7:Box:=⟨0,0⟩
theorem br864a312n7ok:runPart (fastPick allFYJActual trialFull 864) 312 7=br864a312n7:=by decide +kernel
end A344388.FineRun
