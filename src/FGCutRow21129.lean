import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br862a288n12:Box:=⟨0,0⟩
theorem br862a288n12ok:runPart (fastPick allFYJActual trialFull 862) 288 12=br862a288n12:=by decide +kernel
def br862a300n12:Box:=⟨0,0⟩
theorem br862a300n12ok:runPart (fastPick allFYJActual trialFull 862) 300 12=br862a300n12:=by decide +kernel
def br862a312n7:Box:=⟨0,0⟩
theorem br862a312n7ok:runPart (fastPick allFYJActual trialFull 862) 312 7=br862a312n7:=by decide +kernel
end A344388.FineRun
