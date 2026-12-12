import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br895a288n12:Box:=⟨30,81⟩
theorem br895a288n12ok:runPart (fastPick allFYJActual trialFull 895) 288 12=br895a288n12:=by decide +kernel
def br895a300n12:Box:=⟨0,48⟩
theorem br895a300n12ok:runPart (fastPick allFYJActual trialFull 895) 300 12=br895a300n12:=by decide +kernel
def br895a312n7:Box:=⟨0,12⟩
theorem br895a312n7ok:runPart (fastPick allFYJActual trialFull 895) 312 7=br895a312n7:=by decide +kernel
end A344388.FineRun
