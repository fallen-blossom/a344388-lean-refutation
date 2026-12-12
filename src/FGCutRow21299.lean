import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br896a288n12:Box:=⟨317,369⟩
theorem br896a288n12ok:runPart (fastPick allFYJActual trialFull 896) 288 12=br896a288n12:=by decide +kernel
def br896a300n12:Box:=⟨0,48⟩
theorem br896a300n12ok:runPart (fastPick allFYJActual trialFull 896) 300 12=br896a300n12:=by decide +kernel
def br896a312n7:Box:=⟨0,28⟩
theorem br896a312n7ok:runPart (fastPick allFYJActual trialFull 896) 312 7=br896a312n7:=by decide +kernel
end A344388.FineRun
