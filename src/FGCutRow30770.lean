import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br862a240n12:Box:=⟨0,0⟩
theorem br862a240n12ok:runPart (fastPick allFYJActual trialFull 862) 240 12=br862a240n12:=by decide +kernel
end A344388.FineRun
