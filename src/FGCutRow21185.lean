import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br874a0n12:Box:=⟨0,0⟩
theorem br874a0n12ok:runPart (fastPick allFYJActual trialFull 874) 0 12=br874a0n12:=by decide +kernel
def br874a12n12:Box:=⟨0,9⟩
theorem br874a12n12ok:runPart (fastPick allFYJActual trialFull 874) 12 12=br874a12n12:=by decide +kernel
def br874a24n12:Box:=⟨1757,1797⟩
theorem br874a24n12ok:runPart (fastPick allFYJActual trialFull 874) 24 12=br874a24n12:=by decide +kernel
def br874a36n12:Box:=⟨451332638,451332684⟩
theorem br874a36n12ok:runPart (fastPick allFYJActual trialFull 874) 36 12=br874a36n12:=by decide +kernel
def br874a48n12:Box:=⟨5506233430788,5506233430836⟩
theorem br874a48n12ok:runPart (fastPick allFYJActual trialFull 874) 48 12=br874a48n12:=by decide +kernel
def br874a60n12:Box:=⟨6090036779254908,6090036779254965⟩
theorem br874a60n12ok:runPart (fastPick allFYJActual trialFull 874) 60 12=br874a60n12:=by decide +kernel
end A344388.FineRun
