import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br894a0n12:Box:=⟨0,0⟩
theorem br894a0n12ok:runPart (fastPick allFYJActual trialFull 894) 0 12=br894a0n12:=by decide +kernel
def br894a12n12:Box:=⟨0,0⟩
theorem br894a12n12ok:runPart (fastPick allFYJActual trialFull 894) 12 12=br894a12n12:=by decide +kernel
def br894a24n12:Box:=⟨0,0⟩
theorem br894a24n12ok:runPart (fastPick allFYJActual trialFull 894) 24 12=br894a24n12:=by decide +kernel
def br894a36n12:Box:=⟨0,15⟩
theorem br894a36n12ok:runPart (fastPick allFYJActual trialFull 894) 36 12=br894a36n12:=by decide +kernel
def br894a48n12:Box:=⟨208,249⟩
theorem br894a48n12ok:runPart (fastPick allFYJActual trialFull 894) 48 12=br894a48n12:=by decide +kernel
def br894a60n12:Box:=⟨9418577,9418626⟩
theorem br894a60n12ok:runPart (fastPick allFYJActual trialFull 894) 60 12=br894a60n12:=by decide +kernel
end A344388.FineRun
