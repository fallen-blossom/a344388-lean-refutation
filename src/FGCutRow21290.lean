import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br895a0n12:Box:=⟨0,0⟩
theorem br895a0n12ok:runPart (fastPick allFYJActual trialFull 895) 0 12=br895a0n12:=by decide +kernel
def br895a12n12:Box:=⟨0,0⟩
theorem br895a12n12ok:runPart (fastPick allFYJActual trialFull 895) 12 12=br895a12n12:=by decide +kernel
def br895a24n12:Box:=⟨0,0⟩
theorem br895a24n12ok:runPart (fastPick allFYJActual trialFull 895) 24 12=br895a24n12:=by decide +kernel
def br895a36n12:Box:=⟨0,9⟩
theorem br895a36n12ok:runPart (fastPick allFYJActual trialFull 895) 36 12=br895a36n12:=by decide +kernel
def br895a48n12:Box:=⟨39,80⟩
theorem br895a48n12ok:runPart (fastPick allFYJActual trialFull 895) 48 12=br895a48n12:=by decide +kernel
def br895a60n12:Box:=⟨2380177,2380225⟩
theorem br895a60n12ok:runPart (fastPick allFYJActual trialFull 895) 60 12=br895a60n12:=by decide +kernel
end A344388.FineRun
