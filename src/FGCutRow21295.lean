import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br896a0n12:Box:=⟨0,0⟩
theorem br896a0n12ok:runPart (fastPick allFYJActual trialFull 896) 0 12=br896a0n12:=by decide +kernel
def br896a12n12:Box:=⟨0,0⟩
theorem br896a12n12ok:runPart (fastPick allFYJActual trialFull 896) 12 12=br896a12n12:=by decide +kernel
def br896a24n12:Box:=⟨0,0⟩
theorem br896a24n12ok:runPart (fastPick allFYJActual trialFull 896) 24 12=br896a24n12:=by decide +kernel
def br896a36n12:Box:=⟨0,6⟩
theorem br896a36n12ok:runPart (fastPick allFYJActual trialFull 896) 36 12=br896a36n12:=by decide +kernel
def br896a48n12:Box:=⟨5,45⟩
theorem br896a48n12ok:runPart (fastPick allFYJActual trialFull 896) 48 12=br896a48n12:=by decide +kernel
def br896a60n12:Box:=⟨578693,578743⟩
theorem br896a60n12ok:runPart (fastPick allFYJActual trialFull 896) 60 12=br896a60n12:=by decide +kernel
end A344388.FineRun
