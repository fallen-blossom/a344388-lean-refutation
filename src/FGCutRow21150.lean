import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br867a0n12:Box:=⟨0,0⟩
theorem br867a0n12ok:runPart (fastPick allFYJActual trialFull 867) 0 12=br867a0n12:=by decide +kernel
def br867a12n12:Box:=⟨0,24⟩
theorem br867a12n12ok:runPart (fastPick allFYJActual trialFull 867) 12 12=br867a12n12:=by decide +kernel
def br867a24n12:Box:=⟨5938360,5938405⟩
theorem br867a24n12ok:runPart (fastPick allFYJActual trialFull 867) 24 12=br867a24n12:=by decide +kernel
def br867a36n12:Box:=⟨420364699765,420364699813⟩
theorem br867a36n12ok:runPart (fastPick allFYJActual trialFull 867) 36 12=br867a36n12:=by decide +kernel
def br867a48n12:Box:=⟨1439597170746210,1439597170746261⟩
theorem br867a48n12ok:runPart (fastPick allFYJActual trialFull 867) 48 12=br867a48n12:=by decide +kernel
def br867a60n12:Box:=⟨455290521633086684,455290521633087522⟩
theorem br867a60n12ok:runPart (fastPick allFYJActual trialFull 867) 60 12=br867a60n12:=by decide +kernel
end A344388.FineRun
