import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br880a0n12:Box:=⟨0,0⟩
theorem br880a0n12ok:runPart (fastPick allFYJActual trialFull 880) 0 12=br880a0n12:=by decide +kernel
def br880a12n12:Box:=⟨0,0⟩
theorem br880a12n12ok:runPart (fastPick allFYJActual trialFull 880) 12 12=br880a12n12:=by decide +kernel
def br880a24n12:Box:=⟨0,27⟩
theorem br880a24n12ok:runPart (fastPick allFYJActual trialFull 880) 24 12=br880a24n12:=by decide +kernel
def br880a36n12:Box:=⟨437348,437394⟩
theorem br880a36n12ok:runPart (fastPick allFYJActual trialFull 880) 36 12=br880a36n12:=by decide +kernel
def br880a48n12:Box:=⟨15975560305,15975560353⟩
theorem br880a48n12ok:runPart (fastPick allFYJActual trialFull 880) 48 12=br880a48n12:=by decide +kernel
def br880a60n12:Box:=⟨52346584688242,52346584688290⟩
theorem br880a60n12ok:runPart (fastPick allFYJActual trialFull 880) 60 12=br880a60n12:=by decide +kernel
end A344388.FineRun
