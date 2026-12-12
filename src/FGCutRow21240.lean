import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br885a0n12:Box:=⟨0,0⟩
theorem br885a0n12ok:runPart (fastPick allFYJActual trialFull 885) 0 12=br885a0n12:=by decide +kernel
def br885a12n12:Box:=⟨0,0⟩
theorem br885a12n12ok:runPart (fastPick allFYJActual trialFull 885) 12 12=br885a12n12:=by decide +kernel
def br885a24n12:Box:=⟨0,12⟩
theorem br885a24n12ok:runPart (fastPick allFYJActual trialFull 885) 24 12=br885a24n12:=by decide +kernel
def br885a36n12:Box:=⟨572,612⟩
theorem br885a36n12ok:runPart (fastPick allFYJActual trialFull 885) 36 12=br885a36n12:=by decide +kernel
def br885a48n12:Box:=⟨53330246,53330295⟩
theorem br885a48n12ok:runPart (fastPick allFYJActual trialFull 885) 48 12=br885a48n12:=by decide +kernel
def br885a60n12:Box:=⟨434818612257,434818612306⟩
theorem br885a60n12ok:runPart (fastPick allFYJActual trialFull 885) 60 12=br885a60n12:=by decide +kernel
end A344388.FineRun
