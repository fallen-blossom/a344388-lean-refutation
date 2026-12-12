import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br893a0n12:Box:=⟨0,0⟩
theorem br893a0n12ok:runPart (fastPick allFYJActual trialFull 893) 0 12=br893a0n12:=by decide +kernel
def br893a12n12:Box:=⟨0,0⟩
theorem br893a12n12ok:runPart (fastPick allFYJActual trialFull 893) 12 12=br893a12n12:=by decide +kernel
def br893a24n12:Box:=⟨0,0⟩
theorem br893a24n12ok:runPart (fastPick allFYJActual trialFull 893) 24 12=br893a24n12:=by decide +kernel
def br893a36n12:Box:=⟨0,18⟩
theorem br893a36n12ok:runPart (fastPick allFYJActual trialFull 893) 36 12=br893a36n12:=by decide +kernel
def br893a48n12:Box:=⟨1002,1044⟩
theorem br893a48n12ok:runPart (fastPick allFYJActual trialFull 893) 48 12=br893a48n12:=by decide +kernel
def br893a60n12:Box:=⟨35879711,35879760⟩
theorem br893a60n12ok:runPart (fastPick allFYJActual trialFull 893) 60 12=br893a60n12:=by decide +kernel
end A344388.FineRun
