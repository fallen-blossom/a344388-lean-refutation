import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br862a0n12:Box:=⟨0,0⟩
theorem br862a0n12ok:runPart (fastPick allFYJActual trialFull 862) 0 12=br862a0n12:=by decide +kernel
def br862a12n12:Box:=⟨520,560⟩
theorem br862a12n12ok:runPart (fastPick allFYJActual trialFull 862) 12 12=br862a12n12:=by decide +kernel
def br862a24n12:Box:=⟨918442021,918442067⟩
theorem br862a24n12ok:runPart (fastPick allFYJActual trialFull 862) 24 12=br862a24n12:=by decide +kernel
def br862a36n12:Box:=⟨26139830789708,26139830789753⟩
theorem br862a36n12ok:runPart (fastPick allFYJActual trialFull 862) 36 12=br862a36n12:=by decide +kernel
def br862a48n12:Box:=⟨36415153524816078,36415153524816184⟩
theorem br862a48n12ok:runPart (fastPick allFYJActual trialFull 862) 48 12=br862a48n12:=by decide +kernel
def br862a60n12:Box:=⟨4774748839157855429,4774748839157863874⟩
theorem br862a60n12ok:runPart (fastPick allFYJActual trialFull 862) 60 12=br862a60n12:=by decide +kernel
end A344388.FineRun
