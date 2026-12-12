import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br875a0n12:Box:=⟨0,0⟩
theorem br875a0n12ok:runPart (fastPick allFYJActual trialFull 875) 0 12=br875a0n12:=by decide +kernel
def br875a12n12:Box:=⟨0,6⟩
theorem br875a12n12ok:runPart (fastPick allFYJActual trialFull 875) 12 12=br875a12n12:=by decide +kernel
def br875a24n12:Box:=⟨490,528⟩
theorem br875a24n12ok:runPart (fastPick allFYJActual trialFull 875) 24 12=br875a24n12:=by decide +kernel
def br875a36n12:Box:=⟨152602276,152602323⟩
theorem br875a36n12ok:runPart (fastPick allFYJActual trialFull 875) 36 12=br875a36n12:=by decide +kernel
def br875a48n12:Box:=⟨2234125129079,2234125129127⟩
theorem br875a48n12ok:runPart (fastPick allFYJActual trialFull 875) 48 12=br875a48n12:=by decide +kernel
def br875a60n12:Box:=⟨2959206818290420,2959206818290473⟩
theorem br875a60n12ok:runPart (fastPick allFYJActual trialFull 875) 60 12=br875a60n12:=by decide +kernel
end A344388.FineRun
