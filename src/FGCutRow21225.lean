import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br882a0n12:Box:=⟨0,0⟩
theorem br882a0n12ok:runPart (fastPick allFYJActual trialFull 882) 0 12=br882a0n12:=by decide +kernel
def br882a12n12:Box:=⟨0,0⟩
theorem br882a12n12ok:runPart (fastPick allFYJActual trialFull 882) 12 12=br882a12n12:=by decide +kernel
def br882a24n12:Box:=⟨0,21⟩
theorem br882a24n12ok:runPart (fastPick allFYJActual trialFull 882) 24 12=br882a24n12:=by decide +kernel
def br882a36n12:Box:=⟨34038,34083⟩
theorem br882a36n12ok:runPart (fastPick allFYJActual trialFull 882) 36 12=br882a36n12:=by decide +kernel
def br882a48n12:Box:=⟨1795056259,1795056307⟩
theorem br882a48n12ok:runPart (fastPick allFYJActual trialFull 882) 48 12=br882a48n12:=by decide +kernel
def br882a60n12:Box:=⟨8464546563328,8464546563376⟩
theorem br882a60n12ok:runPart (fastPick allFYJActual trialFull 882) 60 12=br882a60n12:=by decide +kernel
end A344388.FineRun
