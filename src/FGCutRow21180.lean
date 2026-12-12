import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br873a0n12:Box:=⟨0,0⟩
theorem br873a0n12ok:runPart (fastPick allFYJActual trialFull 873) 0 12=br873a0n12:=by decide +kernel
def br873a12n12:Box:=⟨0,12⟩
theorem br873a12n12ok:runPart (fastPick allFYJActual trialFull 873) 12 12=br873a12n12:=by decide +kernel
def br873a24n12:Box:=⟨6099,6140⟩
theorem br873a24n12ok:runPart (fastPick allFYJActual trialFull 873) 24 12=br873a24n12:=by decide +kernel
def br873a36n12:Box:=⟨1298255752,1298255800⟩
theorem br873a36n12ok:runPart (fastPick allFYJActual trialFull 873) 36 12=br873a36n12:=by decide +kernel
def br873a48n12:Box:=⟨13201170529301,13201170529348⟩
theorem br873a48n12ok:runPart (fastPick allFYJActual trialFull 873) 48 12=br873a48n12:=by decide +kernel
def br873a60n12:Box:=⟨12195939845755810,12195939845755880⟩
theorem br873a60n12ok:runPart (fastPick allFYJActual trialFull 873) 60 12=br873a60n12:=by decide +kernel
end A344388.FineRun
