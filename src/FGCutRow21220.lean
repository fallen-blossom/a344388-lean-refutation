import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br881a0n12:Box:=⟨0,0⟩
theorem br881a0n12ok:runPart (fastPick allFYJActual trialFull 881) 0 12=br881a0n12:=by decide +kernel
def br881a12n12:Box:=⟨0,0⟩
theorem br881a12n12ok:runPart (fastPick allFYJActual trialFull 881) 12 12=br881a12n12:=by decide +kernel
def br881a24n12:Box:=⟨0,24⟩
theorem br881a24n12ok:runPart (fastPick allFYJActual trialFull 881) 24 12=br881a24n12:=by decide +kernel
def br881a36n12:Box:=⟨123937,123983⟩
theorem br881a36n12ok:runPart (fastPick allFYJActual trialFull 881) 36 12=br881a36n12:=by decide +kernel
def br881a48n12:Box:=⟨5438622369,5438622417⟩
theorem br881a48n12ok:runPart (fastPick allFYJActual trialFull 881) 48 12=br881a48n12:=by decide +kernel
def br881a60n12:Box:=⟨21375685940018,21375685940066⟩
theorem br881a60n12ok:runPart (fastPick allFYJActual trialFull 881) 60 12=br881a60n12:=by decide +kernel
end A344388.FineRun
