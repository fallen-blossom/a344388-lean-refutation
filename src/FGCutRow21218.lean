import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br880a216n12:Box:=⟨250762742,250762796⟩
theorem br880a216n12ok:runPart (fastPick allFYJActual trialFull 880) 216 12=br880a216n12:=by decide +kernel
def br880a228n12:Box:=⟨262689,262742⟩
theorem br880a228n12ok:runPart (fastPick allFYJActual trialFull 880) 228 12=br880a228n12:=by decide +kernel
def br880a240n12:Box:=⟨125,177⟩
theorem br880a240n12ok:runPart (fastPick allFYJActual trialFull 880) 240 12=br880a240n12:=by decide +kernel
def br880a252n12:Box:=⟨0,48⟩
theorem br880a252n12ok:runPart (fastPick allFYJActual trialFull 880) 252 12=br880a252n12:=by decide +kernel
def br880a264n12:Box:=⟨0,8⟩
theorem br880a264n12ok:runPart (fastPick allFYJActual trialFull 880) 264 12=br880a264n12:=by decide +kernel
def br880a276n12:Box:=⟨0,0⟩
theorem br880a276n12ok:runPart (fastPick allFYJActual trialFull 880) 276 12=br880a276n12:=by decide +kernel
end A344388.FineRun
