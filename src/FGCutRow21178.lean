import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br872a216n12:Box:=⟨1100,1152⟩
theorem br872a216n12ok:runPart (fastPick allFYJActual trialFull 872) 216 12=br872a216n12:=by decide +kernel
def br872a228n12:Box:=⟨0,48⟩
theorem br872a228n12ok:runPart (fastPick allFYJActual trialFull 872) 228 12=br872a228n12:=by decide +kernel
def br872a240n12:Box:=⟨0,16⟩
theorem br872a240n12ok:runPart (fastPick allFYJActual trialFull 872) 240 12=br872a240n12:=by decide +kernel
def br872a252n12:Box:=⟨0,0⟩
theorem br872a252n12ok:runPart (fastPick allFYJActual trialFull 872) 252 12=br872a252n12:=by decide +kernel
def br872a264n12:Box:=⟨0,0⟩
theorem br872a264n12ok:runPart (fastPick allFYJActual trialFull 872) 264 12=br872a264n12:=by decide +kernel
def br872a276n12:Box:=⟨0,0⟩
theorem br872a276n12ok:runPart (fastPick allFYJActual trialFull 872) 276 12=br872a276n12:=by decide +kernel
end A344388.FineRun
