import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br885a216n12:Box:=⟨210745907762,210745907816⟩
theorem br885a216n12ok:runPart (fastPick allFYJActual trialFull 885) 216 12=br885a216n12:=by decide +kernel
def br885a228n12:Box:=⟨556551070,556551122⟩
theorem br885a228n12ok:runPart (fastPick allFYJActual trialFull 885) 228 12=br885a228n12:=by decide +kernel
def br885a240n12:Box:=⟨791985,792043⟩
theorem br885a240n12ok:runPart (fastPick allFYJActual trialFull 885) 240 12=br885a240n12:=by decide +kernel
def br885a252n12:Box:=⟨603,654⟩
theorem br885a252n12ok:runPart (fastPick allFYJActual trialFull 885) 252 12=br885a252n12:=by decide +kernel
def br885a264n12:Box:=⟨0,48⟩
theorem br885a264n12ok:runPart (fastPick allFYJActual trialFull 885) 264 12=br885a264n12:=by decide +kernel
def br885a276n12:Box:=⟨0,20⟩
theorem br885a276n12ok:runPart (fastPick allFYJActual trialFull 885) 276 12=br885a276n12:=by decide +kernel
end A344388.FineRun
