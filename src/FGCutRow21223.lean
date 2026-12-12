import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br881a216n12:Box:=⟨1025855516,1025855570⟩
theorem br881a216n12ok:runPart (fastPick allFYJActual trialFull 881) 216 12=br881a216n12:=by decide +kernel
def br881a228n12:Box:=⟨1293339,1293396⟩
theorem br881a228n12ok:runPart (fastPick allFYJActual trialFull 881) 228 12=br881a228n12:=by decide +kernel
def br881a240n12:Box:=⟨856,909⟩
theorem br881a240n12ok:runPart (fastPick allFYJActual trialFull 881) 240 12=br881a240n12:=by decide +kernel
def br881a252n12:Box:=⟨0,48⟩
theorem br881a252n12ok:runPart (fastPick allFYJActual trialFull 881) 252 12=br881a252n12:=by decide +kernel
def br881a264n12:Box:=⟨0,20⟩
theorem br881a264n12ok:runPart (fastPick allFYJActual trialFull 881) 264 12=br881a264n12:=by decide +kernel
def br881a276n12:Box:=⟨0,0⟩
theorem br881a276n12ok:runPart (fastPick allFYJActual trialFull 881) 276 12=br881a276n12:=by decide +kernel
end A344388.FineRun
