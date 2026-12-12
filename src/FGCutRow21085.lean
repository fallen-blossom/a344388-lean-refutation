import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br854a0n12:Box:=⟨0,12⟩
theorem br854a0n12ok:runPart (fastPick allFYJActual trialFull 854) 0 12=br854a0n12:=by decide +kernel
def br854a12n12:Box:=⟨2240424,2240465⟩
theorem br854a12n12ok:runPart (fastPick allFYJActual trialFull 854) 12 12=br854a12n12:=by decide +kernel
def br854a24n12:Box:=⟨897948347342,897948347388⟩
theorem br854a24n12ok:runPart (fastPick allFYJActual trialFull 854) 24 12=br854a24n12:=by decide +kernel
def br854a36n12:Box:=⟨6010888065166309,6010888065166365⟩
theorem br854a36n12ok:runPart (fastPick allFYJActual trialFull 854) 36 12=br854a36n12:=by decide +kernel
def br854a48n12:Box:=⟨2025312687250986730,2025312687250990149⟩
theorem br854a48n12ok:runPart (fastPick allFYJActual trialFull 854) 48 12=br854a48n12:=by decide +kernel
def br854a60n12:Box:=⟨67120473937673213150,67120473937673332880⟩
theorem br854a60n12ok:runPart (fastPick allFYJActual trialFull 854) 60 12=br854a60n12:=by decide +kernel
end A344388.FineRun
