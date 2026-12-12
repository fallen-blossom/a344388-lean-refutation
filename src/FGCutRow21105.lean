import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br858a0n12:Box:=⟨0,6⟩
theorem br858a0n12ok:runPart (fastPick allFYJActual trialFull 858) 0 12=br858a0n12:=by decide +kernel
def br858a12n12:Box:=⟨41015,41056⟩
theorem br858a12n12ok:runPart (fastPick allFYJActual trialFull 858) 12 12=br858a12n12:=by decide +kernel
def br858a24n12:Box:=⟨34142108955,34142108998⟩
theorem br858a24n12ok:runPart (fastPick allFYJActual trialFull 858) 24 12=br858a24n12:=by decide +kernel
def br858a36n12:Box:=⟨470386538242368,470386538242414⟩
theorem br858a36n12ok:runPart (fastPick allFYJActual trialFull 858) 36 12=br858a36n12:=by decide +kernel
def br858a48n12:Box:=⟨321127762964614606,321127762964615181⟩
theorem br858a48n12ok:runPart (fastPick allFYJActual trialFull 858) 48 12=br858a48n12:=by decide +kernel
def br858a60n12:Box:=⟨21045250606925206054,21045250606925243362⟩
theorem br858a60n12ok:runPart (fastPick allFYJActual trialFull 858) 60 12=br858a60n12:=by decide +kernel
end A344388.FineRun
