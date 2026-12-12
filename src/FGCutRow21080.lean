import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br853a0n12:Box:=⟨0,15⟩
theorem br853a0n12ok:runPart (fastPick allFYJActual trialFull 853) 0 12=br853a0n12:=by decide +kernel
def br853a12n12:Box:=⟨5782544,5782589⟩
theorem br853a12n12ok:runPart (fastPick allFYJActual trialFull 853) 12 12=br853a12n12:=by decide +kernel
def br853a24n12:Box:=⟨1931416303687,1931416303731⟩
theorem br853a24n12ok:runPart (fastPick allFYJActual trialFull 853) 24 12=br853a24n12:=by decide +kernel
def br853a36n12:Box:=⟨10801500372158404,10801500372158467⟩
theorem br853a36n12ok:runPart (fastPick allFYJActual trialFull 853) 36 12=br853a36n12:=by decide +kernel
def br853a48n12:Box:=⟨3054465654833228726,3054465654833233873⟩
theorem br853a48n12ok:runPart (fastPick allFYJActual trialFull 853) 48 12=br853a48n12:=by decide +kernel
def br853a60n12:Box:=⟨85537330268471225216,85537330268471378076⟩
theorem br853a60n12ok:runPart (fastPick allFYJActual trialFull 853) 60 12=br853a60n12:=by decide +kernel
end A344388.FineRun
