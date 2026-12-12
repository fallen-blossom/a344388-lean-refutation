import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br861a0n12:Box:=⟨0,0⟩
theorem br861a0n12ok:runPart (fastPick allFYJActual trialFull 861) 0 12=br861a0n12:=by decide +kernel
def br861a12n12:Box:=⟨1622,1660⟩
theorem br861a12n12ok:runPart (fastPick allFYJActual trialFull 861) 12 12=br861a12n12:=by decide +kernel
def br861a24n12:Box:=⟨2345500726,2345500770⟩
theorem br861a24n12ok:runPart (fastPick allFYJActual trialFull 861) 24 12=br861a24n12:=by decide +kernel
def br861a36n12:Box:=⟨55664744693770,55664744693816⟩
theorem br861a36n12ok:runPart (fastPick allFYJActual trialFull 861) 36 12=br861a36n12:=by decide +kernel
def br861a48n12:Box:=⟨64843439666028778,64843439666028931⟩
theorem br861a48n12ok:runPart (fastPick allFYJActual trialFull 861) 48 12=br861a48n12:=by decide +kernel
def br861a60n12:Box:=⟨7141764417358009898,7141764417358022530⟩
theorem br861a60n12ok:runPart (fastPick allFYJActual trialFull 861) 60 12=br861a60n12:=by decide +kernel
end A344388.FineRun
