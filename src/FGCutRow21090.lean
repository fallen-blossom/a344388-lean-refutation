import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br855a0n12:Box:=⟨0,12⟩
theorem br855a0n12ok:runPart (fastPick allFYJActual trialFull 855) 0 12=br855a0n12:=by decide +kernel
def br855a12n12:Box:=⟨850498,850539⟩
theorem br855a12n12ok:runPart (fastPick allFYJActual trialFull 855) 12 12=br855a12n12:=by decide +kernel
def br855a24n12:Box:=⟨409096248736,409096248784⟩
theorem br855a24n12ok:runPart (fastPick allFYJActual trialFull 855) 24 12=br855a24n12:=by decide +kernel
def br855a36n12:Box:=⟨3278790491496164,3278790491496214⟩
theorem br855a36n12ok:runPart (fastPick allFYJActual trialFull 855) 36 12=br855a36n12:=by decide +kernel
def br855a48n12:Box:=⟨1317065569233175747,1317065569233177983⟩
theorem br855a48n12ok:runPart (fastPick allFYJActual trialFull 855) 48 12=br855a48n12:=by decide +kernel
def br855a60n12:Box:=⟨51698571786718339281,51698571786718431349⟩
theorem br855a60n12ok:runPart (fastPick allFYJActual trialFull 855) 60 12=br855a60n12:=by decide +kernel
end A344388.FineRun
