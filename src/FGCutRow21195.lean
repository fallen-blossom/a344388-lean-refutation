import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br876a0n12:Box:=⟨0,0⟩
theorem br876a0n12ok:runPart (fastPick allFYJActual trialFull 876) 0 12=br876a0n12:=by decide +kernel
def br876a12n12:Box:=⟨0,3⟩
theorem br876a12n12ok:runPart (fastPick allFYJActual trialFull 876) 12 12=br876a12n12:=by decide +kernel
def br876a24n12:Box:=⟨127,166⟩
theorem br876a24n12ok:runPart (fastPick allFYJActual trialFull 876) 24 12=br876a24n12:=by decide +kernel
def br876a36n12:Box:=⟨50159998,50160045⟩
theorem br876a36n12ok:runPart (fastPick allFYJActual trialFull 876) 36 12=br876a36n12:=by decide +kernel
def br876a48n12:Box:=⟨881397002411,881397002459⟩
theorem br876a48n12ok:runPart (fastPick allFYJActual trialFull 876) 48 12=br876a48n12:=by decide +kernel
def br876a60n12:Box:=⟨1398538602426230,1398538602426282⟩
theorem br876a60n12ok:runPart (fastPick allFYJActual trialFull 876) 60 12=br876a60n12:=by decide +kernel
end A344388.FineRun
