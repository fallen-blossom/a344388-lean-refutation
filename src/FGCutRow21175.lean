import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br872a0n12:Box:=⟨0,0⟩
theorem br872a0n12ok:runPart (fastPick allFYJActual trialFull 872) 0 12=br872a0n12:=by decide +kernel
def br872a12n12:Box:=⟨0,15⟩
theorem br872a12n12ok:runPart (fastPick allFYJActual trialFull 872) 12 12=br872a12n12:=by decide +kernel
def br872a24n12:Box:=⟨20545,20588⟩
theorem br872a24n12ok:runPart (fastPick allFYJActual trialFull 872) 24 12=br872a24n12:=by decide +kernel
def br872a36n12:Box:=⟨3633659908,3633659956⟩
theorem br872a36n12ok:runPart (fastPick allFYJActual trialFull 872) 36 12=br872a36n12:=by decide +kernel
def br872a48n12:Box:=⟨30801926935706,30801926935752⟩
theorem br872a48n12ok:runPart (fastPick allFYJActual trialFull 872) 48 12=br872a48n12:=by decide +kernel
def br872a60n12:Box:=⟨23777505242253902,23777505242253990⟩
theorem br872a60n12ok:runPart (fastPick allFYJActual trialFull 872) 60 12=br872a60n12:=by decide +kernel
end A344388.FineRun
