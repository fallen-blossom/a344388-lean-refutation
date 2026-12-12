import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br864a0n12:Box:=⟨0,0⟩
theorem br864a0n12ok:runPart (fastPick allFYJActual trialFull 864) 0 12=br864a0n12:=by decide +kernel
def br864a12n12:Box:=⟨45,77⟩
theorem br864a12n12ok:runPart (fastPick allFYJActual trialFull 864) 12 12=br864a12n12:=by decide +kernel
def br864a24n12:Box:=⟨131366119,131366163⟩
theorem br864a24n12ok:runPart (fastPick allFYJActual trialFull 864) 24 12=br864a24n12:=by decide +kernel
def br864a36n12:Box:=⟨5380130352248,5380130352294⟩
theorem br864a36n12ok:runPart (fastPick allFYJActual trialFull 864) 36 12=br864a36n12:=by decide +kernel
def br864a48n12:Box:=⟨10730398183796774,10730398183796839⟩
theorem br864a48n12ok:runPart (fastPick allFYJActual trialFull 864) 48 12=br864a48n12:=by decide +kernel
def br864a60n12:Box:=⟨1997680982144681755,1997680982144685298⟩
theorem br864a60n12ok:runPart (fastPick allFYJActual trialFull 864) 60 12=br864a60n12:=by decide +kernel
end A344388.FineRun
