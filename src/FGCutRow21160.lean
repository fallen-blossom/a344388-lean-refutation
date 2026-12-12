import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br869a0n12:Box:=⟨0,0⟩
theorem br869a0n12ok:runPart (fastPick allFYJActual trialFull 869) 0 12=br869a0n12:=by decide +kernel
def br869a12n12:Box:=⟨0,21⟩
theorem br869a12n12ok:runPart (fastPick allFYJActual trialFull 869) 12 12=br869a12n12:=by decide +kernel
def br869a24n12:Box:=⟨665525,665568⟩
theorem br869a24n12ok:runPart (fastPick allFYJActual trialFull 869) 24 12=br869a24n12:=by decide +kernel
def br869a36n12:Box:=⟨67905551589,67905551637⟩
theorem br869a36n12ok:runPart (fastPick allFYJActual trialFull 869) 36 12=br869a36n12:=by decide +kernel
def br869a48n12:Box:=⟨333927486043538,333927486043587⟩
theorem br869a48n12ok:runPart (fastPick allFYJActual trialFull 869) 48 12=br869a48n12:=by decide +kernel
def br869a60n12:Box:=⟨150720368789478616,150720368789478932⟩
theorem br869a60n12ok:runPart (fastPick allFYJActual trialFull 869) 60 12=br869a60n12:=by decide +kernel
end A344388.FineRun
