import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br871a0n12:Box:=⟨0,0⟩
theorem br871a0n12ok:runPart (fastPick allFYJActual trialFull 871) 0 12=br871a0n12:=by decide +kernel
def br871a12n12:Box:=⟨0,15⟩
theorem br871a12n12ok:runPart (fastPick allFYJActual trialFull 871) 12 12=br871a12n12:=by decide +kernel
def br871a24n12:Box:=⟨67267,67309⟩
theorem br871a24n12ok:runPart (fastPick allFYJActual trialFull 871) 24 12=br871a24n12:=by decide +kernel
def br871a36n12:Box:=⟨9900080893,9900080940⟩
theorem br871a36n12ok:runPart (fastPick allFYJActual trialFull 871) 36 12=br871a36n12:=by decide +kernel
def br871a48n12:Box:=⟨69975398686836,69975398686883⟩
theorem br871a48n12ok:runPart (fastPick allFYJActual trialFull 871) 48 12=br871a48n12:=by decide +kernel
def br871a60n12:Box:=⟨45151875775287359,45151875775287485⟩
theorem br871a60n12ok:runPart (fastPick allFYJActual trialFull 871) 60 12=br871a60n12:=by decide +kernel
end A344388.FineRun
