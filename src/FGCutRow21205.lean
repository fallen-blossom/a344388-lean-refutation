import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br878a0n12:Box:=⟨0,0⟩
theorem br878a0n12ok:runPart (fastPick allFYJActual trialFull 878) 0 12=br878a0n12:=by decide +kernel
def br878a12n12:Box:=⟨0,0⟩
theorem br878a12n12ok:runPart (fastPick allFYJActual trialFull 878) 12 12=br878a12n12:=by decide +kernel
def br878a24n12:Box:=⟨5,39⟩
theorem br878a24n12ok:runPart (fastPick allFYJActual trialFull 878) 24 12=br878a24n12:=by decide +kernel
def br878a36n12:Box:=⟨4969919,4969967⟩
theorem br878a36n12ok:runPart (fastPick allFYJActual trialFull 878) 36 12=br878a36n12:=by decide +kernel
def br878a48n12:Box:=⟨125869953048,125869953096⟩
theorem br878a48n12ok:runPart (fastPick allFYJActual trialFull 878) 48 12=br878a48n12:=by decide +kernel
def br878a60n12:Box:=⟨286856474677174,286856474677224⟩
theorem br878a60n12ok:runPart (fastPick allFYJActual trialFull 878) 60 12=br878a60n12:=by decide +kernel
end A344388.FineRun
