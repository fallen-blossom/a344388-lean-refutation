import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br868a0n12:Box:=⟨0,0⟩
theorem br868a0n12ok:runPart (fastPick allFYJActual trialFull 868) 0 12=br868a0n12:=by decide +kernel
def br868a12n12:Box:=⟨0,24⟩
theorem br868a12n12ok:runPart (fastPick allFYJActual trialFull 868) 12 12=br868a12n12:=by decide +kernel
def br868a24n12:Box:=⟨2013391,2013434⟩
theorem br868a24n12ok:runPart (fastPick allFYJActual trialFull 868) 24 12=br868a24n12:=by decide +kernel
def br868a36n12:Box:=⟨171097600158,171097600206⟩
theorem br868a36n12ok:runPart (fastPick allFYJActual trialFull 868) 36 12=br868a36n12:=by decide +kernel
def br868a48n12:Box:=⟨702050686567733,702050686567783⟩
theorem br868a48n12ok:runPart (fastPick allFYJActual trialFull 868) 48 12=br868a48n12:=by decide +kernel
def br868a60n12:Box:=⟨265188551356099260,265188551356099765⟩
theorem br868a60n12ok:runPart (fastPick allFYJActual trialFull 868) 60 12=br868a60n12:=by decide +kernel
end A344388.FineRun
