import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br866a0n12:Box:=⟨0,0⟩
theorem br866a0n12ok:runPart (fastPick allFYJActual trialFull 866) 0 12=br866a0n12:=by decide +kernel
def br866a12n12:Box:=⟨2,30⟩
theorem br866a12n12ok:runPart (fastPick allFYJActual trialFull 866) 12 12=br866a12n12:=by decide +kernel
def br866a24n12:Box:=⟨17082726,17082772⟩
theorem br866a24n12ok:runPart (fastPick allFYJActual trialFull 866) 24 12=br866a24n12:=by decide +kernel
def br866a36n12:Box:=⟨1007463225522,1007463225569⟩
theorem br866a36n12ok:runPart (fastPick allFYJActual trialFull 866) 36 12=br866a36n12:=by decide +kernel
def br866a48n12:Box:=⟨2880399579612792,2880399579612843⟩
theorem br866a48n12ok:runPart (fastPick allFYJActual trialFull 866) 48 12=br866a48n12:=by decide +kernel
def br866a60n12:Box:=⟨763075046093367998,763075046093369374⟩
theorem br866a60n12ok:runPart (fastPick allFYJActual trialFull 866) 60 12=br866a60n12:=by decide +kernel
end A344388.FineRun
