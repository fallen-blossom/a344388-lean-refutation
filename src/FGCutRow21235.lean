import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br884a0n12:Box:=⟨0,0⟩
theorem br884a0n12ok:runPart (fastPick allFYJActual trialFull 884) 0 12=br884a0n12:=by decide +kernel
def br884a12n12:Box:=⟨0,0⟩
theorem br884a12n12ok:runPart (fastPick allFYJActual trialFull 884) 12 12=br884a12n12:=by decide +kernel
def br884a24n12:Box:=⟨0,15⟩
theorem br884a24n12ok:runPart (fastPick allFYJActual trialFull 884) 24 12=br884a24n12:=by decide +kernel
def br884a36n12:Box:=⟨2325,2367⟩
theorem br884a36n12ok:runPart (fastPick allFYJActual trialFull 884) 36 12=br884a36n12:=by decide +kernel
def br884a48n12:Box:=⟨177846202,177846249⟩
theorem br884a48n12ok:runPart (fastPick allFYJActual trialFull 884) 48 12=br884a48n12:=by decide +kernel
def br884a60n12:Box:=⟨1207887249214,1207887249262⟩
theorem br884a60n12ok:runPart (fastPick allFYJActual trialFull 884) 60 12=br884a60n12:=by decide +kernel
end A344388.FineRun
