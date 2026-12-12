import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br879a0n12:Box:=⟨0,0⟩
theorem br879a0n12ok:runPart (fastPick allFYJActual trialFull 879) 0 12=br879a0n12:=by decide +kernel
def br879a12n12:Box:=⟨0,0⟩
theorem br879a12n12ok:runPart (fastPick allFYJActual trialFull 879) 12 12=br879a12n12:=by decide +kernel
def br879a24n12:Box:=⟨0,30⟩
theorem br879a24n12ok:runPart (fastPick allFYJActual trialFull 879) 24 12=br879a24n12:=by decide +kernel
def br879a36n12:Box:=⟨1496712,1496759⟩
theorem br879a36n12ok:runPart (fastPick allFYJActual trialFull 879) 36 12=br879a36n12:=by decide +kernel
def br879a48n12:Box:=⟨45519347113,45519347160⟩
theorem br879a48n12ok:runPart (fastPick allFYJActual trialFull 879) 48 12=br879a48n12:=by decide +kernel
def br879a60n12:Box:=⟨124374176957019,124374176957069⟩
theorem br879a60n12ok:runPart (fastPick allFYJActual trialFull 879) 60 12=br879a60n12:=by decide +kernel
end A344388.FineRun
