import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br892a0n12:Box:=⟨0,0⟩
theorem br892a0n12ok:runPart (fastPick allFYJActual trialFull 892) 0 12=br892a0n12:=by decide +kernel
def br892a12n12:Box:=⟨0,0⟩
theorem br892a12n12ok:runPart (fastPick allFYJActual trialFull 892) 12 12=br892a12n12:=by decide +kernel
def br892a24n12:Box:=⟨0,0⟩
theorem br892a24n12ok:runPart (fastPick allFYJActual trialFull 892) 24 12=br892a24n12:=by decide +kernel
def br892a36n12:Box:=⟨0,24⟩
theorem br892a36n12ok:runPart (fastPick allFYJActual trialFull 892) 36 12=br892a36n12:=by decide +kernel
def br892a48n12:Box:=⟨4458,4501⟩
theorem br892a48n12ok:runPart (fastPick allFYJActual trialFull 892) 48 12=br892a48n12:=by decide +kernel
def br892a60n12:Box:=⟨131663853,131663902⟩
theorem br892a60n12ok:runPart (fastPick allFYJActual trialFull 892) 60 12=br892a60n12:=by decide +kernel
end A344388.FineRun
