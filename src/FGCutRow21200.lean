import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br877a0n12:Box:=⟨0,0⟩
theorem br877a0n12ok:runPart (fastPick allFYJActual trialFull 877) 0 12=br877a0n12:=by decide +kernel
def br877a12n12:Box:=⟨0,0⟩
theorem br877a12n12ok:runPart (fastPick allFYJActual trialFull 877) 12 12=br877a12n12:=by decide +kernel
def br877a24n12:Box:=⟨29,67⟩
theorem br877a24n12ok:runPart (fastPick allFYJActual trialFull 877) 24 12=br877a24n12:=by decide +kernel
def br877a36n12:Box:=⟨16020924,16020971⟩
theorem br877a36n12ok:runPart (fastPick allFYJActual trialFull 877) 36 12=br877a36n12:=by decide +kernel
def br877a48n12:Box:=⟨337943976536,337943976584⟩
theorem br877a48n12ok:runPart (fastPick allFYJActual trialFull 877) 48 12=br877a48n12:=by decide +kernel
def br877a60n12:Box:=⟨642551716441156,642551716441205⟩
theorem br877a60n12ok:runPart (fastPick allFYJActual trialFull 877) 60 12=br877a60n12:=by decide +kernel
end A344388.FineRun
