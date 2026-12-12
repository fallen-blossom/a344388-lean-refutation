import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br886a0n12:Box:=⟨0,0⟩
theorem br886a0n12ok:runPart (fastPick allFYJActual trialFull 886) 0 12=br886a0n12:=by decide +kernel
def br886a12n12:Box:=⟨0,0⟩
theorem br886a12n12ok:runPart (fastPick allFYJActual trialFull 886) 12 12=br886a12n12:=by decide +kernel
def br886a24n12:Box:=⟨0,9⟩
theorem br886a24n12ok:runPart (fastPick allFYJActual trialFull 886) 24 12=br886a24n12:=by decide +kernel
def br886a36n12:Box:=⟨132,172⟩
theorem br886a36n12ok:runPart (fastPick allFYJActual trialFull 886) 36 12=br886a36n12:=by decide +kernel
def br886a48n12:Box:=⟨15472549,15472597⟩
theorem br886a48n12ok:runPart (fastPick allFYJActual trialFull 886) 48 12=br886a48n12:=by decide +kernel
def br886a60n12:Box:=⟨151470114539,151470114588⟩
theorem br886a60n12ok:runPart (fastPick allFYJActual trialFull 886) 60 12=br886a60n12:=by decide +kernel
end A344388.FineRun
