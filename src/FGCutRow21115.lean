import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br860a0n12:Box:=⟨0,3⟩
theorem br860a0n12ok:runPart (fastPick allFYJActual trialFull 860) 0 12=br860a0n12:=by decide +kernel
def br860a12n12:Box:=⟨4868,4907⟩
theorem br860a12n12ok:runPart (fastPick allFYJActual trialFull 860) 12 12=br860a12n12:=by decide +kernel
def br860a24n12:Box:=⟨5855522849,5855522890⟩
theorem br860a24n12ok:runPart (fastPick allFYJActual trialFull 860) 24 12=br860a24n12:=by decide +kernel
def br860a36n12:Box:=⟨115902013826774,115902013826820⟩
theorem br860a36n12ok:runPart (fastPick allFYJActual trialFull 860) 36 12=br860a36n12:=by decide +kernel
def br860a48n12:Box:=⟨112939730436290090,112939730436290323⟩
theorem br860a48n12ok:runPart (fastPick allFYJActual trialFull 860) 48 12=br860a48n12:=by decide +kernel
def br860a60n12:Box:=⟨10455284194259211594,10455284194259230087⟩
theorem br860a60n12ok:runPart (fastPick allFYJActual trialFull 860) 60 12=br860a60n12:=by decide +kernel
end A344388.FineRun
