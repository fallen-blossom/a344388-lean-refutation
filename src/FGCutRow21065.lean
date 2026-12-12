import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br850a0n12:Box:=⟨0,18⟩
theorem br850a0n12ok:runPart (fastPick allFYJActual trialFull 850) 0 12=br850a0n12:=by decide +kernel
def br850a12n12:Box:=⟨88244742,88244785⟩
theorem br850a12n12ok:runPart (fastPick allFYJActual trialFull 850) 12 12=br850a12n12:=by decide +kernel
def br850a24n12:Box:=⟨17074606976723,17074606976768⟩
theorem br850a24n12ok:runPart (fastPick allFYJActual trialFull 850) 24 12=br850a24n12:=by decide +kernel
def br850a36n12:Box:=⟨55784866624364516,55784866624364645⟩
theorem br850a36n12ok:runPart (fastPick allFYJActual trialFull 850) 36 12=br850a36n12:=by decide +kernel
def br850a48n12:Box:=⟨9358767432650203332,9358767432650219100⟩
theorem br850a48n12ok:runPart (fastPick allFYJActual trialFull 850) 48 12=br850a48n12:=by decide +kernel
def br850a60n12:Box:=⟨158964325599501947179,158964325599502232421⟩
theorem br850a60n12ok:runPart (fastPick allFYJActual trialFull 850) 60 12=br850a60n12:=by decide +kernel
end A344388.FineRun
