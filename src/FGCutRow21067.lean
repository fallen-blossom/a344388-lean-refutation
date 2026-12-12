import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br850a144n12:Box:=⟨32203715028,32203715077⟩
theorem br850a144n12ok:runPart (fastPick allFYJActual trialFull 850) 144 12=br850a144n12:=by decide +kernel
def br850a156n12:Box:=⟨13125525,13125577⟩
theorem br850a156n12ok:runPart (fastPick allFYJActual trialFull 850) 156 12=br850a156n12:=by decide +kernel
def br850a168n12:Box:=⟨2146,2194⟩
theorem br850a168n12ok:runPart (fastPick allFYJActual trialFull 850) 168 12=br850a168n12:=by decide +kernel
def br850a180n12:Box:=⟨0,48⟩
theorem br850a180n12ok:runPart (fastPick allFYJActual trialFull 850) 180 12=br850a180n12:=by decide +kernel
def br850a192n12:Box:=⟨0,4⟩
theorem br850a192n12ok:runPart (fastPick allFYJActual trialFull 850) 192 12=br850a192n12:=by decide +kernel
def br850a204n12:Box:=⟨0,0⟩
theorem br850a204n12ok:runPart (fastPick allFYJActual trialFull 850) 204 12=br850a204n12:=by decide +kernel
end A344388.FineRun
