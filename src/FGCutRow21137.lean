import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br864a144n12:Box:=⟨8758852543271539,8758852543271611⟩
theorem br864a144n12ok:runPart (fastPick allFYJActual trialFull 864) 144 12=br864a144n12:=by decide +kernel
def br864a156n12:Box:=⟨46784236243434,46784236243487⟩
theorem br864a156n12ok:runPart (fastPick allFYJActual trialFull 864) 156 12=br864a156n12:=by decide +kernel
def br864a168n12:Box:=⟨102450800507,102450800559⟩
theorem br864a168n12ok:runPart (fastPick allFYJActual trialFull 864) 168 12=br864a168n12:=by decide +kernel
def br864a180n12:Box:=⟨97363607,97363661⟩
theorem br864a180n12ok:runPart (fastPick allFYJActual trialFull 864) 180 12=br864a180n12:=by decide +kernel
def br864a192n12:Box:=⟨42235,42285⟩
theorem br864a192n12ok:runPart (fastPick allFYJActual trialFull 864) 192 12=br864a192n12:=by decide +kernel
def br864a204n12:Box:=⟨3,51⟩
theorem br864a204n12ok:runPart (fastPick allFYJActual trialFull 864) 204 12=br864a204n12:=by decide +kernel
end A344388.FineRun
