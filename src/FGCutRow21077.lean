import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br852a144n12:Box:=⟨245286547983,245286548034⟩
theorem br852a144n12ok:runPart (fastPick allFYJActual trialFull 852) 144 12=br852a144n12:=by decide +kernel
def br852a156n12:Box:=⟨144658244,144658299⟩
theorem br852a156n12ok:runPart (fastPick allFYJActual trialFull 852) 156 12=br852a156n12:=by decide +kernel
def br852a168n12:Box:=⟨34530,34581⟩
theorem br852a168n12ok:runPart (fastPick allFYJActual trialFull 852) 168 12=br852a168n12:=by decide +kernel
def br852a180n12:Box:=⟨0,48⟩
theorem br852a180n12ok:runPart (fastPick allFYJActual trialFull 852) 180 12=br852a180n12:=by decide +kernel
def br852a192n12:Box:=⟨0,20⟩
theorem br852a192n12ok:runPart (fastPick allFYJActual trialFull 852) 192 12=br852a192n12:=by decide +kernel
def br852a204n12:Box:=⟨0,0⟩
theorem br852a204n12ok:runPart (fastPick allFYJActual trialFull 852) 204 12=br852a204n12:=by decide +kernel
end A344388.FineRun
