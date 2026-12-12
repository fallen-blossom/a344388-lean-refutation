import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br852a0n12:Box:=⟨0,15⟩
theorem br852a0n12ok:runPart (fastPick allFYJActual trialFull 852) 0 12=br852a0n12:=by decide +kernel
def br852a12n12:Box:=⟨14627969,14628013⟩
theorem br852a12n12ok:runPart (fastPick allFYJActual trialFull 852) 12 12=br852a12n12:=by decide +kernel
def br852a24n12:Box:=⟨4072311693356,4072311693402⟩
theorem br852a24n12ok:runPart (fastPick allFYJActual trialFull 852) 24 12=br852a24n12:=by decide +kernel
def br852a36n12:Box:=⟨19032599841140442,19032599841140516⟩
theorem br852a36n12ok:runPart (fastPick allFYJActual trialFull 852) 36 12=br852a36n12:=by decide +kernel
def br852a48n12:Box:=⟨4519576568693356720,4519576568693364328⟩
theorem br852a48n12ok:runPart (fastPick allFYJActual trialFull 852) 48 12=br852a48n12:=by decide +kernel
def br852a60n12:Box:=⟨107041319174213717290,107041319174213908775⟩
theorem br852a60n12ok:runPart (fastPick allFYJActual trialFull 852) 60 12=br852a60n12:=by decide +kernel
end A344388.FineRun
