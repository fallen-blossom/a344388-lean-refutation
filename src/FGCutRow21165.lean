import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br870a0n12:Box:=⟨0,0⟩
theorem br870a0n12ok:runPart (fastPick allFYJActual trialFull 870) 0 12=br870a0n12:=by decide +kernel
def br870a12n12:Box:=⟨0,18⟩
theorem br870a12n12ok:runPart (fastPick allFYJActual trialFull 870) 12 12=br870a12n12:=by decide +kernel
def br870a24n12:Box:=⟨214381,214425⟩
theorem br870a24n12ok:runPart (fastPick allFYJActual trialFull 870) 24 12=br870a24n12:=by decide +kernel
def br870a36n12:Box:=⟨26268234492,26268234539⟩
theorem br870a36n12ok:runPart (fastPick allFYJActual trialFull 870) 36 12=br870a36n12:=by decide +kernel
def br870a48n12:Box:=⟨154848472963764,154848472963812⟩
theorem br870a48n12ok:runPart (fastPick allFYJActual trialFull 870) 48 12=br870a48n12:=by decide +kernel
def br870a60n12:Box:=⟨83549659873205262,83549659873205456⟩
theorem br870a60n12ok:runPart (fastPick allFYJActual trialFull 870) 60 12=br870a60n12:=by decide +kernel
end A344388.FineRun
