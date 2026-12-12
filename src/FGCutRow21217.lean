import FXRange
import FGCutRow6900
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.Fixed A344388.PackedTaylor
def br880a144n12:Box:=⟨55328004613749281688,55328004613749407000⟩
theorem br880a144n12ok:runPart (fastPick allFYJActual trialFull 880) 144 12=br880a144n12:=by decide +kernel
def br880a156n12:Box:=⟨5251023106010948681,5251023106010960951⟩
theorem br880a156n12ok:runPart (fastPick allFYJActual trialFull 880) 156 12=br880a156n12:=by decide +kernel
def br880a168n12:Box:=⟨210895154878348040,210895154878348596⟩
theorem br880a168n12ok:runPart (fastPick allFYJActual trialFull 880) 168 12=br880a168n12:=by decide +kernel
def br880a180n12:Box:=⟨3760098557796244,3760098557796307⟩
theorem br880a180n12ok:runPart (fastPick allFYJActual trialFull 880) 180 12=br880a180n12:=by decide +kernel
def br880a192n12:Box:=⟨31118658440096,31118658440146⟩
theorem br880a192n12ok:runPart (fastPick allFYJActual trialFull 880) 192 12=br880a192n12:=by decide +kernel
def br880a204n12:Box:=⟨124599039313,124599039369⟩
theorem br880a204n12ok:runPart (fastPick allFYJActual trialFull 880) 204 12=br880a204n12:=by decide +kernel
end A344388.FineRun
