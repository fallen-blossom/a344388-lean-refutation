import FXCrop
import FYJComplete
import FGHEnd9
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
def convLit315:CutValues:=⟨0x12e2db73f0999e1c7674b87dd8118d67c6,0x12e2db73f099a2b93017e081c1e259bc48,0x0,0x4731fcdc0ead9ca6727d7,⟨4689290708013107239,4689290708013117383⟩⟩
theorem convOk315:sliceC 315 (assess allFYJActual 315 numH0 numH1)=convLit315:=by decide +kernel
#print axioms convOk315
end A344388.FineRun
