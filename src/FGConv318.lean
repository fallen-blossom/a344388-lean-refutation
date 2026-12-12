import FXCrop
import FYJComplete
import FGHEnd9
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
def convLit318:CutValues:=⟨0x12d0729d696799b2361b5cb90954dd65b9,0x12d0729d69679e4f43db2af55330c3c840,0x0,0x4731fcdc0ead9ca6727d7,⟨4667136468538134730,4667136468538144875⟩⟩
theorem convOk318:sliceC 318 (assess allFYJActual 318 numH0 numH1)=convLit318:=by decide +kernel
#print axioms convOk318
end A344388.FineRun
