import FGHEnd8
import FGConv276
import FGConv277
import FGConv278
import FGConv279
import FGConv280
import FGConv281
import FGConv282
import FGConv283
import FGConv284
import FGConv285
import FGConv286
import FGConv287
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab276b288(k:ℕ):CutValues:=match k-276 with
| 0=> convLit276
| 1=> convLit277
| 2=> convLit278
| 3=> convLit279
| 4=> convLit280
| 5=> convLit281
| 6=> convLit282
| 7=> convLit283
| 8=> convLit284
| 9=> convLit285
| 10=> convLit286
| 11=> convLit287
| _=>convLit276
theorem tab276b288ok (k:ℕ)(l:276≤k)(r:k<288):tab276b288 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk276.symm
 · exact convOk277.symm
 · exact convOk278.symm
 · exact convOk279.symm
 · exact convOk280.symm
 · exact convOk281.symm
 · exact convOk282.symm
 · exact convOk283.symm
 · exact convOk284.symm
 · exact convOk285.symm
 · exact convOk286.symm
 · exact convOk287.symm
#print axioms tab276b288ok
end A344388.FineRun
