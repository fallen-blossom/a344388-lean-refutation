import FGHEnd8
import FGConv288
import FGConv289
import FGConv290
import FGConv291
import FGConv292
import FGConv293
import FGConv294
import FGConv295
import FGConv296
import FGConv297
import FGConv298
import FGConv299
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab288b300(k:ℕ):CutValues:=match k-288 with
| 0=> convLit288
| 1=> convLit289
| 2=> convLit290
| 3=> convLit291
| 4=> convLit292
| 5=> convLit293
| 6=> convLit294
| 7=> convLit295
| 8=> convLit296
| 9=> convLit297
| 10=> convLit298
| 11=> convLit299
| _=>convLit288
theorem tab288b300ok (k:ℕ)(l:288≤k)(r:k<300):tab288b300 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk288.symm
 · exact convOk289.symm
 · exact convOk290.symm
 · exact convOk291.symm
 · exact convOk292.symm
 · exact convOk293.symm
 · exact convOk294.symm
 · exact convOk295.symm
 · exact convOk296.symm
 · exact convOk297.symm
 · exact convOk298.symm
 · exact convOk299.symm
#print axioms tab288b300ok
end A344388.FineRun
