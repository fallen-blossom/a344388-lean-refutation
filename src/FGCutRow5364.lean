import FGHEnd8
import FGConv264
import FGConv265
import FGConv266
import FGConv267
import FGConv268
import FGConv269
import FGConv270
import FGConv271
import FGConv272
import FGConv273
import FGConv274
import FGConv275
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab264b276(k:ℕ):CutValues:=match k-264 with
| 0=> convLit264
| 1=> convLit265
| 2=> convLit266
| 3=> convLit267
| 4=> convLit268
| 5=> convLit269
| 6=> convLit270
| 7=> convLit271
| 8=> convLit272
| 9=> convLit273
| 10=> convLit274
| 11=> convLit275
| _=>convLit264
theorem tab264b276ok (k:ℕ)(l:264≤k)(r:k<276):tab264b276 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk264.symm
 · exact convOk265.symm
 · exact convOk266.symm
 · exact convOk267.symm
 · exact convOk268.symm
 · exact convOk269.symm
 · exact convOk270.symm
 · exact convOk271.symm
 · exact convOk272.symm
 · exact convOk273.symm
 · exact convOk274.symm
 · exact convOk275.symm
#print axioms tab264b276ok
end A344388.FineRun
