import FGHEnd8
import FGConv252
import FGConv253
import FGConv254
import FGConv255
import FGConv256
import FGConv257
import FGConv258
import FGConv259
import FGConv260
import FGConv261
import FGConv262
import FGConv263
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab252b264(k:ℕ):CutValues:=match k-252 with
| 0=> convLit252
| 1=> convLit253
| 2=> convLit254
| 3=> convLit255
| 4=> convLit256
| 5=> convLit257
| 6=> convLit258
| 7=> convLit259
| 8=> convLit260
| 9=> convLit261
| 10=> convLit262
| 11=> convLit263
| _=>convLit252
theorem tab252b264ok (k:ℕ)(l:252≤k)(r:k<264):tab252b264 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk252.symm
 · exact convOk253.symm
 · exact convOk254.symm
 · exact convOk255.symm
 · exact convOk256.symm
 · exact convOk257.symm
 · exact convOk258.symm
 · exact convOk259.symm
 · exact convOk260.symm
 · exact convOk261.symm
 · exact convOk262.symm
 · exact convOk263.symm
#print axioms tab252b264ok
end A344388.FineRun
