import FGHEnd8
import FGConv72
import FGConv73
import FGConv74
import FGConv75
import FGConv76
import FGConv77
import FGConv78
import FGConv79
import FGConv80
import FGConv81
import FGConv82
import FGConv83
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab72b84(k:ℕ):CutValues:=match k-72 with
| 0=> convLit72
| 1=> convLit73
| 2=> convLit74
| 3=> convLit75
| 4=> convLit76
| 5=> convLit77
| 6=> convLit78
| 7=> convLit79
| 8=> convLit80
| 9=> convLit81
| 10=> convLit82
| 11=> convLit83
| _=>convLit72
theorem tab72b84ok (k:ℕ)(l:72≤k)(r:k<84):tab72b84 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk72.symm
 · exact convOk73.symm
 · exact convOk74.symm
 · exact convOk75.symm
 · exact convOk76.symm
 · exact convOk77.symm
 · exact convOk78.symm
 · exact convOk79.symm
 · exact convOk80.symm
 · exact convOk81.symm
 · exact convOk82.symm
 · exact convOk83.symm
#print axioms tab72b84ok
end A344388.FineRun
