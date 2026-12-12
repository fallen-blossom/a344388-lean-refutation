import FGHEnd8
import FGConv300
import FGConv301
import FGConv302
import FGConv303
import FGConv304
import FGConv305
import FGConv306
import FGConv307
import FGConv308
import FGConv309
import FGConv310
import FGConv311
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab300b312(k:ℕ):CutValues:=match k-300 with
| 0=> convLit300
| 1=> convLit301
| 2=> convLit302
| 3=> convLit303
| 4=> convLit304
| 5=> convLit305
| 6=> convLit306
| 7=> convLit307
| 8=> convLit308
| 9=> convLit309
| 10=> convLit310
| 11=> convLit311
| _=>convLit300
theorem tab300b312ok (k:ℕ)(l:300≤k)(r:k<312):tab300b312 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk300.symm
 · exact convOk301.symm
 · exact convOk302.symm
 · exact convOk303.symm
 · exact convOk304.symm
 · exact convOk305.symm
 · exact convOk306.symm
 · exact convOk307.symm
 · exact convOk308.symm
 · exact convOk309.symm
 · exact convOk310.symm
 · exact convOk311.symm
#print axioms tab300b312ok
end A344388.FineRun
