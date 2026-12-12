import FGHEnd8
import FGConv228
import FGConv229
import FGConv230
import FGConv231
import FGConv232
import FGConv233
import FGConv234
import FGConv235
import FGConv236
import FGConv237
import FGConv238
import FGConv239
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab228b240(k:ℕ):CutValues:=match k-228 with
| 0=> convLit228
| 1=> convLit229
| 2=> convLit230
| 3=> convLit231
| 4=> convLit232
| 5=> convLit233
| 6=> convLit234
| 7=> convLit235
| 8=> convLit236
| 9=> convLit237
| 10=> convLit238
| 11=> convLit239
| _=>convLit228
theorem tab228b240ok (k:ℕ)(l:228≤k)(r:k<240):tab228b240 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk228.symm
 · exact convOk229.symm
 · exact convOk230.symm
 · exact convOk231.symm
 · exact convOk232.symm
 · exact convOk233.symm
 · exact convOk234.symm
 · exact convOk235.symm
 · exact convOk236.symm
 · exact convOk237.symm
 · exact convOk238.symm
 · exact convOk239.symm
#print axioms tab228b240ok
end A344388.FineRun
