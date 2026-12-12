import FGHEnd8
import FGConv168
import FGConv169
import FGConv170
import FGConv171
import FGConv172
import FGConv173
import FGConv174
import FGConv175
import FGConv176
import FGConv177
import FGConv178
import FGConv179
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab168b180(k:ℕ):CutValues:=match k-168 with
| 0=> convLit168
| 1=> convLit169
| 2=> convLit170
| 3=> convLit171
| 4=> convLit172
| 5=> convLit173
| 6=> convLit174
| 7=> convLit175
| 8=> convLit176
| 9=> convLit177
| 10=> convLit178
| 11=> convLit179
| _=>convLit168
theorem tab168b180ok (k:ℕ)(l:168≤k)(r:k<180):tab168b180 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk168.symm
 · exact convOk169.symm
 · exact convOk170.symm
 · exact convOk171.symm
 · exact convOk172.symm
 · exact convOk173.symm
 · exact convOk174.symm
 · exact convOk175.symm
 · exact convOk176.symm
 · exact convOk177.symm
 · exact convOk178.symm
 · exact convOk179.symm
#print axioms tab168b180ok
end A344388.FineRun
