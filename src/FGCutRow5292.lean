import FGHEnd8
import FGConv192
import FGConv193
import FGConv194
import FGConv195
import FGConv196
import FGConv197
import FGConv198
import FGConv199
import FGConv200
import FGConv201
import FGConv202
import FGConv203
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab192b204(k:ℕ):CutValues:=match k-192 with
| 0=> convLit192
| 1=> convLit193
| 2=> convLit194
| 3=> convLit195
| 4=> convLit196
| 5=> convLit197
| 6=> convLit198
| 7=> convLit199
| 8=> convLit200
| 9=> convLit201
| 10=> convLit202
| 11=> convLit203
| _=>convLit192
theorem tab192b204ok (k:ℕ)(l:192≤k)(r:k<204):tab192b204 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk192.symm
 · exact convOk193.symm
 · exact convOk194.symm
 · exact convOk195.symm
 · exact convOk196.symm
 · exact convOk197.symm
 · exact convOk198.symm
 · exact convOk199.symm
 · exact convOk200.symm
 · exact convOk201.symm
 · exact convOk202.symm
 · exact convOk203.symm
#print axioms tab192b204ok
end A344388.FineRun
