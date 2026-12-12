import FGHEnd8
import FGConv120
import FGConv121
import FGConv122
import FGConv123
import FGConv124
import FGConv125
import FGConv126
import FGConv127
import FGConv128
import FGConv129
import FGConv130
import FGConv131
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab120b132(k:ℕ):CutValues:=match k-120 with
| 0=> convLit120
| 1=> convLit121
| 2=> convLit122
| 3=> convLit123
| 4=> convLit124
| 5=> convLit125
| 6=> convLit126
| 7=> convLit127
| 8=> convLit128
| 9=> convLit129
| 10=> convLit130
| 11=> convLit131
| _=>convLit120
theorem tab120b132ok (k:ℕ)(l:120≤k)(r:k<132):tab120b132 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk120.symm
 · exact convOk121.symm
 · exact convOk122.symm
 · exact convOk123.symm
 · exact convOk124.symm
 · exact convOk125.symm
 · exact convOk126.symm
 · exact convOk127.symm
 · exact convOk128.symm
 · exact convOk129.symm
 · exact convOk130.symm
 · exact convOk131.symm
#print axioms tab120b132ok
end A344388.FineRun
