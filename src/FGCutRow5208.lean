import FGHEnd8
import FGConv108
import FGConv109
import FGConv110
import FGConv111
import FGConv112
import FGConv113
import FGConv114
import FGConv115
import FGConv116
import FGConv117
import FGConv118
import FGConv119
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab108b120(k:ℕ):CutValues:=match k-108 with
| 0=> convLit108
| 1=> convLit109
| 2=> convLit110
| 3=> convLit111
| 4=> convLit112
| 5=> convLit113
| 6=> convLit114
| 7=> convLit115
| 8=> convLit116
| 9=> convLit117
| 10=> convLit118
| 11=> convLit119
| _=>convLit108
theorem tab108b120ok (k:ℕ)(l:108≤k)(r:k<120):tab108b120 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk108.symm
 · exact convOk109.symm
 · exact convOk110.symm
 · exact convOk111.symm
 · exact convOk112.symm
 · exact convOk113.symm
 · exact convOk114.symm
 · exact convOk115.symm
 · exact convOk116.symm
 · exact convOk117.symm
 · exact convOk118.symm
 · exact convOk119.symm
#print axioms tab108b120ok
end A344388.FineRun
