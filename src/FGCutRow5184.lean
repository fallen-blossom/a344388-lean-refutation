import FGHEnd8
import FGConv84
import FGConv85
import FGConv86
import FGConv87
import FGConv88
import FGConv89
import FGConv90
import FGConv91
import FGConv92
import FGConv93
import FGConv94
import FGConv95
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab84b96(k:ℕ):CutValues:=match k-84 with
| 0=> convLit84
| 1=> convLit85
| 2=> convLit86
| 3=> convLit87
| 4=> convLit88
| 5=> convLit89
| 6=> convLit90
| 7=> convLit91
| 8=> convLit92
| 9=> convLit93
| 10=> convLit94
| 11=> convLit95
| _=>convLit84
theorem tab84b96ok (k:ℕ)(l:84≤k)(r:k<96):tab84b96 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk84.symm
 · exact convOk85.symm
 · exact convOk86.symm
 · exact convOk87.symm
 · exact convOk88.symm
 · exact convOk89.symm
 · exact convOk90.symm
 · exact convOk91.symm
 · exact convOk92.symm
 · exact convOk93.symm
 · exact convOk94.symm
 · exact convOk95.symm
#print axioms tab84b96ok
end A344388.FineRun
