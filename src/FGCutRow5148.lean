import FGHEnd8
import FGConv48
import FGConv49
import FGConv50
import FGConv51
import FGConv52
import FGConv53
import FGConv54
import FGConv55
import FGConv56
import FGConv57
import FGConv58
import FGConv59
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab48b60(k:ℕ):CutValues:=match k-48 with
| 0=> convLit48
| 1=> convLit49
| 2=> convLit50
| 3=> convLit51
| 4=> convLit52
| 5=> convLit53
| 6=> convLit54
| 7=> convLit55
| 8=> convLit56
| 9=> convLit57
| 10=> convLit58
| 11=> convLit59
| _=>convLit48
theorem tab48b60ok (k:ℕ)(l:48≤k)(r:k<60):tab48b60 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk48.symm
 · exact convOk49.symm
 · exact convOk50.symm
 · exact convOk51.symm
 · exact convOk52.symm
 · exact convOk53.symm
 · exact convOk54.symm
 · exact convOk55.symm
 · exact convOk56.symm
 · exact convOk57.symm
 · exact convOk58.symm
 · exact convOk59.symm
#print axioms tab48b60ok
end A344388.FineRun
