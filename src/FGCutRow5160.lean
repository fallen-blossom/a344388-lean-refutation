import FGHEnd8
import FGConv60
import FGConv61
import FGConv62
import FGConv63
import FGConv64
import FGConv65
import FGConv66
import FGConv67
import FGConv68
import FGConv69
import FGConv70
import FGConv71
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab60b72(k:ℕ):CutValues:=match k-60 with
| 0=> convLit60
| 1=> convLit61
| 2=> convLit62
| 3=> convLit63
| 4=> convLit64
| 5=> convLit65
| 6=> convLit66
| 7=> convLit67
| 8=> convLit68
| 9=> convLit69
| 10=> convLit70
| 11=> convLit71
| _=>convLit60
theorem tab60b72ok (k:ℕ)(l:60≤k)(r:k<72):tab60b72 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk60.symm
 · exact convOk61.symm
 · exact convOk62.symm
 · exact convOk63.symm
 · exact convOk64.symm
 · exact convOk65.symm
 · exact convOk66.symm
 · exact convOk67.symm
 · exact convOk68.symm
 · exact convOk69.symm
 · exact convOk70.symm
 · exact convOk71.symm
#print axioms tab60b72ok
end A344388.FineRun
