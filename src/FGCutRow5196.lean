import FGHEnd8
import FGConv96
import FGConv97
import FGConv98
import FGConv99
import FGConv100
import FGConv101
import FGConv102
import FGConv103
import FGConv104
import FGConv105
import FGConv106
import FGConv107
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab96b108(k:ℕ):CutValues:=match k-96 with
| 0=> convLit96
| 1=> convLit97
| 2=> convLit98
| 3=> convLit99
| 4=> convLit100
| 5=> convLit101
| 6=> convLit102
| 7=> convLit103
| 8=> convLit104
| 9=> convLit105
| 10=> convLit106
| 11=> convLit107
| _=>convLit96
theorem tab96b108ok (k:ℕ)(l:96≤k)(r:k<108):tab96b108 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk96.symm
 · exact convOk97.symm
 · exact convOk98.symm
 · exact convOk99.symm
 · exact convOk100.symm
 · exact convOk101.symm
 · exact convOk102.symm
 · exact convOk103.symm
 · exact convOk104.symm
 · exact convOk105.symm
 · exact convOk106.symm
 · exact convOk107.symm
#print axioms tab96b108ok
end A344388.FineRun
